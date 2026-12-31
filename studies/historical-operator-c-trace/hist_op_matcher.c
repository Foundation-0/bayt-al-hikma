/*
 * hist_op_matcher.c
 *
 * Deterministic bitmask pattern matching, chronological DAG lineage, gap
 * analysis, and permutation-null calibration for a tagged record catalog.
 * ISO C11, libc only. Every ranked or printed quantity is an integer; the only
 * floating-point code is a cross-check inside --self-test.
 *
 * SCORING
 *   N = historical records + target classes; df[t] = records (both sections)
 *   that carry tag t; idf_micro[t] = round(1e6 * log2((N + 1) / (df[t] + 1))),
 *   evaluated by integer bit extraction, so libm never influences a result.
 *
 * NULL MODEL
 *   Bipartite degree-preserving edge-swap chain on the (target class x tag)
 *   incidence matrix; historical tag sets are held fixed. One attempt draws two
 *   edges (r1,c1), (r2,c2) uniformly with replacement and rewires them to
 *   (r1,c2), (r2,c1) if that creates no duplicate edge; otherwise the chain
 *   stays put. Proposals are symmetric and rejected attempts count as steps, so
 *   the stationary law is uniform over all 0/1 matrices having exactly the
 *   observed row sums (tags per class) and column sums (classes per tag).
 *   Burn-in is BURN_PER_EDGE * E attempts and successive samples are
 *   THIN_PER_EDGE * E attempts apart. Marginals are re-verified on every sample.
 *   Edges are laid out in target-id order, so record order in the input file
 *   does not affect the output.
 *
 * MULTIPLICITY
 *   p = (ge_hits + 1) / (B + 1), Holm step-down over all H * M pairs. The
 *   smallest attainable adjusted value is H * M / (B + 1); the report states it,
 *   along with the B needed before p_holm <= 0.05 is possible at all.
 *
 * CONVENTIONS
 *   Missing or null numeric fields are stored as -1. Because -1 is also a real
 *   century, records with no stated century are flagged and kept out of the
 *   chronological DAG instead of being dated to the first century BCE.
 */
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_TAGS 64u
#define MAX_HIST 1024u
#define MAX_TARGETS 256u
#define MAX_DEPTH 200
#define MAX_INPUT ((size_t)256 << 20)
#define MAX_ITERS UINT64_C(100000000)
#define FIELD_LIMIT INT64_C(1000000000)
#define DEFAULT_ITERS UINT64_C(10000)
#define DEFAULT_SEED UINT64_C(0xA1E7E1A293)
#define BURN_PER_EDGE 1000u
#define THIN_PER_EDGE 10u
#define TOP_CHAINS 10u
#define TOP_BRIDGES 15u
#define TOP_HUBS 10u
#define TOP_ORPHANS 10u
#define NONE UINT32_MAX

/* ---------- memory ---------- */

static void *xcalloc(size_t n, size_t size)
{
    void *p = calloc(n ? n : 1, size ? size : 1);
    if (!p) {
        fprintf(stderr, "error: out of memory\n");
        exit(3);
    }
    return p;
}

typedef struct Block {
    struct Block *next;
    size_t used, cap;
    max_align_t data[];
} Block;

typedef struct {
    Block *head;
} Arena;

static void *arena_alloc(Arena *a, size_t n)
{
    const size_t al = _Alignof(max_align_t);
    n = (n + al - 1) / al * al;
    if (!a->head || a->head->cap - a->head->used < n) {
        size_t cap = n > 65536 ? n : 65536;
        Block *b = xcalloc(1, sizeof *b + cap);
        b->cap = cap;
        b->next = a->head;
        a->head = b;
    }
    void *p = (char *)a->head->data + a->head->used;
    a->head->used += n;
    return p;
}

static void arena_free(Arena *a)
{
    while (a->head) {
        Block *next = a->head->next;
        free(a->head);
        a->head = next;
    }
}

/* ---------- growable output buffer ---------- */

typedef struct {
    char *s;
    size_t n, cap;
} Sbuf;

static void sb_reserve(Sbuf *b, size_t extra)
{
    if (b->cap - b->n > extra)
        return;
    size_t cap = b->cap ? b->cap : 4096;
    while (cap - b->n <= extra)
        cap *= 2;
    char *s = realloc(b->s, cap);
    if (!s) {
        fprintf(stderr, "error: out of memory\n");
        exit(3);
    }
    b->s = s;
    b->cap = cap;
}

__attribute__((format(printf, 2, 3))) static void sb_f(Sbuf *b, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int need = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (need < 0) {
        fprintf(stderr, "error: output formatting failed\n");
        exit(3);
    }
    sb_reserve(b, (size_t)need + 1);
    va_start(ap, fmt);
    vsnprintf(b->s + b->n, (size_t)need + 1, fmt, ap);
    va_end(ap);
    b->n += (size_t)need;
}

static void sb_free(Sbuf *b)
{
    free(b->s);
    memset(b, 0, sizeof *b);
}

/* JSON string literal; input is valid UTF-8 and passes through unchanged. */
static void sb_js(Sbuf *b, const char *s)
{
    sb_f(b, "\"");
    for (; *s; s++) {
        unsigned char c = (unsigned char)*s;
        if (c == '"' || c == '\\')
            sb_f(b, "\\%c", c);
        else if (c < 0x20)
            sb_f(b, "\\u%04x", c);
        else
            sb_f(b, "%c", c);
    }
    sb_f(b, "\"");
}

/* Plain-text field: control characters would break the line layout. */
static void sb_txt(Sbuf *b, const char *s)
{
    for (; *s; s++)
        sb_f(b, "%c", (unsigned char)*s < 0x20 || *s == 0x7f ? ' ' : *s);
}

/* num/den to six decimals, rounded half up, integer arithmetic only. */
static void sb_ratio(Sbuf *b, uint64_t num, uint64_t den)
{
    uint64_t ppm = (num * 1000000u + den / 2) / den;
    sb_f(b, "%" PRIu64 ".%06" PRIu64, ppm / 1000000u, ppm % 1000000u);
}

/* ---------- strict JSON parser ---------- */

typedef struct {
    char msg[512];
} Err;

typedef enum { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } JType;

typedef struct JVal {
    JType type;
    bool boolean;
    bool is_int; /* integer token that fits int64_t */
    int64_t num;
    const char *str;
    size_t len;
    const char *key;
    size_t klen;
    struct JVal *child, *next;
    size_t count;
    size_t pos;
} JVal;

typedef struct {
    const unsigned char *s;
    size_t n, pos;
    int depth;
    Arena *arena;
    Err *err;
} Parser;

__attribute__((format(printf, 5, 6))) static void
err_at(Err *e, const unsigned char *s, size_t n, size_t pos, const char *fmt, ...)
{
    if (e->msg[0])
        return;
    size_t line = 1, col = 1;
    for (size_t i = 0; i < pos && i < n; i++) {
        if (s[i] == '\n') {
            line++;
            col = 1;
        } else {
            col++;
        }
    }
    char body[400];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(body, sizeof body, fmt, ap);
    va_end(ap);
    snprintf(e->msg, sizeof e->msg, "line %zu, column %zu: %s", line, col, body);
}

static JVal *perr(Parser *p, size_t pos, const char *what)
{
    err_at(p->err, p->s, p->n, pos, "%s", what);
    return NULL;
}

static void skip_ws(Parser *p)
{
    while (p->pos < p->n) {
        unsigned char c = p->s[p->pos];
        if (c != ' ' && c != '\t' && c != '\n' && c != '\r')
            break;
        p->pos++;
    }
}

static int peek(const Parser *p)
{
    return p->pos < p->n ? p->s[p->pos] : -1;
}

static int hex4(Parser *p, uint32_t *out)
{
    uint32_t v = 0;
    for (int i = 0; i < 4; i++) {
        int c = peek(p);
        uint32_t d;
        if (c >= '0' && c <= '9')
            d = (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f')
            d = (uint32_t)(c - 'a') + 10;
        else if (c >= 'A' && c <= 'F')
            d = (uint32_t)(c - 'A') + 10;
        else {
            perr(p, p->pos, "invalid \\u escape, expected 4 hex digits");
            return -1;
        }
        v = v * 16 + d;
        p->pos++;
    }
    *out = v;
    return 0;
}

static size_t utf8_put(char *o, uint32_t c)
{
    if (c < 0x80) {
        o[0] = (char)c;
        return 1;
    }
    if (c < 0x800) {
        o[0] = (char)(0xC0 | (c >> 6));
        o[1] = (char)(0x80 | (c & 63));
        return 2;
    }
    if (c < 0x10000) {
        o[0] = (char)(0xE0 | (c >> 12));
        o[1] = (char)(0x80 | ((c >> 6) & 63));
        o[2] = (char)(0x80 | (c & 63));
        return 3;
    }
    o[0] = (char)(0xF0 | (c >> 18));
    o[1] = (char)(0x80 | ((c >> 12) & 63));
    o[2] = (char)(0x80 | ((c >> 6) & 63));
    o[3] = (char)(0x80 | (c & 63));
    return 4;
}

/* Length of the valid UTF-8 sequence at s (n bytes available), 0 if invalid. */
static size_t utf8_len(const unsigned char *s, size_t n)
{
    unsigned char c = s[0];
    size_t k;
    unsigned lo = 0x80, hi = 0xBF;
    if (c < 0x80)
        return 1;
    if (c >= 0xC2 && c <= 0xDF) {
        k = 2;
    } else if (c >= 0xE0 && c <= 0xEF) {
        k = 3;
        if (c == 0xE0)
            lo = 0xA0;
        if (c == 0xED)
            hi = 0x9F;
    } else if (c >= 0xF0 && c <= 0xF4) {
        k = 4;
        if (c == 0xF0)
            lo = 0x90;
        if (c == 0xF4)
            hi = 0x8F;
    } else {
        return 0;
    }
    if (n < k || s[1] < lo || s[1] > hi)
        return 0;
    for (size_t i = 2; i < k; i++)
        if ((s[i] & 0xC0) != 0x80)
            return 0;
    return k;
}

static int parse_string(Parser *p, const char **out, size_t *outlen)
{
    size_t open = p->pos++, end = p->pos;
    while (end < p->n && p->s[end] != '"')
        end += p->s[end] == '\\' ? 2 : 1;
    if (end >= p->n) {
        perr(p, open, "unterminated string");
        return -1;
    }
    /* Decoded text is never longer than its escaped form. */
    char *buf = arena_alloc(p->arena, end - p->pos + 1);
    size_t n = 0;
    while (p->pos < end) {
        unsigned char c = p->s[p->pos];
        if (c < 0x20) {
            perr(p, p->pos, "unescaped control character in string");
            return -1;
        }
        if (c != '\\') {
            size_t k = utf8_len(p->s + p->pos, end - p->pos);
            if (!k) {
                perr(p, p->pos, "invalid UTF-8 in string");
                return -1;
            }
            memcpy(buf + n, p->s + p->pos, k);
            n += k;
            p->pos += k;
            continue;
        }
        size_t esc = p->pos++;
        unsigned char e = p->s[p->pos++];
        uint32_t cp, low;
        switch (e) {
        case '"': case '\\': case '/': buf[n++] = (char)e; break;
        case 'b': buf[n++] = '\b'; break;
        case 'f': buf[n++] = '\f'; break;
        case 'n': buf[n++] = '\n'; break;
        case 'r': buf[n++] = '\r'; break;
        case 't': buf[n++] = '\t'; break;
        case 'u':
            if (hex4(p, &cp))
                return -1;
            if (cp >= 0xDC00 && cp <= 0xDFFF) {
                perr(p, esc, "unpaired low surrogate in \\u escape");
                return -1;
            }
            if (cp >= 0xD800 && cp <= 0xDBFF) {
                if (end - p->pos < 6 || p->s[p->pos] != '\\' || p->s[p->pos + 1] != 'u') {
                    perr(p, esc, "unpaired high surrogate in \\u escape");
                    return -1;
                }
                p->pos += 2;
                if (hex4(p, &low))
                    return -1;
                if (low < 0xDC00 || low > 0xDFFF) {
                    perr(p, esc, "unpaired high surrogate in \\u escape");
                    return -1;
                }
                cp = 0x10000 + ((cp - 0xD800) << 10) + (low - 0xDC00);
            }
            n += utf8_put(buf + n, cp);
            break;
        default:
            perr(p, esc, "invalid escape sequence");
            return -1;
        }
    }
    p->pos = end + 1;
    buf[n] = '\0';
    *out = buf;
    *outlen = n;
    return 0;
}

static bool digit(int c)
{
    return c >= '0' && c <= '9';
}

static JVal *parse_number(Parser *p, JVal *v)
{
    size_t start = p->pos;
    bool neg = peek(p) == '-', fits = true;
    uint64_t mag = 0;
    const uint64_t lim = neg ? (uint64_t)INT64_MAX + 1 : (uint64_t)INT64_MAX;
    if (neg)
        p->pos++;
    if (!digit(peek(p)))
        return perr(p, start, "invalid number");
    if (peek(p) == '0') {
        p->pos++;
        if (digit(peek(p)))
            return perr(p, start, "invalid number, leading zero");
    }
    while (digit(peek(p))) {
        uint64_t d = (uint64_t)(p->s[p->pos++] - '0');
        if (fits && mag <= (lim - d) / 10)
            mag = mag * 10 + d;
        else
            fits = false;
    }
    v->is_int = fits;
    if (peek(p) == '.') {
        v->is_int = false;
        p->pos++;
        if (!digit(peek(p)))
            return perr(p, start, "invalid number, digit expected after decimal point");
        while (digit(peek(p)))
            p->pos++;
    }
    if (peek(p) == 'e' || peek(p) == 'E') {
        v->is_int = false;
        p->pos++;
        if (peek(p) == '+' || peek(p) == '-')
            p->pos++;
        if (!digit(peek(p)))
            return perr(p, start, "invalid number, digit expected in exponent");
        while (digit(peek(p)))
            p->pos++;
    }
    v->type = J_NUM;
    if (v->is_int)
        v->num = !neg ? (int64_t)mag : mag ? -(int64_t)(mag - 1) - 1 : 0;
    return v;
}

static JVal *parse_value(Parser *p);

static JVal *parse_container(Parser *p, JVal *v)
{
    bool obj = peek(p) == '{';
    int close = obj ? '}' : ']';
    JVal **tail = &v->child;
    v->type = obj ? J_OBJ : J_ARR;
    if (++p->depth > MAX_DEPTH)
        return perr(p, p->pos, "nesting too deep");
    p->pos++;
    skip_ws(p);
    if (peek(p) == close) {
        p->pos++;
        p->depth--;
        return v;
    }
    for (;;) {
        const char *key = NULL;
        size_t klen = 0;
        skip_ws(p);
        if (obj) {
            if (peek(p) != '"')
                return perr(p, p->pos, "expected string key in object");
            if (parse_string(p, &key, &klen))
                return NULL;
            skip_ws(p);
            if (peek(p) != ':')
                return perr(p, p->pos, "expected ':' after object key");
            p->pos++;
        }
        JVal *c = parse_value(p);
        if (!c)
            return NULL;
        c->key = key;
        c->klen = klen;
        *tail = c;
        tail = &c->next;
        v->count++;
        skip_ws(p);
        int d = peek(p);
        if (d == ',') {
            p->pos++;
            continue;
        }
        if (d != close)
            return perr(p, p->pos, obj ? "expected ',' or '}' in object"
                                       : "expected ',' or ']' in array");
        p->pos++;
        p->depth--;
        return v;
    }
}

static JVal *parse_value(Parser *p)
{
    static const struct {
        const char *word;
        JType type;
        bool b;
    } lits[] = {{"true", J_BOOL, true}, {"false", J_BOOL, false}, {"null", J_NULL, false}};
    skip_ws(p);
    int c = peek(p);
    if (c < 0)
        return perr(p, p->pos, "unexpected end of input");
    JVal *v = arena_alloc(p->arena, sizeof *v);
    v->pos = p->pos;
    if (c == '{' || c == '[')
        return parse_container(p, v);
    if (c == '"') {
        v->type = J_STR;
        return parse_string(p, &v->str, &v->len) ? NULL : v;
    }
    if (c == '-' || digit(c))
        return parse_number(p, v);
    for (size_t i = 0; i < sizeof lits / sizeof lits[0]; i++) {
        size_t k = strlen(lits[i].word);
        if (p->n - p->pos >= k && !memcmp(p->s + p->pos, lits[i].word, k)) {
            v->type = lits[i].type;
            v->boolean = lits[i].b;
            p->pos += k;
            return v;
        }
    }
    return perr(p, p->pos, "unexpected character, expected a JSON value");
}

static JVal *json_parse(const char *s, size_t n, Arena *arena, Err *err)
{
    Parser p = {(const unsigned char *)s, n, 0, 0, arena, err};
    JVal *v = parse_value(&p);
    if (!v)
        return NULL;
    skip_ws(&p);
    if (p.pos != n)
        return perr(&p, p.pos, "trailing data after JSON document");
    return v;
}

/* ---------- catalog ---------- */

typedef struct {
    const char *id, *scholar, *repo, *sym, *branch;
    int64_t century, degree, arity;
    bool century_known;
    int verified; /* 1, 0, or -1 when absent */
    uint64_t mask;
} Rec;

typedef struct {
    uint32_t ntags, nh, nm;
    const char *tags[MAX_TAGS];
    Rec *h, *m;
} Catalog;

typedef struct {
    const unsigned char *s;
    size_t n;
    Err *err;
    char where[64];
} Loader;

static int find(Loader *l, const JVal *obj, const char *key, const JVal **out)
{
    size_t k = strlen(key);
    *out = NULL;
    for (const JVal *c = obj->child; c; c = c->next) {
        if (c->klen != k || memcmp(c->key, key, k))
            continue;
        if (*out) {
            err_at(l->err, l->s, l->n, c->pos, "%s: duplicate key \"%s\"", l->where, key);
            return -1;
        }
        *out = c;
    }
    return 0;
}

static int bad_field(Loader *l, const JVal *v, const char *key, const char *want)
{
    err_at(l->err, l->s, l->n, v->pos, "%s.%s: expected %s", l->where, key, want);
    return -1;
}

static int get_int(Loader *l, const JVal *obj, const char *key, int64_t *out, bool *known)
{
    const JVal *v;
    *out = -1;
    if (known)
        *known = false;
    if (find(l, obj, key, &v))
        return -1;
    if (!v || v->type == J_NULL)
        return 0;
    if (v->type != J_NUM || !v->is_int || v->num > FIELD_LIMIT || v->num < -FIELD_LIMIT)
        return bad_field(l, v, key, "an integer within +/-1000000000, or null");
    *out = v->num;
    if (known)
        *known = true;
    return 0;
}

static int get_str(Loader *l, const JVal *obj, const char *key, bool required, const char **out)
{
    const JVal *v;
    *out = "";
    if (find(l, obj, key, &v))
        return -1;
    if (!v || v->type == J_NULL) {
        if (!required)
            return 0;
        err_at(l->err, l->s, l->n, obj->pos, "%s: missing required key \"%s\"", l->where, key);
        return -1;
    }
    if (v->type != J_STR || strlen(v->str) != v->len || (required && !v->len))
        return bad_field(l, v, key, required ? "a non-empty string without NUL"
                                             : "a string without NUL");
    *out = v->str;
    return 0;
}

static int get_array(Loader *l, const JVal *obj, const char *key, size_t max, const JVal **out)
{
    if (find(l, obj, key, out))
        return -1;
    if (!*out) {
        err_at(l->err, l->s, l->n, obj->pos, "%s: missing required key \"%s\"", l->where, key);
        return -1;
    }
    if ((*out)->type != J_ARR)
        return bad_field(l, *out, key, "an array");
    if ((*out)->count > max) {
        err_at(l->err, l->s, l->n, (*out)->pos, "%s.%s: %zu entries exceed the limit of %zu",
               l->where, key, (*out)->count, max);
        return -1;
    }
    return 0;
}

static int load_section(Loader *l, const JVal *arr, const char *name, const Catalog *cat,
                        bool hist, Rec *recs)
{
    size_t i = 0;
    for (const JVal *o = arr->child; o; o = o->next, i++) {
        Rec *r = &recs[i];
        const JVal *v;
        snprintf(l->where, sizeof l->where, "%s[%zu]", name, i);
        if (o->type != J_OBJ) {
            err_at(l->err, l->s, l->n, o->pos, "%s: expected an object", l->where);
            return -1;
        }
        if (get_str(l, o, "id", true, &r->id) || get_int(l, o, "degree", &r->degree, NULL) ||
            get_int(l, o, "arity_dim", &r->arity, NULL) ||
            get_str(l, o, "symmetry_group", false, &r->sym))
            return -1;
        r->century = -1;
        r->verified = -1;
        r->scholar = r->repo = r->branch = "";
        if (hist) {
            if (get_str(l, o, "scholar", false, &r->scholar) ||
                get_int(l, o, "century_ce", &r->century, &r->century_known) ||
                get_str(l, o, "source_repo", false, &r->repo) ||
                get_str(l, o, "unopened_higher_branch", false, &r->branch) ||
                find(l, o, "lean_or_r4_verified", &v))
                return -1;
            if (v && v->type != J_NULL) {
                if (v->type != J_BOOL)
                    return bad_field(l, v, "lean_or_r4_verified", "a boolean or null");
                r->verified = v->boolean;
            }
        }
        /* Repeated tags inside one record collapse, so any length is allowed. */
        if (get_array(l, o, "features", SIZE_MAX, &v))
            return -1;
        for (const JVal *f = v->child; f; f = f->next) {
            uint32_t t = 0;
            if (f->type != J_STR)
                return bad_field(l, f, "features", "an array of strings");
            while (t < cat->ntags &&
                   (strlen(cat->tags[t]) != f->len || memcmp(cat->tags[t], f->str, f->len)))
                t++;
            if (t == cat->ntags) {
                err_at(l->err, l->s, l->n, f->pos,
                       "%s.features: tag \"%.100s\" is not in feature_vocabulary", l->where, f->str);
                return -1;
            }
            r->mask |= UINT64_C(1) << t;
        }
    }
    return 0;
}

static int catalog_load(const char *s, size_t n, Arena *arena, Catalog *cat, Err *err)
{
    Loader l = {(const unsigned char *)s, n, err, "catalog"};
    const JVal *voc, *hist, *targ;
    memset(cat, 0, sizeof *cat);
    err->msg[0] = '\0';
    const JVal *root = json_parse(s, n, arena, err);
    if (!root)
        return -1;
    if (root->type != J_OBJ) {
        err_at(err, l.s, n, root->pos, "top-level value must be an object");
        return -1;
    }
    if (get_array(&l, root, "feature_vocabulary", MAX_TAGS, &voc) ||
        get_array(&l, root, "historical_operators", MAX_HIST, &hist) ||
        get_array(&l, root, "modern_frontier_classes", MAX_TARGETS, &targ))
        return -1;
    for (const JVal *t = voc->child; t; t = t->next) {
        if (t->type != J_STR || !t->len || strlen(t->str) != t->len)
            return bad_field(&l, t, "feature_vocabulary", "non-empty strings without NUL");
        for (uint32_t k = 0; k < cat->ntags; k++) {
            if (!strcmp(cat->tags[k], t->str)) {
                err_at(err, l.s, n, t->pos, "feature_vocabulary: duplicate tag \"%.100s\"", t->str);
                return -1;
            }
        }
        cat->tags[cat->ntags++] = t->str;
    }
    cat->nh = (uint32_t)hist->count;
    cat->nm = (uint32_t)targ->count;
    cat->h = arena_alloc(arena, (hist->count + 1) * sizeof(Rec));
    cat->m = arena_alloc(arena, (targ->count + 1) * sizeof(Rec));
    if (load_section(&l, hist, "historical_operators", cat, true, cat->h))
        return -1;
    return load_section(&l, targ, "modern_frontier_classes", cat, false, cat->m);
}

/* ---------- integer primitives ---------- */

static uint32_t popcount64(uint64_t x)
{
    x -= (x >> 1) & UINT64_C(0x5555555555555555);
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56);
}

static void mul64(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo)
{
    uint64_t al = a & 0xFFFFFFFFu, ah = a >> 32, bl = b & 0xFFFFFFFFu, bh = b >> 32;
    uint64_t ll = al * bl, lh = al * bh, hl = ah * bl;
    uint64_t mid = (ll >> 32) + (lh & 0xFFFFFFFFu) + (hl & 0xFFFFFFFFu);
    *lo = (mid << 32) | (ll & 0xFFFFFFFFu);
    *hi = ah * bh + (lh >> 32) + (hl >> 32) + (mid >> 32);
}

/* round(1e6 * log2(num / den)) for num >= den >= 1, both below 2^32. */
static uint64_t log2_micro(uint64_t num, uint64_t den)
{
    uint64_t whole = 0, frac = 0;
    while (num >= den * 2) {
        den *= 2;
        whole++;
    }
    /* x = num / den in [1, 2) as Q63, by long division. */
    uint64_t x = 1, rem = num - den;
    for (int i = 0; i < 63; i++) {
        rem *= 2;
        x *= 2;
        if (rem >= den) {
            rem -= den;
            x |= 1;
        }
    }
    /* Squaring doubles the logarithm: its integer part is the next bit. */
    for (int i = 0; i < 44; i++) {
        uint64_t hi, lo;
        mul64(x, x, &hi, &lo);
        frac *= 2;
        if (hi >> 63) {
            frac |= 1;
            x = hi;
        } else {
            x = (hi << 1) | (lo >> 63);
        }
    }
    return whole * 1000000u + ((frac * 1000000u + (UINT64_C(1) << 43)) >> 44);
}

typedef struct {
    uint64_t state;
} Rng;

static uint64_t rng_next(Rng *r)
{
    uint64_t z = (r->state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

/* Unbiased draw from [0, n), n >= 1. */
static uint32_t rng_below(Rng *r, uint32_t n)
{
    uint64_t m = (rng_next(r) >> 32) * n;
    if ((uint32_t)m < n) {
        uint32_t reject = (uint32_t)(0u - n) % n;
        while ((uint32_t)m < reject)
            m = (rng_next(r) >> 32) * n;
    }
    return (uint32_t)(m >> 32);
}

/* Bytewise subset-sum tables: sum of idf over a mask in at most 8 lookups. */
typedef struct {
    uint32_t nbytes;
    uint64_t t[8][256];
} IdfLut;

static void lut_build(IdfLut *l, const uint64_t *idf, uint32_t ntags)
{
    memset(l, 0, sizeof *l);
    l->nbytes = (ntags + 7) / 8;
    for (uint32_t b = 0; b < l->nbytes; b++)
        for (uint32_t v = 1; v < 256; v++)
            for (uint32_t k = 0; k < 8; k++)
                if ((v >> k & 1) && b * 8 + k < ntags)
                    l->t[b][v] += idf[b * 8 + k];
}

static uint64_t lut_sum(const IdfLut *l, uint64_t mask)
{
    uint64_t s = 0;
    for (uint32_t b = 0; b < l->nbytes; b++)
        s += l->t[b][mask >> (8 * b) & 255];
    return s;
}

/* Lexicographic ascending sort keys; store ~v for descending order. */
typedef struct {
    uint64_t k[6];
    uint32_t idx;
} Key;

static int key_cmp(const void *a, const void *b)
{
    const Key *x = a, *y = b;
    for (int i = 0; i < 6; i++)
        if (x->k[i] != y->k[i])
            return x->k[i] < y->k[i] ? -1 : 1;
    return (x->idx > y->idx) - (x->idx < y->idx);
}

typedef struct {
    const char *id;
    uint32_t idx;
} IdKey;

static int id_cmp(const void *a, const void *b)
{
    const IdKey *x = a, *y = b;
    int c = strcmp(x->id, y->id);
    return c ? c : (x->idx > y->idx) - (x->idx < y->idx);
}

/* rank[i] = position of record i in byte order of ids; order is its inverse. */
static uint32_t id_ranks(const Rec *r, uint32_t n, uint32_t *rank, uint32_t *order)
{
    IdKey *k = xcalloc(n, sizeof *k);
    uint32_t dups = 0;
    for (uint32_t i = 0; i < n; i++)
        k[i] = (IdKey){r[i].id, i};
    qsort(k, n, sizeof *k, id_cmp);
    for (uint32_t i = 0; i < n; i++) {
        rank[k[i].idx] = i;
        order[i] = k[i].idx;
        dups += i && !strcmp(k[i].id, k[i - 1].id);
    }
    free(k);
    return dups;
}

/* ---------- degree-preserving null ---------- */

typedef struct {
    uint32_t nrows, nedges;
    uint32_t *er;
    uint8_t *ec;
    uint64_t *rows;
    uint32_t *row_deg;
    uint32_t col_deg[MAX_TAGS];
    uint64_t attempts, swaps;
    Rng rng;
} Chain;

static void chain_init(Chain *c, const uint64_t *rows, uint32_t nrows, uint64_t seed)
{
    memset(c, 0, sizeof *c);
    c->nrows = nrows;
    c->rng.state = seed;
    c->rows = xcalloc(nrows, sizeof *c->rows);
    c->row_deg = xcalloc(nrows, sizeof *c->row_deg);
    c->er = xcalloc((size_t)nrows * MAX_TAGS, sizeof *c->er);
    c->ec = xcalloc((size_t)nrows * MAX_TAGS, sizeof *c->ec);
    for (uint32_t r = 0; r < nrows; r++) {
        c->rows[r] = rows[r];
        for (uint32_t t = 0; t < MAX_TAGS; t++) {
            if (!(rows[r] >> t & 1))
                continue;
            c->er[c->nedges] = r;
            c->ec[c->nedges++] = (uint8_t)t;
            c->row_deg[r]++;
            c->col_deg[t]++;
        }
    }
}

static void chain_free(Chain *c)
{
    free(c->er);
    free(c->ec);
    free(c->rows);
    free(c->row_deg);
}

static void chain_run(Chain *c, uint64_t attempts)
{
    if (!c->nedges)
        return;
    for (uint64_t a = 0; a < attempts; a++) {
        uint32_t i = rng_below(&c->rng, c->nedges), j = rng_below(&c->rng, c->nedges);
        uint64_t *r1 = &c->rows[c->er[i]], *r2 = &c->rows[c->er[j]];
        uint64_t b1 = UINT64_C(1) << c->ec[i], b2 = UINT64_C(1) << c->ec[j];
        /* Same row or same column makes one of these tests true. */
        if ((*r1 & b2) || (*r2 & b1))
            continue;
        *r1 ^= b1 | b2;
        *r2 ^= b1 | b2;
        uint8_t t = c->ec[i];
        c->ec[i] = c->ec[j];
        c->ec[j] = t;
        c->swaps++;
    }
    c->attempts += attempts;
}

static bool chain_marginals_ok(const Chain *c)
{
    uint32_t col[MAX_TAGS] = {0};
    for (uint32_t r = 0; r < c->nrows; r++) {
        if (popcount64(c->rows[r]) != c->row_deg[r])
            return false;
        for (uint32_t t = 0; t < MAX_TAGS; t++)
            col[t] += (uint32_t)(c->rows[r] >> t & 1);
    }
    return !memcmp(col, c->col_deg, sizeof col);
}

/* ---------- analysis ---------- */

static const char *const FLAG_NAMES[8] = {
    "DEGREE_UP", "DIM_UP", "CONE_LIFT", "MODULAR_LIFT",
    "SECTOR_LIFT", "NONCOMM_LIFT", "CAUSTIC_LIFT", "SPECTRAL_SERIES_LIFT"};

typedef struct {
    uint32_t h, t, overlap, uni, gap, flags;
    uint64_t inter, missing, idf, jaccard_ppm, contain_ppm;
    int64_t ddelta, adelta;
    uint64_t ge, p_num, holm;
} Pair;

typedef struct {
    uint32_t len;
    uint64_t weight;
    uint32_t *node;
} Lineage;

typedef struct {
    uint32_t h, matched, best_t;
    uint64_t total, own, best;
} HistRow;

typedef struct {
    uint64_t iters, seed, fingerprint;
    uint64_t df[MAX_TAGS], idf[MAX_TAGS];
    uint32_t dup_ids;
    uint64_t npairs, eligible, hubs_total, orphans_total;
    Pair *pairs; /* pairs[h * nm + t] */
    uint64_t sig_raw, sig_holm, min_holm;
    uint64_t attempts, swaps, nedges;
    uint64_t dag_edges, longest_count;
    uint32_t longest;
    Lineage chains[TOP_CHAINS];
    uint32_t nchains;
    uint32_t bridges[TOP_BRIDGES];
    uint32_t nbridges;
    HistRow hubs[TOP_HUBS], orphans[TOP_ORPHANS];
    uint32_t nhubs, norphans;
} Analysis;

static bool contains_ci(const char *s, const char *sub)
{
    for (; *s; s++) {
        size_t i = 0;
        while (sub[i] && (s[i] >= 'A' && s[i] <= 'Z' ? s[i] + 32 : s[i]) == sub[i])
            i++;
        if (!sub[i])
            return true;
    }
    return false;
}

static uint32_t tag_flags(const char *tag)
{
    static const struct {
        uint32_t bit;
        const char *sub;
    } rules[] = {{2, "cone"}, {2, "sos"}, {3, "modular"}, {3, "finite_difference"},
                 {4, "sector"}, {5, "noncommutative"}, {5, "matrix"}, {6, "caustic"},
                 {6, "discriminant"}, {6, "quartic"}, {7, "walsh"}, {7, "phase"},
                 {7, "series"}, {7, "contraction"}};
    uint32_t f = 0;
    for (size_t i = 0; i < sizeof rules / sizeof rules[0]; i++)
        if (contains_ci(tag, rules[i].sub))
            f |= 1u << rules[i].bit;
    return f;
}

static Pair score_pair(const Rec *h, const Rec *t, const IdfLut *lut, const uint32_t *tflags)
{
    Pair p = {0};
    uint32_t hpop = popcount64(h->mask);
    p.inter = h->mask & t->mask;
    p.missing = t->mask & ~h->mask;
    p.overlap = popcount64(p.inter);
    p.uni = popcount64(h->mask | t->mask);
    p.gap = popcount64(p.missing);
    p.idf = lut_sum(lut, p.inter);
    p.jaccard_ppm = p.uni ? p.overlap * UINT64_C(1000000) / p.uni : 0;
    p.contain_ppm = hpop ? p.overlap * UINT64_C(1000000) / hpop : 0;
    p.ddelta = h->degree >= 0 && t->degree >= 0 ? t->degree - h->degree : 0;
    p.adelta = h->arity >= 0 && t->arity >= 0 ? t->arity - h->arity : 0;
    p.flags = (p.ddelta > 0 ? 1u : 0u) | (p.adelta > 0 ? 2u : 0u);
    for (uint32_t k = 0; k < MAX_TAGS; k++)
        if (p.missing >> k & 1)
            p.flags |= tflags[k];
    return p;
}

/* order[] lists hypotheses by ascending p; writes monotone, capped values. */
static void holm_adjust(const uint64_t *p_num, uint64_t p_den, const Key *order, uint64_t m,
                        uint64_t *adj)
{
    uint64_t run = 0;
    for (uint64_t r = 0; r < m; r++) {
        uint64_t v = p_num[order[r].idx] * (m - r);
        if (v > p_den)
            v = p_den;
        if (v > run)
            run = v;
        adj[order[r].idx] = run;
    }
}

static bool dag_edge(const Rec *u, const Rec *v)
{
    return u->century_known && v->century_known && u->century < v->century &&
           popcount64(u->mask & v->mask) >= 2 && (v->mask & ~u->mask) != 0;
}

/*
 * Longest chains by DP in chronological order. Each terminal record keeps one
 * optimal chain: greatest length, then greatest summed idf of the tags shared
 * along its edges, then smallest predecessor id. The top list therefore has
 * distinct terminal records; longest_count is the exact number (saturating) of
 * chains that attain the maximum length.
 */
static void find_chains(const Catalog *cat, const IdfLut *lut, const uint32_t *hrank, Analysis *an)
{
    uint32_t n = cat->nh;
    Key *ord = xcalloc(n, sizeof *ord), *ends = xcalloc(n, sizeof *ends);
    uint32_t *len = xcalloc(n, sizeof *len), *pred = xcalloc(n, sizeof *pred);
    uint64_t *w = xcalloc(n, sizeof *w), *cnt = xcalloc(n, sizeof *cnt);
    for (uint32_t i = 0; i < n; i++)
        ord[i] = (Key){{(uint64_t)(cat->h[i].century + FIELD_LIMIT), hrank[i]}, i};
    qsort(ord, n, sizeof *ord, key_cmp);
    for (uint32_t b = 0; b < n; b++) {
        uint32_t v = ord[b].idx;
        len[v] = 1;
        pred[v] = NONE;
        cnt[v] = 1;
        for (uint32_t a = 0; a < b; a++) {
            uint32_t u = ord[a].idx;
            if (!dag_edge(&cat->h[u], &cat->h[v]))
                continue;
            an->dag_edges++;
            uint32_t l = len[u] + 1;
            uint64_t nw = w[u] + lut_sum(lut, cat->h[u].mask & cat->h[v].mask);
            if (l > len[v])
                cnt[v] = cnt[u];
            else if (l == len[v])
                cnt[v] = cnt[v] > UINT64_MAX - cnt[u] ? UINT64_MAX : cnt[v] + cnt[u];
            if (l > len[v] || (l == len[v] && (nw > w[v] || (nw == w[v] && pred[v] != NONE &&
                                                              hrank[u] < hrank[pred[v]])))) {
                len[v] = l;
                w[v] = nw;
                pred[v] = u;
            }
        }
        if (len[v] > an->longest) {
            an->longest = len[v];
            an->longest_count = 0;
        }
        if (len[v] == an->longest)
            an->longest_count = an->longest_count > UINT64_MAX - cnt[v] ? UINT64_MAX
                                                                        : an->longest_count + cnt[v];
        ends[v] = (Key){{~(uint64_t)len[v], ~w[v], hrank[v]}, v};
    }
    qsort(ends, n, sizeof *ends, key_cmp);
    for (uint32_t i = 0; i < n && i < TOP_CHAINS && len[ends[i].idx] >= 2; i++) {
        uint32_t v = ends[i].idx;
        Lineage *c = &an->chains[an->nchains++];
        c->len = len[v];
        c->weight = w[v];
        c->node = xcalloc(c->len, sizeof *c->node);
        for (uint32_t k = c->len; k-- > 0; v = pred[v])
            c->node[k] = v;
    }
    free(ord);
    free(ends);
    free(len);
    free(pred);
    free(w);
    free(cnt);
}

static void analysis_free(Analysis *an)
{
    free(an->pairs);
    for (uint32_t i = 0; i < an->nchains; i++)
        free(an->chains[i].node);
}

static int analyze(const Catalog *cat, uint64_t iters, uint64_t seed, Analysis *an)
{
    const uint32_t H = cat->nh, M = cat->nm;
    uint32_t tflags[MAX_TAGS] = {0};
    IdfLut lut;
    memset(an, 0, sizeof *an);
    an->iters = iters;
    an->seed = seed;
    an->npairs = (uint64_t)H * M;
    const size_t np = (size_t)an->npairs;

    for (uint32_t t = 0; t < cat->ntags; t++) {
        for (uint32_t i = 0; i < H; i++)
            an->df[t] += cat->h[i].mask >> t & 1;
        for (uint32_t j = 0; j < M; j++)
            an->df[t] += cat->m[j].mask >> t & 1;
        an->idf[t] = log2_micro((uint64_t)H + M + 1, an->df[t] + 1);
        tflags[t] = tag_flags(cat->tags[t]);
    }
    lut_build(&lut, an->idf, cat->ntags);

    uint32_t *hrank = xcalloc(H, sizeof *hrank), *horder = xcalloc(H, sizeof *horder);
    uint32_t *trank = xcalloc(M, sizeof *trank), *torder = xcalloc(M, sizeof *torder);
    an->dup_ids = id_ranks(cat->h, H, hrank, horder) + id_ranks(cat->m, M, trank, torder);

    an->pairs = xcalloc(np, sizeof *an->pairs);
    for (uint32_t i = 0; i < H; i++) {
        for (uint32_t j = 0; j < M; j++) {
            Pair *p = &an->pairs[(size_t)i * M + j];
            *p = score_pair(&cat->h[i], &cat->m[j], &lut, tflags);
            p->h = i;
            p->t = j;
        }
    }

    /* Null calibration; rows are the targets in id order. */
    uint64_t *rows = xcalloc(M, sizeof *rows), *hmask = xcalloc(H, sizeof *hmask);
    uint64_t *obs = xcalloc(np, sizeof *obs), *ge = xcalloc(np, sizeof *ge);
    for (uint32_t i = 0; i < H; i++)
        hmask[i] = cat->h[i].mask;
    for (uint32_t r = 0; r < M; r++) {
        rows[r] = cat->m[torder[r]].mask;
        for (uint32_t i = 0; i < H; i++)
            obs[(size_t)r * H + i] = an->pairs[(size_t)i * M + torder[r]].idf;
    }
    Chain ch;
    bool ok = true;
    chain_init(&ch, rows, M, seed);
    chain_run(&ch, (uint64_t)BURN_PER_EDGE * ch.nedges);
    for (uint64_t b = 0; b < iters && ok; b++) {
        chain_run(&ch, (uint64_t)THIN_PER_EDGE * ch.nedges);
        ok = chain_marginals_ok(&ch);
        for (uint32_t r = 0; r < M; r++) {
            const uint64_t *o = obs + (size_t)r * H;
            uint64_t *g = ge + (size_t)r * H, m = ch.rows[r];
            for (uint32_t i = 0; i < H; i++)
                g[i] += lut_sum(&lut, hmask[i] & m) >= o[i];
        }
    }
    an->nedges = ch.nedges;
    an->attempts = ch.attempts;
    an->swaps = ch.swaps;
    chain_free(&ch);

    /* p-values and Holm step-down. */
    const uint64_t den = iters + 1;
    Key *keys = xcalloc(np, sizeof *keys);
    uint64_t *pn = xcalloc(np, sizeof *pn), *adj = xcalloc(np, sizeof *adj);
    for (size_t x = 0; x < np; x++) {
        Pair *p = &an->pairs[x];
        p->ge = ge[(size_t)trank[p->t] * H + p->h];
        p->p_num = pn[x] = p->ge + 1;
        keys[x] = (Key){{p->p_num, ~p->idf, ~(uint64_t)p->overlap, p->gap, hrank[p->h],
                         trank[p->t]}, (uint32_t)x};
        an->sig_raw += p->p_num * 20 <= den;
    }
    qsort(keys, np, sizeof *keys, key_cmp);
    holm_adjust(pn, den, keys, np, adj);
    an->min_holm = den;
    for (size_t x = 0; x < np; x++) {
        Pair *p = &an->pairs[x];
        p->holm = adj[x];
        an->sig_holm += p->holm * 20 <= den;
        if (p->holm < an->min_holm)
            an->min_holm = p->holm;
    }

    /* (B) bridges */
    for (size_t x = 0; x < np; x++) {
        const Pair *p = &an->pairs[x];
        if (p->overlap >= 3 && p->gap >= 1)
            keys[an->eligible++] = (Key){{p->holm, ~p->idf, p->gap, ~(uint64_t)p->overlap,
                                          hrank[p->h], trank[p->t]}, (uint32_t)x};
    }
    qsort(keys, (size_t)an->eligible, sizeof *keys, key_cmp);
    while (an->nbridges < TOP_BRIDGES && an->nbridges < an->eligible) {
        an->bridges[an->nbridges] = keys[an->nbridges].idx;
        an->nbridges++;
    }

    /* (C) hubs and (D) orphans */
    HistRow *hr = xcalloc(H, sizeof *hr);
    Key *hk = xcalloc(H, sizeof *hk), *orphk = xcalloc(H, sizeof *orphk);
    for (uint32_t i = 0; i < H; i++) {
        HistRow *r = &hr[i];
        r->h = i;
        r->best_t = NONE;
        r->own = lut_sum(&lut, cat->h[i].mask);
        for (uint32_t q = 0; q < M; q++) { /* id order: first maximum wins */
            const Pair *p = &an->pairs[(size_t)i * M + torder[q]];
            if (p->overlap >= 3) {
                r->matched++;
                r->total += p->idf;
            }
            if (p->overlap && (r->best_t == NONE || p->idf > r->best)) {
                r->best = p->idf;
                r->best_t = torder[q];
            }
        }
        if (r->matched >= 3)
            hk[an->hubs_total++] = (Key){{~(uint64_t)r->matched, ~r->total, hrank[i]}, i};
        if (popcount64(cat->h[i].mask) >= 3)
            orphk[an->orphans_total++] = (Key){{~(r->own - r->best), hrank[i]}, i};
    }
    qsort(hk, (size_t)an->hubs_total, sizeof *hk, key_cmp);
    qsort(orphk, (size_t)an->orphans_total, sizeof *orphk, key_cmp);
    for (; an->nhubs < TOP_HUBS && an->nhubs < an->hubs_total; an->nhubs++)
        an->hubs[an->nhubs] = hr[hk[an->nhubs].idx];
    for (; an->norphans < TOP_ORPHANS && an->norphans < an->orphans_total; an->norphans++)
        an->orphans[an->norphans] = hr[orphk[an->norphans].idx];

    /* (A) lineage */
    find_chains(cat, &lut, hrank, an);

    free(hr);
    free(hk);
    free(orphk);
    free(keys);
    free(pn);
    free(adj);
    free(rows);
    free(hmask);
    free(obs);
    free(ge);
    free(hrank);
    free(horder);
    free(trank);
    free(torder);
    if (!ok) {
        fprintf(stderr, "error: internal: null sample violated its marginals\n");
        analysis_free(an);
        return -1;
    }
    return 0;
}

/* Smallest B for which npairs / (B + 1) <= 1/20. */
static uint64_t iters_needed(const Analysis *an)
{
    return an->npairs ? an->npairs * 20 - 1 : 1;
}

static uint64_t holm_floor(const Analysis *an)
{
    uint64_t den = an->iters + 1;
    return an->npairs && an->npairs < den ? an->npairs : den;
}

/* ---------- rendering ---------- */

static void tags_text(Sbuf *b, const Catalog *cat, uint64_t mask)
{
    const char *sep = "";
    for (uint32_t t = 0; t < cat->ntags; t++) {
        if (mask >> t & 1) {
            sb_f(b, "%s", sep);
            sb_txt(b, cat->tags[t]);
            sep = ",";
        }
    }
    if (!*sep)
        sb_f(b, "-");
}

static void tags_json(Sbuf *b, const Catalog *cat, uint64_t mask)
{
    const char *sep = "";
    sb_f(b, "[");
    for (uint32_t t = 0; t < cat->ntags; t++) {
        if (mask >> t & 1) {
            sb_f(b, "%s", sep);
            sb_js(b, cat->tags[t]);
            sep = ", ";
        }
    }
    sb_f(b, "]");
}

static void century_text(Sbuf *b, const Rec *r)
{
    if (r->century_known)
        sb_f(b, "%" PRId64, r->century);
    else
        sb_f(b, "unknown");
}

static void render_text(const Catalog *cat, const Analysis *an, Sbuf *b)
{
    const uint64_t den = an->iters + 1;
    sb_f(b, "HIST_OP_MATCHER REPORT\n");
    sb_f(b, "catalog_fnv1a64=0x%016" PRIx64 " tags=%" PRIu32 " historical=%" PRIu32
            " targets=%" PRIu32 " pairs=%" PRIu64 "\n",
         an->fingerprint, cat->ntags, cat->nh, cat->nm, an->npairs);
    sb_f(b, "null=bipartite_edge_swap(target x tag) B=%" PRIu64 " seed=0x%" PRIX64
            " edges=%" PRIu64 " attempts=%" PRIu64 " swaps=%" PRIu64 " marginals=exact\n",
         an->iters, an->seed, an->nedges, an->attempts, an->swaps);
    sb_f(b, "raw p<=0.05: %" PRIu64 "  holm p<=0.05: %" PRIu64 "  min p_holm=", an->sig_raw,
         an->sig_holm);
    sb_ratio(b, an->min_holm, den);
    sb_f(b, "\nholm floor at this B: ");
    sb_ratio(b, holm_floor(an), den);
    if (holm_floor(an) * 20 > den)
        sb_f(b, " (p_holm<=0.05 is unattainable; needs --null-iters >= %" PRIu64 ")",
             iters_needed(an));
    sb_f(b, "\n\n(A) LONGEST CHRONOLOGICAL CHAINS (best chain per terminal record)\n");
    sb_f(b, "dag_edges=%" PRIu64 " longest=%" PRIu32 " chains_attaining_longest=%" PRIu64 "\n",
         an->dag_edges, an->longest, an->longest_count);
    for (uint32_t i = 0; i < an->nchains; i++) {
        const Lineage *c = &an->chains[i];
        sb_f(b, "%2" PRIu32 ". length=%" PRIu32 " shared_idf_micro=%" PRIu64 "\n", i + 1, c->len,
             c->weight);
        for (uint32_t k = 0; k < c->len; k++) {
            const Rec *r = &cat->h[c->node[k]];
            sb_f(b, "      %s", k ? "-> " : "   ");
            sb_txt(b, r->id);
            sb_f(b, " [c=");
            century_text(b, r);
            sb_f(b, "; ");
            sb_txt(b, r->scholar);
            sb_f(b, "]\n");
        }
    }
    sb_f(b, "\n(B) TOP HIGH-OVERLAP, SMALL-GAP BRIDGES (eligible=%" PRIu64 ")\n", an->eligible);
    for (uint32_t i = 0; i < an->nbridges; i++) {
        const Pair *p = &an->pairs[an->bridges[i]];
        sb_f(b, "%2" PRIu32 ". ", i + 1);
        sb_txt(b, cat->h[p->h].id);
        sb_f(b, " -> ");
        sb_txt(b, cat->m[p->t].id);
        sb_f(b, "\n      overlap=%" PRIu32 " gap=%" PRIu32 " idf_micro=%" PRIu64
                " jaccard_ppm=%" PRIu64 " contain_ppm=%" PRIu64 " ddeg=%" PRId64 " ddim=%" PRId64
                "\n      p=%" PRIu64 "/%" PRIu64 " p_holm=%" PRIu64 "/%" PRIu64 " (",
             p->overlap, p->gap, p->idf, p->jaccard_ppm, p->contain_ppm, p->ddelta, p->adelta,
             p->p_num, den, p->holm, den);
        sb_ratio(b, p->holm, den);
        sb_f(b, ")\n      missing=");
        tags_text(b, cat, p->missing);
        sb_f(b, "\n      transition=0x%02" PRIX32, p->flags);
        for (uint32_t k = 0; k < 8; k++)
            if (p->flags >> k & 1)
                sb_f(b, " %s", FLAG_NAMES[k]);
        sb_f(b, "\n");
    }
    sb_f(b, "\n(C) TOP CONVERGENCE HUBS (qualifying=%" PRIu64 ")\n", an->hubs_total);
    for (uint32_t i = 0; i < an->nhubs; i++) {
        const HistRow *r = &an->hubs[i];
        sb_f(b, "%2" PRIu32 ". ", i + 1);
        sb_txt(b, cat->h[r->h].id);
        sb_f(b, " targets=%" PRIu32 " total_idf_micro=%" PRIu64 "\n", r->matched, r->total);
    }
    sb_f(b, "\n(D) TOP ORPHANED HISTORICAL RECORDS (qualifying=%" PRIu64 ")\n", an->orphans_total);
    for (uint32_t i = 0; i < an->norphans; i++) {
        const HistRow *r = &an->orphans[i];
        sb_f(b, "%2" PRIu32 ". ", i + 1);
        sb_txt(b, cat->h[r->h].id);
        sb_f(b, " residual_micro=%" PRIu64 " own=%" PRIu64 " best=%" PRIu64 " best_target=",
             r->own - r->best, r->own, r->best);
        sb_txt(b, r->best_t == NONE ? "-" : cat->m[r->best_t].id);
        sb_f(b, "\n");
    }
}

static void kv_str(Sbuf *b, const char *key, const char *val)
{
    sb_f(b, "\"%s\": ", key);
    sb_js(b, val);
    sb_f(b, ", ");
}

static void century_json(Sbuf *b, const Rec *r)
{
    if (r->century_known)
        sb_f(b, "\"century_ce\": %" PRId64, r->century);
    else
        sb_f(b, "\"century_ce\": null");
}

static void render_json(const Catalog *cat, const Analysis *an, Sbuf *b)
{
    const uint64_t den = an->iters + 1;
    sb_f(b, "{\n  \"schema\": \"hist_op_matcher.results.v1\",\n");
    sb_f(b, "  \"catalog_fnv1a64\": \"0x%016" PRIx64 "\",\n", an->fingerprint);
    sb_f(b, "  \"counts\": {\"tags\": %" PRIu32 ", \"historical_operators\": %" PRIu32
            ", \"modern_frontier_classes\": %" PRIu32 ", \"pairs\": %" PRIu64
            ", \"raw_p_le_0_05\": %" PRIu64 ", \"holm_p_le_0_05\": %" PRIu64
            ", \"bridge_eligible_pairs\": %" PRIu64 ", \"hubs\": %" PRIu64
            ", \"orphan_candidates\": %" PRIu64 "},\n",
         cat->ntags, cat->nh, cat->nm, an->npairs, an->sig_raw, an->sig_holm, an->eligible,
         an->hubs_total, an->orphans_total);
    sb_f(b, "  \"null_model\": {\"name\": \"bipartite_degree_preserving_edge_swap\", "
            "\"matrix\": \"modern_frontier_classes x feature_vocabulary\", "
            "\"historical_side\": \"fixed\", \"preserves\": [\"row_sums\", \"column_sums\"], "
            "\"iterations\": %" PRIu64 ", \"seed\": \"0x%" PRIX64 "\", \"prng\": \"splitmix64\", "
            "\"edges\": %" PRIu64 ", \"burn_in_attempts_per_edge\": %u, "
            "\"thin_attempts_per_edge\": %u, \"attempts\": %" PRIu64 ", \"swaps\": %" PRIu64 "},\n",
         an->iters, an->seed, an->nedges, BURN_PER_EDGE, THIN_PER_EDGE, an->attempts, an->swaps);
    sb_f(b, "  \"holm\": {\"family_size\": %" PRIu64 ", \"p_den\": %" PRIu64
            ", \"min_p_holm_num\": %" PRIu64 ", \"attainable_floor_num\": %" PRIu64
            ", \"alpha_0_05_attainable\": %s, \"min_iterations_for_alpha_0_05\": %" PRIu64 "},\n",
         an->npairs, den, an->min_holm, holm_floor(an),
         holm_floor(an) * 20 <= den ? "true" : "false", iters_needed(an));
    sb_f(b, "  \"tags\": [");
    for (uint32_t t = 0; t < cat->ntags; t++) {
        sb_f(b, "%s\n    {\"bit\": %" PRIu32 ", ", t ? "," : "", t);
        kv_str(b, "tag", cat->tags[t]);
        sb_f(b, "\"df\": %" PRIu64 ", \"idf_micro\": %" PRIu64 "}", an->df[t], an->idf[t]);
    }
    sb_f(b, "\n  ],\n  \"lineage\": {\"dag_edges\": %" PRIu64 ", \"longest_length\": %" PRIu32
            ", \"chains_attaining_longest\": %" PRIu64
            ", \"selection\": \"best chain per terminal record\", \"chains\": [",
         an->dag_edges, an->longest, an->longest_count);
    for (uint32_t i = 0; i < an->nchains; i++) {
        const Lineage *c = &an->chains[i];
        sb_f(b, "%s\n    {\"rank\": %" PRIu32 ", \"length\": %" PRIu32
                ", \"shared_idf_micro\": %" PRIu64 ", \"nodes\": [",
             i ? "," : "", i + 1, c->len, c->weight);
        for (uint32_t k = 0; k < c->len; k++) {
            const Rec *r = &cat->h[c->node[k]];
            uint64_t prev = k ? cat->h[c->node[k - 1]].mask : 0;
            sb_f(b, "%s\n      {", k ? "," : "");
            kv_str(b, "id", r->id);
            kv_str(b, "scholar", r->scholar);
            century_json(b, r);
            sb_f(b, ", \"shared_with_previous\": ");
            tags_json(b, cat, r->mask & prev);
            sb_f(b, ", \"new_tags\": ");
            tags_json(b, cat, r->mask & ~prev);
            sb_f(b, "}");
        }
        sb_f(b, "\n    ]}");
    }
    sb_f(b, "\n  ]},\n  \"bridges\": [");
    for (uint32_t i = 0; i < an->nbridges; i++) {
        const Pair *p = &an->pairs[an->bridges[i]];
        const Rec *h = &cat->h[p->h], *t = &cat->m[p->t];
        sb_f(b, "%s\n    {\"rank\": %" PRIu32 ", ", i ? "," : "", i + 1);
        kv_str(b, "hist_id", h->id);
        kv_str(b, "target_id", t->id);
        kv_str(b, "scholar", h->scholar);
        century_json(b, h);
        sb_f(b, ", ");
        kv_str(b, "source_repo", h->repo);
        kv_str(b, "hist_symmetry_group", h->sym);
        kv_str(b, "target_symmetry_group", t->sym);
        sb_f(b, "\"lean_or_r4_verified\": %s, ",
             h->verified < 0 ? "null" : h->verified ? "true" : "false");
        kv_str(b, "unopened_higher_branch", h->branch);
        sb_f(b, "\n     \"overlap\": %" PRIu32 ", \"gap\": %" PRIu32 ", \"union\": %" PRIu32
                ", \"idf_overlap_micro\": %" PRIu64 ", \"jaccard_ppm\": %" PRIu64
                ", \"contain_ppm\": %" PRIu64 ", \"degree_delta\": %" PRId64
                ", \"arity_delta\": %" PRId64 ",\n     \"shared_tags\": ",
             p->overlap, p->gap, p->uni, p->idf, p->jaccard_ppm, p->contain_ppm, p->ddelta,
             p->adelta);
        tags_json(b, cat, p->inter);
        sb_f(b, ", \"missing_tags\": ");
        tags_json(b, cat, p->missing);
        sb_f(b, ",\n     \"transition_mask\": %" PRIu32 ", \"transitions\": [", p->flags);
        const char *sep = "";
        for (uint32_t k = 0; k < 8; k++) {
            if (p->flags >> k & 1) {
                sb_f(b, "%s\"%s\"", sep, FLAG_NAMES[k]);
                sep = ", ";
            }
        }
        sb_f(b, "],\n     \"ge_hits\": %" PRIu64 ", \"p_num\": %" PRIu64 ", \"p_den\": %" PRIu64
                ", \"p_holm_num\": %" PRIu64 ", \"p_holm_den\": %" PRIu64 ", \"p_holm\": \"",
             p->ge, p->p_num, den, p->holm, den);
        sb_ratio(b, p->holm, den);
        sb_f(b, "\"}");
    }
    sb_f(b, "\n  ],\n  \"convergence_hubs\": [");
    for (uint32_t i = 0; i < an->nhubs; i++) {
        const HistRow *r = &an->hubs[i];
        const char *sep = "";
        sb_f(b, "%s\n    {\"rank\": %" PRIu32 ", ", i ? "," : "", i + 1);
        kv_str(b, "hist_id", cat->h[r->h].id);
        kv_str(b, "scholar", cat->h[r->h].scholar);
        sb_f(b, "\"matched_targets\": %" PRIu32 ", \"total_idf_overlap_micro\": %" PRIu64
                ", \"targets\": [", r->matched, r->total);
        for (uint32_t j = 0; j < cat->nm; j++) {
            if (an->pairs[(size_t)r->h * cat->nm + j].overlap >= 3) {
                sb_f(b, "%s", sep);
                sb_js(b, cat->m[j].id);
                sep = ", ";
            }
        }
        sb_f(b, "]}");
    }
    sb_f(b, "\n  ],\n  \"orphaned_records\": [");
    for (uint32_t i = 0; i < an->norphans; i++) {
        const HistRow *r = &an->orphans[i];
        sb_f(b, "%s\n    {\"rank\": %" PRIu32 ", ", i ? "," : "", i + 1);
        kv_str(b, "hist_id", cat->h[r->h].id);
        kv_str(b, "scholar", cat->h[r->h].scholar);
        sb_f(b, "\"residual_micro\": %" PRIu64 ", \"own_idf_micro\": %" PRIu64
                ", \"best_target_idf_overlap_micro\": %" PRIu64 ", \"best_target_id\": ",
             r->own - r->best, r->own, r->best);
        if (r->best_t == NONE)
            sb_f(b, "null");
        else
            sb_js(b, cat->m[r->best_t].id);
        sb_f(b, ", \"tags\": ");
        tags_json(b, cat, cat->h[r->h].mask);
        sb_f(b, "}");
    }
    sb_f(b, "\n  ]\n}\n");
}

/* ---------- self-test ---------- */

static int g_failed;

static void check(bool ok, const char *what)
{
    if (!ok) {
        g_failed++;
        fprintf(stderr, "self-test FAIL: %s\n", what);
    }
}

static void section(const char *name, int before)
{
    printf("self-test %-34s %s\n", name, g_failed == before ? "PASS" : "FAIL");
}

static void test_bits(void)
{
    Rng r = {1};
    uint64_t idf[MAX_TAGS];
    uint32_t tf[MAX_TAGS] = {0};
    IdfLut lut;
    check(popcount64(0) == 0 && popcount64(UINT64_MAX) == 64 &&
          popcount64(UINT64_C(1) << 63) == 1, "popcount extremes");
    for (uint32_t t = 0; t < MAX_TAGS; t++)
        idf[t] = rng_below(&r, 10000000);
    lut_build(&lut, idf, MAX_TAGS);
    for (int n = 0; n < 20000; n++) {
        Rec h = {0}, t = {0};
        uint32_t c = 0;
        uint64_t sum = 0;
        h.mask = rng_next(&r) & rng_next(&r);
        t.mask = rng_next(&r) & rng_next(&r);
        h.degree = 5;
        t.degree = 2;
        t.arity = -1;
        Pair p = score_pair(&h, &t, &lut, tf);
        for (uint32_t k = 0; k < 64; k++) {
            if (h.mask >> k & t.mask >> k & 1) {
                c++;
                sum += idf[k];
            }
        }
        check(p.overlap == c && p.idf == sum, "overlap and idf sum against naive loop");
        check(p.overlap + p.gap == popcount64(t.mask), "overlap + gap = |target|");
        check(p.uni == popcount64(h.mask) + p.gap, "union = |hist| + gap");
        check((p.inter & p.missing) == 0 && (p.inter | p.missing) == t.mask, "target partition");
        check(p.ddelta == -3 && p.adelta == 0 && p.flags == 0, "metadata deltas");
    }
    Rec z = {0};
    Pair p = score_pair(&z, &z, &lut, tf);
    check(p.jaccard_ppm == 0 && p.contain_ppm == 0, "empty masks do not divide by zero");
    check(tag_flags("positivity_cone") == 4 && tag_flags("SOS_margin") == 4 &&
          tag_flags("finite_difference") == 8 && tag_flags("sector_x") == 16 &&
          tag_flags("matrix_lift") == 32 && tag_flags("quartic") == 64 &&
          tag_flags("formal_power_series") == 128 && tag_flags("con") == 0 &&
          tag_flags("quartic_matrix") == 96, "transition flags by tag substring");
}

static void test_log2(void)
{
    const uint64_t top = MAX_HIST + MAX_TARGETS + 1;
    check(log2_micro(1, 1) == 0 && log2_micro(8, 1) == 3000000 && log2_micro(3, 2) == 584963,
          "integer log2 known values");
    for (uint64_t n = 1; n <= top; n += n < 100 ? 1 : 59)
        for (uint64_t d = 1; d <= n; d++)
            check(log2_micro(n, d) ==
                  (uint64_t)llround(1000000.0 * log2((double)n / (double)d)),
                  "integer log2 against libm");
}

static bool parses(const char *s, size_t n)
{
    Arena a = {0};
    Err e = {{0}};
    bool ok = json_parse(s, n, &a, &e) != NULL;
    check(ok == !e.msg[0], "parser reports a message exactly when it fails");
    arena_free(&a);
    return ok;
}

static bool loads(const char *s)
{
    Arena a = {0};
    Err e;
    Catalog c;
    bool ok = catalog_load(s, strlen(s), &a, &c, &e) == 0;
    check(ok == !e.msg[0], "loader reports a message exactly when it fails");
    arena_free(&a);
    return ok;
}

static void sized_catalog(Sbuf *b, uint32_t tags, uint32_t hist, uint32_t targets)
{
    sb_f(b, "{\"feature_vocabulary\":[");
    for (uint32_t i = 0; i < tags; i++)
        sb_f(b, "%s\"t%" PRIu32 "\"", i ? "," : "", i);
    sb_f(b, "],\"historical_operators\":[");
    for (uint32_t i = 0; i < hist; i++)
        sb_f(b, "%s{\"id\":\"h%" PRIu32 "\",\"features\":[]}", i ? "," : "", i);
    sb_f(b, "],\"modern_frontier_classes\":[");
    for (uint32_t i = 0; i < targets; i++)
        sb_f(b, "%s{\"id\":\"m%" PRIu32 "\",\"features\":[]}", i ? "," : "", i);
    sb_f(b, "]}");
}

static void test_json(void)
{
    static const char *const good[] = {
        "{}", " [ ] ", "null", "-0", "0.5e-3", "[1,2,[3,{\"a\":null}]]", "\"\\u00e9\\ud83d\\ude00\"",
        "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"", "123456789012345678901234567890", "\"\xC3\xA9\"",
        "\"\\u0000\"", "-9223372036854775808"};
    static const char *const bad[] = {
        "", " ", "{", "[", "[1,]", "{\"a\":1,}", "{\"a\"}", "{a:1}", "{\"a\" 1}", "[1 2]", "01",
        "-", "+1", "1.", ".5", "1e", "1e+", "tru", "nul", "NaN", "'a'", "\"abc", "\"\\", "\"\\\"",
        "\"\\x\"", "\"\\u12\"", "\"\\u12G4\"", "\"\\ud800\"", "\"\\ud800\\u0041\"", "\"\\udc00\"",
        "\"a\nb\"", "\"\xC0\x80\"", "\"\xED\xA0\x80\"", "\"\xE2\x82\"", "\"\xFF\"", "{} {}", "[]x",
        "[}", "{\"a\":1]", "// c\n1"};
    for (size_t i = 0; i < sizeof good / sizeof good[0]; i++)
        check(parses(good[i], strlen(good[i])), good[i]);
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++)
        check(!parses(bad[i], strlen(bad[i])), bad[i]);
    check(!parses("1\0", 2), "raw NUL after value");

    char deep[2 * MAX_DEPTH + 4];
    memset(deep, '[', MAX_DEPTH);
    memset(deep + MAX_DEPTH, ']', MAX_DEPTH);
    check(parses(deep, 2 * MAX_DEPTH), "nesting at the limit");
    memset(deep, '[', MAX_DEPTH + 1);
    memset(deep + MAX_DEPTH + 1, ']', MAX_DEPTH + 1);
    check(!parses(deep, 2 * MAX_DEPTH + 2), "nesting past the limit");

    /* Vocabulary after the records, extras everywhere, escapes, null and BCE. */
    static const char rich[] =
        "{\"extra\":{\"features\":[1,{\"id\":2.5e3}]},\"historical_operators\":["
        "{\"id\":\"a\\u0062\\\"c\",\"scholar\":\"\\u0100\",\"century_ce\":-3,\"degree\":null,"
        "\"features\":[\"y\",\"y\"],\"lean_or_r4_verified\":true,\"junk\":[[],{\"id\":\"z\"}]},"
        "{\"id\":\"b\",\"features\":[],\"arity_dim\":7}],"
        "\"modern_frontier_classes\":[{\"id\":\"m\",\"degree\":4,\"features\":[\"x\",\"y\"]}],"
        "\"feature_vocabulary\":[\"x\",\"y\"]}";
    Arena a = {0};
    Err e;
    Catalog c;
    bool ok = catalog_load(rich, sizeof rich - 1, &a, &c, &e) == 0;
    check(ok, "rich catalog loads");
    if (ok) {
        check(c.ntags == 2 && c.nh == 2 && c.nm == 1, "record counts");
        check(!strcmp(c.h[0].id, "ab\"c") && !strcmp(c.h[0].scholar, "\xC4\x80"), "escapes");
        check(c.h[0].century == -3 && c.h[0].century_known, "BCE century");
        check(c.h[0].degree == -1 && c.h[0].arity == -1 && c.h[1].arity == 7, "null and missing");
        check(c.h[1].century == -1 && !c.h[1].century_known, "missing century is flagged");
        check(c.h[0].mask == 2 && c.h[1].mask == 0 && c.m[0].mask == 3, "tag bits");
        check(c.h[0].verified == 1 && c.h[1].verified == -1, "booleans");
    }
    arena_free(&a);

#define CAT(rec) "{\"feature_vocabulary\":[\"x\"],\"historical_operators\":[" rec \
                 "],\"modern_frontier_classes\":[]}"
    check(loads(CAT("{\"id\":\"a\",\"features\":[\"x\"]}")), "minimal record");
    check(!loads(CAT("{\"features\":[]}")), "missing id");
    check(!loads(CAT("{\"id\":\"a\"}")), "missing features");
    check(!loads(CAT("{\"id\":\"a\",\"features\":[\"q\"]}")), "unknown tag");
    check(!loads(CAT("{\"id\":\"a\",\"features\":[1]}")), "non-string tag");
    check(!loads(CAT("{\"id\":\"a\",\"features\":[],\"degree\":1.5}")), "fractional degree");
    check(!loads(CAT("{\"id\":\"a\",\"features\":[],\"degree\":\"2\"}")), "string degree");
    check(!loads(CAT("{\"id\":\"a\",\"features\":[],\"degree\":99999999999999999999}")),
          "overflowing degree");
    check(!loads(CAT("{\"id\":\"a\",\"id\":\"b\",\"features\":[]}")), "duplicate key");
    check(!loads(CAT("{\"id\":\"a\\u0000b\",\"features\":[]}")), "NUL inside id");
    check(!loads(CAT("7")), "non-object record");
#undef CAT
    check(!loads("[]"), "non-object root");
    check(!loads("{\"feature_vocabulary\":[]}"), "missing sections");

    static const struct {
        uint32_t t, h, m;
        bool ok;
    } sizes[] = {{64, 1024, 256, true}, {65, 1, 1, false}, {1, 1025, 1, false},
                 {1, 1, 257, false}, {0, 0, 0, true}};
    for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; i++) {
        Sbuf b = {0};
        sized_catalog(&b, sizes[i].t, sizes[i].h, sizes[i].m);
        check(loads(b.s) == sizes[i].ok, "capacity limits");
        sb_free(&b);
    }
}

static void test_null(void)
{
    /* Marginals on random matrices of varied density, checked every sample. */
    Rng r = {7};
    for (uint32_t trial = 0; trial < 6; trial++) {
        uint64_t rows[40], start[40];
        for (uint32_t i = 0; i < 40; i++) {
            rows[i] = rng_next(&r);
            if (trial % 3)
                rows[i] &= rng_next(&r);
            if (trial % 3 == 2)
                rows[i] &= rng_next(&r);
            start[i] = rows[i];
        }
        Chain c;
        chain_init(&c, rows, 40, trial);
        for (int s = 0; s < 300; s++) {
            chain_run(&c, 200);
            check(chain_marginals_ok(&c), "row and column marginals preserved");
        }
        check(c.swaps > 0 && memcmp(c.rows, start, sizeof start), "chain moves");
        /* Independent recount against the original matrix. */
        for (uint32_t i = 0; i < 40; i++)
            check(popcount64(c.rows[i]) == popcount64(start[i]), "row sum recount");
        for (uint32_t t = 0; t < 64; t++) {
            uint32_t x = 0, y = 0;
            for (uint32_t i = 0; i < 40; i++) {
                x += (uint32_t)(c.rows[i] >> t & 1);
                y += (uint32_t)(start[i] >> t & 1);
            }
            check(x == y, "column sum recount");
        }
        c.rows[0] ^= 1;
        check(!chain_marginals_ok(&c), "marginal check detects corruption");
        chain_free(&c);
    }

    /* Uniformity: compare visits with full enumeration of a 3 x 4 matrix space. */
    static const uint64_t small[3] = {3, 5, 8};
    static uint32_t visits[4096];
    const uint32_t samples = 60000;
    uint32_t states = 0;
    Chain c;
    memset(visits, 0, sizeof visits);
    chain_init(&c, small, 3, 11);
    chain_run(&c, 1000);
    for (uint32_t s = 0; s < samples; s++) {
        chain_run(&c, 50);
        visits[c.rows[0] | c.rows[1] << 4 | c.rows[2] << 8]++;
    }
    for (int pass = 0; pass < 2; pass++) {
        for (uint32_t x = 0; x < 4096; x++) {
            uint32_t col[4] = {0};
            bool in = true;
            for (uint32_t i = 0; i < 3; i++) {
                in = in && popcount64(x >> (4 * i) & 15) == c.row_deg[i];
                for (uint32_t t = 0; t < 4; t++)
                    col[t] += x >> (4 * i + t) & 1;
            }
            in = in && !memcmp(col, c.col_deg, sizeof col);
            if (!pass) {
                states += in;
            } else if (in) {
                int64_t e = samples / states, d = (int64_t)visits[x] - e;
                check(d * d <= 25 * e, "chain samples the matrix space uniformly");
            } else {
                check(visits[x] == 0, "chain never leaves the matrix space");
            }
        }
    }
    check(states > 3, "enumeration found several states");
    chain_free(&c);
}

/* 40 targets on tags 0..55; hist "plant" copies target m00, "ortho" uses 56..63. */
static void test_controls(void)
{
    Rng r = {99};
    Sbuf b = {0};
    char plant[256] = "";
    sb_f(&b, "{\"feature_vocabulary\":[");
    for (int i = 0; i < 64; i++)
        sb_f(&b, "%s\"t%d\"", i ? "," : "", i);
    sb_f(&b, "],\"modern_frontier_classes\":[");
    for (int j = 0; j < 40; j++) {
        uint64_t m = 0;
        char list[256];
        size_t n = 0;
        while (popcount64(m) < 8)
            m |= UINT64_C(1) << rng_below(&r, 56);
        for (int t = 0; t < 56; t++)
            if (m >> t & 1)
                n += (size_t)snprintf(list + n, sizeof list - n, "%s\"t%d\"", n ? "," : "", t);
        if (!j)
            memcpy(plant, list, n + 1);
        sb_f(&b, "%s{\"id\":\"m%02d\",\"features\":[%s]}", j ? "," : "", j, list);
    }
    sb_f(&b, "],\"historical_operators\":[{\"id\":\"plant\",\"features\":[%s]},"
             "{\"id\":\"ortho\",\"features\":[\"t56\",\"t57\",\"t58\",\"t59\",\"t60\",\"t61\","
             "\"t62\",\"t63\"]}]}", plant);
    Arena a = {0};
    Err e;
    Catalog c;
    Analysis an;
    bool ok = catalog_load(b.s, b.n, &a, &c, &e) == 0;
    check(ok, "control catalog loads");
    if (ok && analyze(&c, DEFAULT_ITERS, DEFAULT_SEED, &an) == 0) {
        const uint64_t den = DEFAULT_ITERS + 1;
        check(an.pairs[0].gap == 0 && an.pairs[0].p_num == 1,
              "planted exact match gives p = 1/(B+1)");
        check(an.pairs[0].holm == an.npairs && an.pairs[0].holm * 20 <= den,
              "planted match survives Holm");
        for (uint32_t j = 0; j < c.nm; j++) {
            const Pair *p = &an.pairs[c.nm + j];
            check(p->overlap == 0 && p->p_num == den && p->holm == den,
                  "orthogonal record gives p = 1");
        }
        check(an.norphans == 2 && !strcmp(c.h[an.orphans[0].h].id, "ortho") &&
              an.orphans[0].best_t == NONE, "orthogonal record is the top orphan");
        analysis_free(&an);
    }
    arena_free(&a);
    sb_free(&b);
}

static void test_holm(void)
{
    static const uint64_t p[4] = {10, 40, 30, 5}, want[4] = {30, 60, 60, 20};
    Key k[4];
    uint64_t adj[4];
    for (uint32_t i = 0; i < 4; i++)
        k[i] = (Key){{p[i]}, i};
    qsort(k, 4, sizeof *k, key_cmp);
    holm_adjust(p, 1000, k, 4, adj);
    check(!memcmp(adj, want, sizeof want), "Holm worked example");
    holm_adjust(p, 15, k, 4, adj);
    check(adj[0] == 15 && adj[1] == 15 && adj[2] == 15 && adj[3] == 15, "Holm cap at 1");
}

/* Reference recursion: longest chain ending at v, and how many attain it. */
static uint32_t brute(const Rec *h, uint32_t n, uint32_t v, uint64_t *cnt)
{
    uint32_t best = 1;
    *cnt = 1;
    for (uint32_t u = 0; u < n; u++) {
        uint64_t k;
        if (!dag_edge(&h[u], &h[v]))
            continue;
        uint32_t l = brute(h, n, u, &k) + 1;
        if (l > best) {
            best = l;
            *cnt = k;
        } else if (l == best) {
            *cnt += k;
        }
    }
    return best;
}

static void test_dag(void)
{
    Rng r = {5};
    static const char *const ids[12] = {"a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"};
    for (int trial = 0; trial < 200; trial++) {
        Rec h[12];
        Catalog c = {0};
        Analysis an;
        uint32_t best = 0;
        uint64_t cnt = 0;
        memset(h, 0, sizeof h);
        for (uint32_t i = 0; i < 12; i++) {
            h[i].id = ids[i];
            h[i].scholar = "";
            h[i].century = (int64_t)rng_below(&r, 9) - 4;
            h[i].century_known = rng_below(&r, 10) != 0;
            h[i].mask = rng_next(&r) & rng_next(&r) & 255;
        }
        c.h = h;
        c.nh = 12;
        c.ntags = 8;
        for (uint32_t t = 0; t < 8; t++)
            c.tags[t] = ids[t];
        if (analyze(&c, 1, 1, &an)) {
            check(false, "analysis of DAG fixture");
            continue;
        }
        for (uint32_t v = 0; v < 12; v++) {
            uint64_t k;
            uint32_t l = brute(h, 12, v, &k);
            if (l > best) {
                best = l;
                cnt = 0;
            }
            if (l == best)
                cnt += k;
        }
        check(an.longest == best && an.longest_count == cnt, "longest chain against brute force");
        for (uint32_t i = 0; i < an.nchains; i++)
            for (uint32_t k = 1; k < an.chains[i].len; k++)
                check(dag_edge(&h[an.chains[i].node[k - 1]], &h[an.chains[i].node[k]]),
                      "reported chain uses real edges");
        analysis_free(&an);
    }
}

/* Many exact ties; reversing both record lists must not change a single byte. */
static void test_ties(void)
{
    static const char *const sets[4] = {"\"p\",\"q\",\"r\"", "\"p\",\"q\",\"r\",\"s\"",
                                        "\"q\",\"r\",\"s\"", "\"p\",\"r\",\"s\",\"u\""};
    Sbuf out[2] = {{0}, {0}};
    for (int rev = 0; rev < 2; rev++) {
        Sbuf b = {0};
        sb_f(&b, "{\"feature_vocabulary\":[\"p\",\"q\",\"r\",\"s\",\"u\"],\"historical_operators\":[");
        for (int i = 0; i < 24; i++) {
            int k = rev ? 23 - i : i;
            sb_f(&b, "%s{\"id\":\"h%02d\",\"century_ce\":%d,\"features\":[%s]}", i ? "," : "", k,
                 k / 6, sets[k % 4]);
        }
        sb_f(&b, "],\"modern_frontier_classes\":[");
        for (int i = 0; i < 8; i++) {
            int k = rev ? 7 - i : i;
            sb_f(&b, "%s{\"id\":\"m%02d\",\"features\":[%s]}", i ? "," : "", k, sets[k % 4]);
        }
        sb_f(&b, "]}");
        Arena a = {0};
        Err e;
        Catalog c;
        Analysis an;
        bool ok = catalog_load(b.s, b.n, &a, &c, &e) == 0;
        check(ok, "tie catalog loads");
        if (ok && analyze(&c, 500, 3, &an) == 0) {
            render_text(&c, &an, &out[rev]);
            check(an.nbridges == TOP_BRIDGES && an.nchains == TOP_CHAINS, "tie fixture fills lists");
            for (uint32_t i = 1; i < an.nbridges; i++) {
                const Pair *x = &an.pairs[an.bridges[i - 1]], *y = &an.pairs[an.bridges[i]];
                if (x->holm == y->holm && x->idf == y->idf && x->gap == y->gap &&
                    x->overlap == y->overlap) {
                    int s = strcmp(c.h[x->h].id, c.h[y->h].id);
                    check(s < 0 || (s == 0 && strcmp(c.m[x->t].id, c.m[y->t].id) < 0),
                          "ties ordered by hist id, then target id");
                }
            }
            analysis_free(&an);
        }
        arena_free(&a);
        sb_free(&b);
    }
    check(out[0].n && out[0].n == out[1].n && !memcmp(out[0].s, out[1].s, out[0].n),
          "output independent of record order");
    sb_free(&out[0]);
    sb_free(&out[1]);
}

static int self_test(void)
{
    static const struct {
        const char *name;
        void (*fn)(void);
    } tests[] = {{"popcount and bitmask algebra", test_bits},
                 {"integer log2 / idf", test_log2},
                 {"JSON parser and loader", test_json},
                 {"null marginals and uniformity", test_null},
                 {"negative and positive controls", test_controls},
                 {"Holm step-down", test_holm},
                 {"chronological DAG vs brute force", test_dag},
                 {"deterministic tie-breaking", test_ties}};
    for (size_t i = 0; i < sizeof tests / sizeof tests[0]; i++) {
        int before = g_failed;
        tests[i].fn();
        section(tests[i].name, before);
    }
    printf("self-test overall: %s\n", g_failed ? "FAIL" : "PASS");
    return fflush(stdout) || g_failed ? 1 : 0;
}

/* ---------- command line ---------- */

static int usage(FILE *f)
{
    fprintf(f, "usage: hist_op_matcher <catalog.json> [--json-out <out.json>]\n"
               "                       [--null-iters N] [--seed S] [--self-test]\n");
    return 2;
}

static int parse_u64(const char *s, uint64_t *out)
{
    char *end;
    if (!digit((unsigned char)s[0]))
        return -1;
    errno = 0;
    unsigned long long v = strtoull(s, &end, s[0] == '0' && (s[1] == 'x' || s[1] == 'X') ? 16 : 10);
    if (errno || *end || v > UINT64_MAX)
        return -1;
    *out = v;
    return 0;
}

static int read_file(const char *path, Sbuf *b)
{
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "error: cannot open %s: %s\n", path, strerror(errno));
        return -1;
    }
    size_t got;
    do {
        sb_reserve(b, 65536);
        got = fread(b->s + b->n, 1, 65536, f);
        b->n += got;
    } while (got && b->n <= MAX_INPUT);
    bool bad = ferror(f) != 0;
    fclose(f);
    if (bad || b->n > MAX_INPUT) {
        fprintf(stderr, "error: %s: %s\n", path, bad ? "read failed" : "file too large");
        return -1;
    }
    return 0;
}

static int write_file(const char *path, const Sbuf *b)
{
    FILE *f = fopen(path, "wb");
    bool ok = f && fwrite(b->s, 1, b->n, f) == b->n;
    if (f && fclose(f))
        ok = false;
    if (!ok)
        fprintf(stderr, "error: cannot write %s: %s\n", path, strerror(errno));
    return ok ? 0 : -1;
}

int main(int argc, char **argv)
{
    const char *in = NULL, *out = NULL;
    uint64_t iters = DEFAULT_ITERS, seed = DEFAULT_SEED;
    bool test = false;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        const char *val = i + 1 < argc ? argv[i + 1] : NULL;
        if (!strcmp(a, "--self-test")) {
            test = true;
        } else if (!strcmp(a, "--help")) {
            usage(stdout);
            return 0;
        } else if (!strcmp(a, "--json-out") || !strcmp(a, "--null-iters") || !strcmp(a, "--seed")) {
            if (!val) {
                fprintf(stderr, "error: %s needs a value\n", a);
                return usage(stderr);
            }
            i++;
            if (a[2] == 'j') {
                out = val;
            } else if (a[2] == 'n') {
                if (parse_u64(val, &iters) || !iters || iters > MAX_ITERS) {
                    fprintf(stderr, "error: --null-iters must be in 1..%" PRIu64 "\n", MAX_ITERS);
                    return 2;
                }
            } else if (parse_u64(val, &seed)) {
                fprintf(stderr, "error: --seed must be a decimal or 0x-prefixed 64-bit integer\n");
                return 2;
            }
        } else if (a[0] == '-' || in) {
            fprintf(stderr, "error: unexpected argument %s\n", a);
            return usage(stderr);
        } else {
            in = a;
        }
    }
    if (test)
        return self_test();
    if (!in)
        return usage(stderr);
    if (out && !strcmp(in, out)) {
        fprintf(stderr, "error: --json-out would overwrite the input catalog\n");
        return 2;
    }

    Sbuf src = {0}, text = {0}, json = {0};
    Arena arena = {0};
    Catalog cat;
    Analysis an;
    Err err;
    int rc = 1;
    if (read_file(in, &src))
        goto done;
    if (catalog_load(src.s, src.n, &arena, &cat, &err)) {
        fprintf(stderr, "error: %s: %s\n", in, err.msg);
        goto done;
    }
    if (analyze(&cat, iters, seed, &an))
        goto done;
    if (an.dup_ids)
        fprintf(stderr, "warning: %" PRIu32 " duplicate record ids; ties use input order\n",
                an.dup_ids);
    an.fingerprint = UINT64_C(0xcbf29ce484222325);
    for (size_t i = 0; i < src.n; i++)
        an.fingerprint = (an.fingerprint ^ (unsigned char)src.s[i]) * UINT64_C(0x100000001b3);
    render_text(&cat, &an, &text);
    rc = 0;
    if (out) {
        render_json(&cat, &an, &json);
        rc = write_file(out, &json) ? 1 : 0;
    }
    if (fwrite(text.s, 1, text.n, stdout) != text.n || fflush(stdout)) {
        fprintf(stderr, "error: cannot write to stdout\n");
        rc = 1;
    }
    analysis_free(&an);
done:
    arena_free(&arena);
    sb_free(&src);
    sb_free(&text);
    sb_free(&json);
    return rc;
}
