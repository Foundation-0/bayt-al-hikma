#include "sahl_kernel.h"
#include <inttypes.h>
#include <stdio.h>

typedef struct { uint64_t hi, lo; } u128_t;

static u128_t mul(uint64_t x, uint64_t y)
{
    const uint64_t mask = UINT32_MAX;
    uint64_t a = x >> 32, b = x & mask, c = y >> 32, d = y & mask;
    uint64_t ac = a*c, ad = a*d, bc = b*c, bd = b*d;
    uint64_t mid = (bd >> 32) + (ad & mask) + (bc & mask);
    return (u128_t){ac + (ad >> 32) + (bc >> 32) + (mid >> 32),
                    (mid << 32) | (bd & mask)};
}

static u128_t add(u128_t x, u128_t y)
{
    uint64_t lo = x.lo + y.lo;
    return (u128_t){x.hi + y.hi + (lo < x.lo), lo};
}

static int cmp(u128_t x, u128_t y)
{
    if (x.hi != y.hi) return x.hi > y.hi ? 1 : -1;
    return (x.lo > y.lo) - (x.lo < y.lo);
}

static u128_t square(uint64_t x) { return mul(x, x); }

/* Greedy binary square root. Each accepted prefix has square <= x. */
static uint64_t isqrt128(u128_t x)
{
    uint64_t r = 0;
    for (uint64_t bit = UINT64_C(1) << 63; bit; bit >>= 1) {
        uint64_t next = r | bit;
        if (cmp(square(next), x) <= 0) r = next;
    }
    return r;
}

static uint64_t component(uint64_t rad, uint64_t d)
{
    return isqrt128((u128_t){rad, 0}) / d;
}

/* Here x.hi < d < 2^41. The shifted remainder fits in a word. */
static uint64_t divide(u128_t x, uint64_t d)
{
    uint64_t rem = x.hi, result = 0;
    for (int i = 63; i >= 0; --i) {
        rem = (rem << 1) | ((x.lo >> i) & 1);
        if (rem >= d) {
            rem -= d;
            result |= UINT64_C(1) << i;
        }
    }
    return result;
}

int sahl_boundary(uint64_t p, uint64_t q, uint64_t height)
{
    return cmp(mul(p*p-q*q, SAHL_ONE), mul(p, height));
}

int sahl_trace(unsigned shape, uint64_t p, uint64_t q, uint64_t a, uint64_t d,
               uint64_t height, ray_result *out)
{
    if (!out || shape > PARABOLOID || !q || p <= q || p > 256 ||
        !d || d > 25 || !a || a > (shape == HYPERBOLA ? 3*d : d) ||
        height != a*SAHL_ONE/d) return 0;
    uint64_t b = p*p-q*q, base = q*q*d*d, loss = 0;
    uint64_t c, length;
    if (shape == HYPERBOLA) {
        c = component(base + b*a*a, d);
        length = (q*c + p*q*SAHL_ONE)/b;
        /* Evaluate both cleared paths before rounding, preserving cancellation. */
        uint64_t distance = (p*c + q*q*SAHL_ONE)/b;
        uint64_t reference = (p*(c-q*SAHL_ONE) + q*(p+q)*SAHL_ONE)/b;
        out->opl = (int64_t)distance - (int64_t)reference;
    } else {
        uint64_t f = q*SAHL_ONE/(p-q), sag;
        if (shape == SPHERE) {
            c = component(q*q*(d*d-a*a), d);
            sag = SAHL_ONE - c/q;
            loss = p*p*a*a;
        } else {
            c = q*SAHL_ONE;
            sag = a*a*SAHL_ONE/(2*d*d);
            loss = b*a*a;
        }
        length = f+sag;
        uint64_t distance = isqrt128(add(square(length), square(height)));
        out->opl = (int64_t)distance - (int64_t)f - (int64_t)(p*sag/q);
    }
    out->transmitted = base >= loss;
    out->miss = -1;
    if (out->transmitted) {
        uint64_t intercept = (q*c + p*component(base-loss, d))/b;
        uint64_t diff = length > intercept ? length-intercept : intercept-length;
        u128_t product = mul(height, diff);
        if (product.hi >= intercept) return 0;
        uint64_t miss = divide(product, intercept);
        if (miss > INT64_MAX) return 0;
        out->miss = (int64_t)miss;
    }
    return 1;
}

#ifndef SAHL_LIBRARY
/* Canonical signed decimal rows. Limit each field before accumulation. */
static int read_row(FILE *file, int64_t *v, size_t count)
{
    int ch = fgetc(file);
    if (ch == EOF) return ferror(file) ? -1 : 0;
    for (size_t i = 0; i < count; ++i) {
        int neg = ch == '-';
        if (neg) ch = fgetc(file);
        if (ch < '0' || ch > '9') return -1;
        int64_t x = 0;
        do {
            x = 10*x + (ch-'0');
            if (x > INT64_C(1000000000000)) return -1;
            ch = fgetc(file);
            if (!x && (neg || (ch >= '0' && ch <= '9'))) return -1;
        } while (ch >= '0' && ch <= '9');
        v[i] = neg ? -x : x;
        if (i+1 == count) return ch == '\n' ? 1 : -1;
        if (ch != ' ') return -1;
        ch = fgetc(file);
    }
    return -1;
}

/* First bind every signed field to its generator. Reflection in the axis
   then lets us use magnitudes in the products. p <= 256 and k <= 32
   give U, |Y| < 2^19, normal components < 2^35 and q*|N| < 2^43. */
static int bench_row(const int64_t *v)
{
    int64_t a = v[0], h = v[1], k = v[2], m = v[3];
    if (h <= 0 || a <= h || a > 16 || k <= 0 || k > 32 || m <= -k || m >= k)
        return 0;
    int64_t p = a*a+h*h, q = a*a-h*h, b = 2*a*h;
    int64_t u = q*(k*k+m*m), y = 2*b*k*m, w = k*k - m*m;
    int64_t dx = q*(u+p*w), dy = -q*y, r = p*u+q*q*w;
    if (p > 256 || p*p-q*q != b*b || v[4] != p || v[5] != q ||
        v[6] != b || v[7] != u || v[8] != y || v[9] != w ||
        v[10] != dx || v[11] != dy || v[12] != r) return 0;
    if (y < 0) y = -y;
    if (dy < 0) dy = -dy;
    uint64_t nx = b*b*u, ny = q*q*y;
    return cmp(square(b*u), add(square(q*y), square(q*b*w))) == 0 &&
           cmp(add(square(q*(u+p*w)), square(q*y)), square(r)) == 0 &&
           cmp(add(mul(q*(u+p*w), q*ny), mul(q*y, q*nx)), mul(p*r, ny)) == 0 &&
           cmp(add(square(q*nx), square(q*ny)),
               add(square(p*ny), square(q*q*b*b*w))) == 0 &&
           cmp(add(square(dx), square(dy)), square(r)) == 0;
}

static int run(FILE *file, int bench)
{
    int64_t v[13];
    int status, seen = 0;
    uint64_t count[3] = {0};
    while ((status = read_row(file, v, bench ? 13 : 6)) == 1) {
        seen = 1;
        if (bench) {
            if (!bench_row(v)) return 4;
        } else {
            ray_result r;
            if (v[0] < 0 || v[0] > 2 ||
                !sahl_trace((unsigned)v[0], v[1], v[2], v[3], v[4], v[5], &r))
                return 5;
            count[v[0]] += r.transmitted;
            for (size_t i = 0; i < 6; ++i) printf("%" PRId64 " ", v[i]);
            printf("%d %" PRId64 " %" PRId64 "\n", r.transmitted, r.miss, r.opl);
        }
    }
    if (status < 0 || !seen) return 3;
    if (!bench)
        printf("survived %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
               count[0], count[1], count[2]);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    for (int i = 1; i <= 2; ++i) {
        FILE *file = fopen(argv[i], "rb");
        if (!file) return 2;
        int code = run(file, i == 1);
        if (fclose(file)) return 2;
        if (code) return code;
    }
    return fflush(stdout) || ferror(stdout) ? 2 : 0;
}
#endif
