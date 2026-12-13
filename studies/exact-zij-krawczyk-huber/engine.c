/* Replay on certified integer nodes. One evaluation draws a complete random
   assignment and scores it against all five fixed flag vectors. */
#include <inttypes.h>
#include <stdio.h>
#include <time.h>
#include "fits.h"

enum { TABLES = 6, TESTS = TABLES * 2 * METHODS, TRIALS = 10000 };
static const char *names[] = {"ols", "lad", "sen", "huber", "weighted_huber"};

typedef struct {
    int table, changed, method, tp, fp, hits, adjusted;
    uint64_t assigned, flags, digest;
    Fit fit;
} Test;

static uint64_t word(uint64_t *seed)
{
    uint64_t z = (*seed += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static uint64_t assignment(uint64_t *state, int count)
{
    uint64_t mask = 0;
    while (count) {
        uint64_t z = word(state);
        if (z < (UINT64_MAX % ROWS + 1) % ROWS)
            continue;
        uint64_t bit = UINT64_C(1) << (z % ROWS);
        if (!(mask & bit)) {
            mask |= bit;
            --count;
        }
    }
    return mask;
}

static int size(uint64_t mask)
{
    int count = 0;
    for (; mask; mask &= mask - 1)
        ++count;
    return count;
}

static int change(int64_t value)
{
    for (int place = 1; place <= 60; place *= 60) {
        switch (value / place % 60) {
        case 10: return 40 * place;
        case 50: return -40 * place;
        case 3: return 5 * place;
        case 8: return -5 * place;
        case 20: return 20 * place;
        case 40: return -20 * place;
        }
    }
    return 0;
}

static bool experiment(const int64_t nodes[ROWS], int t, int m, Test block[METHODS])
{
    uint64_t seed = 100 * t + m, null_seed = (UINT64_C(1) << 63) + seed;
    uint64_t label = assignment(&seed, m);
    int64_t y[ROWS];
    for (int i = 0; i < ROWS; ++i) {
        y[i] = 7 + i + (7 * i + 3 * t) % 5 - 2;
        int delta = change(nodes[i] + y[i]);
        if (!delta)
            return false;
        if ((label >> i) & 1)
            y[i] += delta;
    }
    Fit fits[METHODS];
    if (!fit_all(y, fits))
        return false;
    for (int j = 0; j < METHODS; ++j) {
        Fit f = fits[j];
        uint64_t mask = 0;
        for (int i = 0; i < ROWS; ++i)
            if (llabs(fit_residual(f, i, y[i])) > 4 * f.d)
                mask |= UINT64_C(1) << i;
        block[j] = (Test){.table = t, .changed = m, .method = j, .fit = f,
                          .assigned = label, .flags = mask, .tp = size(mask & label),
                          .fp = size(mask & ~label)};
    }
    uint64_t digest = 0;
    for (int b = 0; b < TRIALS; ++b) {
        uint64_t trial = assignment(&null_seed, m);
        digest = 31 * digest + trial;
        for (int j = 0; j < METHODS; ++j)
            block[j].hits += size(block[j].flags & trial) >= block[j].tp;
    }
    for (int j = 0; j < METHODS; ++j)
        block[j].digest = digest;
    return true;
}

static void holm(Test tests[TESTS])
{
    /* Evaluate the step-down running maximum directly, including ties. */
    for (int j = 0; j < TESTS; ++j) {
        int multiplicity = 0;
        for (int k = 0; k < TESTS; ++k)
            multiplicity += tests[k].hits >= tests[j].hits;
        int bound = multiplicity * (tests[j].hits + 1);
        if (bound > TRIALS + 1)
            bound = TRIALS + 1;
        for (int k = 0; k < TESTS; ++k)
            if (tests[k].hits >= tests[j].hits && tests[k].adjusted < bound)
                tests[k].adjusted = bound;
    }
}

static int64_t choose(int n, int k)
{
    if (k > n)
        return 0;
    int64_t c = 1;
    for (int i = 1; i <= k; ++i)
        c = c * (n + 1 - i) / i;
    return c;
}

static void ratio(int64_t n, int64_t d)
{
    if (!d) {
        printf("\tNA");
        return;
    }
    int64_t a = llabs(n), b = d;
    while (b) {
        int64_t r = a % b;
        a = b;
        b = r;
    }
    printf("\t%" PRId64, n / a);
    if (d != a)
        printf("/%" PRId64, d / a);
}

static void report(Test r)
{
    printf("%d\t%d\t%s\t%010" PRIx64 "\t%010" PRIx64,
           r.table, r.changed, names[r.method], r.assigned, r.flags);
    Fit f = r.fit;
    ratio(f.a, f.d);
    ratio(f.b, f.d);
    ratio(llabs(f.a - 7 * f.d), f.d);
    ratio(llabs(f.b - f.d), f.d);
    printf("\t%d\t%d", r.tp, r.fp);
    int positives = r.tp + r.fp;
    ratio(r.tp, r.changed);
    ratio(r.tp, positives);
    ratio(r.fp, ROWS - r.changed);
    printf("\t%016" PRIx64 "\t%d", r.digest, r.hits);
    ratio(r.hits + 1, TRIALS + 1);
    ratio(r.adjusted, TRIALS + 1);
    int64_t tail = 0;
    for (int i = r.tp; i <= r.changed; ++i)
        tail += choose(positives, i) * choose(ROWS - positives, r.changed - i);
    ratio(tail, choose(ROWS, r.changed));
    putchar('\n');
}

int main(void)
{
    int64_t nodes[TABLES][ROWS];
    for (int t = 0; t < TABLES; ++t) {
        int prior = 0;
        for (int i = 0; i < ROWS; ++i) {
            int k;
            char end;
            if (scanf("%3d %13" SCNd64 "%c", &k, &nodes[t][i], &end) != 3 ||
                end != '\n' || k <= prior || k > 720 ||
                nodes[t][i] < 0 || nodes[t][i] > INT64_C(8398080000000))
                return 2;
            prior = k;
        }
    }
    if (getchar() != EOF || ferror(stdin))
        return 2;

    Test tests[TESTS];
    clock_t start = clock();
    for (int t = 0; t < TABLES; ++t) {
        Test *block = tests + 2 * METHODS * t;
        if (!experiment(nodes[t], t, 4, block) ||
            !experiment(nodes[t], t, 10, block + METHODS)) {
            fputs("ineligible row or uncertified fit\n", stderr);
            return 3;
        }
    }
    holm(tests);
    clock_t stop = clock();
    if (start == (clock_t)-1 || stop <= start)
        return 4;
    int64_t evaluations = TABLES * 2 * TRIALS;
    int64_t rate = evaluations * CLOCKS_PER_SEC / (stop - start);
    fprintf(stderr, "%" PRId64 " assignments/s (%" PRId64 " assignments)\n",
            rate, evaluations);
    if (rate < 500000)
        return 5;

    puts("table\tchanged\tmethod\tassigned_hex\tflags_hex\tintercept\tslope\t"
         "abs_intercept_error\tabs_slope_error\ttp\tfp\trecall\tprecision\tfpr\t"
         "null_hash\texceedances\tp\tholm\texact_tail");
    for (int k = 0; k < TESTS; ++k)
        report(tests[k]);
    return fflush(stdout) || ferror(stdout);
}
