/* Base-60 fixed point, with binary64 confined to the final diagnostics. */
#include <ctype.h>
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>

enum { INPUT = 20, PLACES = 16, CUBE = 3 * PLACES };

static int read_digits(uint32_t *s)
{
    int c = getchar();
    for (int i = 1; i <= INPUT; ++i) {
        while (isspace(c)) c = getchar();
        if (!isdigit(c)) return 0;
        uint32_t v = 0;
        do {
            v = 10 * v + (c - '0');
            if (v >= 60) return 0;
            c = getchar();
        } while (isdigit(c));
        s[i] = v;
    }
    while (isspace(c)) c = getchar();
    return c == EOF && !ferror(stdin);
}

static void update(const uint32_t *s, uint32_t *x)
{
    uint32_t a[CUBE + 1] = {0};
    for (int i = 1; i <= INPUT; ++i) a[i] = s[i];
    /* At most 16^2 products per column. Including carries the bound is
       (4 * 16^2 * 59^3 + 59) * 60/59 < 2^28. */
    for (int i = 1; i <= PLACES; ++i)
        for (int j = 1; j <= PLACES; ++j)
            for (int k = 1; k <= PLACES; ++k)
                a[i+j+k] += 4 * x[i] * x[j] * x[k];
    for (int i = CUBE; i > 0; --i) {
        a[i-1] += a[i] / 60;
        a[i] %= 60;
    }
    /* Since s < 1 and x starts at zero, (s + 4x^3)/3 stays below 1/2.
       Divide only after carrying from all 48 places, then discard the tail. */
    uint32_t rem = a[0];
    for (int i = 1; i <= PLACES; ++i) {
        uint32_t v = 60 * rem + a[i];
        x[i] = v / 3;
        rem = v % 3;
    }
}

static void print_dyadic(double x)
{
    uint64_t d = 1;
    while (x != floor(x)) {
        x *= 2;
        d *= 2;
    }
    printf("%" PRIu64 "/%" PRIu64 "\n", (uint64_t)x, d);
}

static int diagnostics(uint32_t *x)
{
    if (FLT_RADIX != 2 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 ||
        fegetround() != FE_TONEAREST) return 0;

    /* Convert the final iterate to nearest even. In [2^-6,2^-5) one
       binary64 unit is 2^-58. Doubling leaves the exact remainder in x. */
    uint64_t n = 0;
    for (int bit = 0; bit < 58; ++bit) {
        uint32_t carry = 0;
        for (int j = PLACES; j > 0; --j) {
            uint32_t v = 2 * x[j] + carry;
            x[j] = v % 60;
            carry = v / 60;
        }
        n = 2 * n + carry;
    }
    if (n < (UINT64_C(1) << 52) || n >= (UINT64_C(1) << 53)) return 0;
    int sticky = 0;
    for (int i = 2; i <= PLACES; ++i) sticky |= x[i] != 0;
    if (x[1] > 30 || (x[1] == 30 && (sticky || n % 2))) ++n;

    const double f = ldexp((double)n, -58);
    volatile double v = f;
    uint64_t scale = 1;
    for (int i = 0; i < 9; ++i) {
        v *= 60;
        v -= floor(v);
        scale *= 60;
    }
    v *= 60;
    volatile double shift = 12.0 / (60 * scale);
    volatile double shifted = f + shift;
    shifted *= scale;
    if (nearbyint(v) != floor(v) || shifted - nearbyint(shifted) != 0.5) return 0;
    print_dyadic(v);
    print_dyadic(shifted);
    return 1;
}

int main(void)
{
    uint32_t s[INPUT + 1], x[PLACES + 1] = {0};
    if (!read_digits(s)) return 1;
    for (int i = 0; i < 9; ++i) {
        update(s, x);
        printf("0;");
        for (int j = 1; j <= PLACES; ++j)
            printf("%02" PRIu32 "%c", x[j], j == PLACES ? '\n' : ',');
    }
    return diagnostics(x) && !fflush(stdout) ? 0 : 1;
}
