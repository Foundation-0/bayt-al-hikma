/* Lagrange form as an independent check of the Newton differences.
   Emit unreduced rational ordinates, including the scale of the nodes. */
#include <inttypes.h>
#include <stdio.h>

int main(void)
{
    for (int row = 0; row < 729; ++row) {
        int64_t x[3];
        for (int i = 0; i < 3; ++i)
            if (scanf("%13" SCNd64, &x[i]) != 1 || x[i] < 0 ||
                x[i] > 180 * INT64_C(46656000000))
                return 1;
        int n, d;
        if (scanf("%2d%1d", &n, &d) != 2 || d <= 0 || n < 0 || n > 2*d)
            return 1;
        /* Each coefficient has magnitude <= 4*d^2 with d <= 9. */
        int64_t p = x[0]*(n-d)*(n-2*d) - 2*x[1]*n*(n-2*d) + x[2]*n*(n-d);
        printf("%" PRId64 "/%" PRId64 "\n", p, 2*d*d*INT64_C(46656000000));
    }
    return getchar() != '\n' || getchar() != EOF || ferror(stdin) || fflush(stdout);
}
