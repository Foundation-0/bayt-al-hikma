#ifndef ZIJ_FITS_H
#define ZIJ_FITS_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

enum { ROWS = 40, METHODS = 5 };
typedef struct { int64_t a, b, d; } Fit;  /* prediction (a + b*i)/d, d > 0 */

typedef struct { int64_t dy, dx; } Slope;

static int fit_compare_slope(const void *left, const void *right)
{
    const Slope *p = left, *q = right;
    int64_t cross = p->dy * q->dx - q->dy * p->dx;
    return (cross > 0) - (cross < 0);
}

static int fit_compare_integer(const void *left, const void *right)
{
    int64_t p = *(const int64_t *)left, q = *(const int64_t *)right;
    return (p > q) - (p < q);
}

static int64_t fit_residual(Fit f, int64_t i, int64_t y)
{
    return y * f.d - f.a - i * f.b;
}

static void fit_pairs(const int64_t y[ROWS], Fit *lad, Fit *sen)
{
    enum { PAIRS = ROWS * (ROWS - 1) / 2 };
    Slope slopes[PAIRS];
    int64_t count = 0, best = 0;

    /* The convex piecewise linear L1 loss attains a minimum at a vertex.
       A strict improvement keeps the first minimising pair in (i,j) order. */
    for (int64_t i = 0; i < ROWS; ++i) {
        for (int64_t j = i + 1; j < ROWS; ++j) {
            int64_t dx = j - i, dy = y[j] - y[i];
            slopes[count++] = (Slope){dy, dx};
            Fit line = {y[i] * dx - i * dy, dy, dx};
            int64_t loss = 0;
            for (int64_t k = 0; k < ROWS; ++k) {
                int64_t r = fit_residual(line, k, y[k]);
                loss += r < 0 ? -r : r;
            }
            if (count == 1 || loss * lad->d < best * dx) {
                *lad = line;
                best = loss;
            }
        }
    }

    /* Both medians average their two central order statistics. */
    qsort(slopes, PAIRS, sizeof slopes[0], fit_compare_slope);
    Slope p = slopes[PAIRS / 2 - 1], q = slopes[PAIRS / 2];
    int64_t b = p.dy * q.dx + q.dy * p.dx, d = 2 * p.dx * q.dx;
    int64_t offsets[ROWS];
    for (int64_t i = 0; i < ROWS; ++i)
        offsets[i] = y[i] * d - i * b;
    qsort(offsets, ROWS, sizeof offsets[0], fit_compare_integer);
    *sen = (Fit){offsets[ROWS / 2 - 1] + offsets[ROWS / 2], 2 * b, 2 * d};
}

static int64_t fit_weight(int64_t i, bool weighted)
{
    return weighted ? 4 + (10 <= i && i < 30) : 1;
}

/* With no pilot this is ordinary least squares. Otherwise solve the Huber
   score equations on the current linear pieces, with clipping at ±2. */
static bool fit_step(const int64_t y[ROWS], const Fit *pilot, bool weighted, Fit *next)
{
    int64_t xx = 0, x = 0, n = 0, xy = 0, sy = 0;
    for (int64_t i = 0; i < ROWS; ++i) {
        int64_t w = fit_weight(i, weighted);
        int64_t r = pilot ? fit_residual(*pilot, i, y[i]) : 0;
        int64_t c = pilot ? 2 * pilot->d : 0;
        int64_t z = y[i];
        if (r < -c || r > c) {
            z = r < 0 ? -2 : 2;
        } else {
            n += w;
            x += w * i;
            xx += w * i * i;
        }
        sy += w * z;
        xy += w * i * z;
    }
    int64_t d = n * xx - x * x;
    if (d <= 0)
        return false;
    *next = (Fit){xx * sy - x * xy, n * xy - x * sy, d};
    return true;
}

static bool fit_huber(const int64_t y[ROWS], Fit pilot, bool weighted, Fit *result)
{
    for (int64_t step = 0; step < 80; ++step) {
        Fit f;
        if (!fit_step(y, &pilot, weighted, &f))
            return false;
        int64_t s0 = 0, s1 = 0, strict = 0, c = 2 * f.d;
        for (int64_t i = 0; i < ROWS; ++i) {
            int64_t r = fit_residual(f, i, y[i]);
            strict += -c < r && r < c;
            int64_t score = fit_weight(i, weighted) * (r < -c ? -c : r > c ? c : r);
            s0 += score;
            s1 += i * score;
        }
        /* A zero gradient certifies optimality. Two strict inliers at
           distinct abscissae give positive local curvature in every direction. */
        if (s0 == 0 && s1 == 0 && strict >= 2) {
            *result = f;
            return true;
        }
        pilot = f;
    }
    return false;
}

static bool fit_all(const int64_t y[ROWS], Fit out[METHODS])
{
    /* With |y| <= 3000, x <= 39 and sum of weights <= 200, Cramer's
       determinant is <= 60840000 and |a| <= 365040000000, |b| <= 9360000000.
       Residual numerators and clipped score sums stay below 2 * 10^12 in
       magnitude. Pair loss cross products are below 11 * 10^8. */
    for (int64_t i = 0; i < ROWS; ++i)
        if (y[i] < -3000 || y[i] > 3000)
            return false;
    if (!fit_step(y, NULL, false, &out[0]))
        return false;
    fit_pairs(y, &out[1], &out[2]);
    return fit_huber(y, out[2], false, &out[3])
        && fit_huber(y, out[2], true, &out[4]);
}

#endif
