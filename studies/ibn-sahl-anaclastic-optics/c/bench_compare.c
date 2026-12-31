#include "sahl_kernel.h"
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

static int boundary(void)
{
    const uint64_t p = UINT64_C(1) << 27, q = p/2;
    const uint64_t y = ((p*p-q*q)/p)*SAHL_ONE;
    int lost = 0;
    for (int offset = -1; offset <= 1; ++offset) {
        uint64_t h = y + offset;
        int sign = sahl_boundary(p, q, h);
        double b = (double)p*p - (double)q*q;
        double py = (double)p*((double)h/SAHL_ONE);
        double delta = b*b - py*py;
        int naive = (delta > 0) - (delta < 0);
        printf("TIR_OFFSET %d exact=%d double=%d\n", offset, sign, naive);
        if (sign != -offset) return 1;
        lost += sign != naive;
    }
    return lost == 0;
}

int main(void)
{
    if (boundary()) return 1;
    const unsigned runs = 1000000;
    for (unsigned shape = HYPERBOLA; shape <= SPHERE; ++shape) {
        uint64_t checksum = 0;
        clock_t start = clock();
        for (unsigned i = 0; i < runs; ++i) {
            ray_result r;
            unsigned a = i%25+1;
            if (!sahl_trace(shape, 3, 2, a, 25, a*SAHL_ONE/25, &r)) return 2;
            checksum += (uint64_t)r.miss + (uint64_t)r.opl + r.transmitted;
        }
        clock_t elapsed = clock()-start;
        if (elapsed <= 0) return 3;
        printf("THROUGHPUT_RAYS_PER_SEC %s %.0f checksum=%" PRIu64 "\n",
               shape == SPHERE ? "sphere" : "hyperbola",
               (double)runs*CLOCKS_PER_SEC/elapsed, checksum);
    }
    return 0;
}
