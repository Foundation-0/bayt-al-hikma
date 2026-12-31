#ifndef SAHL_KERNEL_H
#define SAHL_KERNEL_H
#include <stdint.h>

#define SAHL_ONE (UINT64_C(1) << 32)
enum surface { HYPERBOLA, SPHERE, PARABOLOID };
typedef struct {
    int transmitted;
    int64_t miss, opl;
} ray_result;

/* Aperture a/d in vertex radii. The exact fraction accompanies its floor. */
int sahl_trace(unsigned shape, uint64_t p, uint64_t q, uint64_t a, uint64_t d,
               uint64_t height, ray_result *out);
/* Physical height in Q32.32, with 0 < q < p <= 2^31. */
int sahl_boundary(uint64_t p, uint64_t q, uint64_t height);
#endif
