# SPDX-License-Identifier: Apache-2.0
"""Exact checks for x³ + c = d x^k (k = 1 or 2, c,d positive).

The reference root count comes from Euclidean polynomial division over Q.
No certificates, code, or inputs are read from the formalization.
"""

import json
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from math import isqrt
from typing import Callable


def sign(x):
    return (x > 0) - (x < 0)


# Polynomial coefficients are in ascending order. Sturm variation ignores
# zero entries. We only query intervals whose endpoints are not roots.
def evaluate(poly, x):
    value = Q(0)
    for coefficient in reversed(poly):
        value = value * x + coefficient
    return value


def sturm(k, d, c):
    poly = [c, Q(0), Q(0), Q(1)]
    poly[k] = -d
    chain = [poly, [i * poly[i] for i in range(1, 4)]]
    while True:
        rem, divisor = chain[-2].copy(), chain[-1]
        while len(rem) >= len(divisor):
            scale = rem[-1] / divisor[-1]
            offset = len(rem) - len(divisor)
            for i, coef in enumerate(divisor):
                rem[offset + i] -= scale * coef
            while rem and not rem[-1]:
                rem.pop()
        if not rem:
            return chain
        chain.append([-v for v in rem])


def variations(chain, x=None):
    values = [p[-1] if x is None else evaluate(p, x) for p in chain]
    nonzero = [sign(v) for v in values if v]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


def regime(k, d, c):
    return sign(4 * d**3 - 27 * c ** (3 - k))


def separator(k, d, c):
    return 3 * c / (2 * d) if k == 1 else 2 * d / 3


def refine(f, lo, hi):
    mid = (lo + hi) / 2
    if f(mid) == 0:
        return mid, mid
    return (mid, hi) if sign(f(mid)) == sign(f(lo)) else (lo, mid)


def gap(k, d, x, multiplier=2):
    """Coefficients of (x-m)²(x+2m-b) in 1,m with m² rational.

    In the linear case m = sqrt(d/3) may be irrational. Multiply the two
    factors in Q[M]/(M²-d/3) to test the identity without rounding m.
    """
    if k == 2:
        m = 2 * d / 3
        return (x - m) ** 2 * (x + multiplier * m - d), Q(0)
    square = d / 3
    u, v = x * x + square, -2 * x
    return u * x + v * multiplier * square, v * x + u * multiplier


@dataclass(frozen=True)
class Rule:
    regime: Callable = regime
    separator: Callable = separator
    refine: Callable = refine
    gap: Callable = gap


class Rejected(Exception):
    pass


def require(ok, invariant):
    if not ok:
        raise Rejected(invariant)


def check(k, d, c, depth, rule=Rule()):
    chain = sturm(k, d, c)
    count = variations(chain, Q(0)) - variations(chain)
    require(rule.regime(k, d, c) + 1 == count, "distinct roots")

    def f(x):
        return x**3 + c - d * x**k

    right = d + 1 if k == 1 else d
    for x in (Q(0), d / 3, right, c / (d + 1)):
        loss = evaluate(chain[0], x) - c
        target = (loss, 2 * d / 3) if k == 1 else (loss + 4 * d**3 / 27, Q(0))
        require(rule.gap(k, d, x) == target, "peak residual")
    pivot = rule.separator(k, d, c)
    if k == 1:
        scaled = 8 * d**3 * f(pivot)
        expected = c * (27 * c**2 - 4 * d**3)
    else:
        scaled = 27 * f(pivot)
        expected = 27 * c - 4 * d**3
    require(scaled == expected, "split identity")
    if count == 0:
        return count
    require(0 < pivot < right, "interior split")
    if count == 1:
        require(f(pivot) == evaluate(chain[1], pivot) == 0 and
                6 * pivot + 2 * chain[0][2] > 0, "double root")
        return count
    require(f(pivot) < 0, "negative split")
    for lo, hi, orientation in ((Q(0), pivot, 1), (pivot, right, -1)):
        width = hi - lo
        for j in range(1, depth + 1):
            a, b = rule.refine(f, lo, hi)
            require(lo <= a <= b <= hi, "nested")
            if a == b:
                require(evaluate(chain[0], a) == 0, "exact hit")
            else:
                require((b - a) * 2**j == width, "dyadic width")
                require(sign(evaluate(chain[0], a)) == orientation ==
                        -sign(evaluate(chain[0], b)), "orientation")
            lo, hi = a, b
        if lo < hi:
            require(variations(chain, lo) - variations(chain, hi) == 1, "isolation")
    return count


def cases():
    grid = sorted({Q(i, j) for i in range(1, 7) for j in range(1, 7)})
    for k in (1, 2):
        for d in grid:
            for c in grid:
                yield k, d, c, 16
        for m in (Q(1, 11), Q(5, 7), Q(73, 5)):
            d, peak = (3 * m * m, 2 * m**3) if k == 1 else (3 * m / 2, m**3 / 2)
            for offset in (-1, 0, 1):
                yield k, d, peak * (1 + Q(offset, 2**180)), 128
    # Two adjacent dyadics straddling the irrational peak for d = 2.
    scale = 2**180
    floor = isqrt(32 * scale**2 // 27)
    for n in (floor, floor + 1):
        yield 1, Q(2), Q(n, scale), 128
    # Exact hits at the first left and first right midpoints respectively.
    for c in (Q(27, 4), Q(675, 64)):
        yield 2, Q(9, 2), c, 32


def kill_mutants():
    base = Rule()
    threshold = (1, Q(3), Q(2))
    just_above = (1, Q(3), Q(2) + Q(1, 2**180))
    left_hit = (2, Q(3), Q(2))
    right_hit = (2, Q(3), Q(25, 8))
    tests = [
        ("merge tangent with two roots", threshold, "distinct roots",
         replace(base, regime=lambda k, d, c: 1 if regime(k, d, c) >= 0 else -1)),
        ("round before classifying", just_above, "distinct roots",
         replace(base, regime=lambda k, d, c: regime(k, d, c.limit_denominator(10**9)))),
        ("swap the powers of c", left_hit, "distinct roots",
         replace(base, regime=lambda k, d, c: regime(3 - k, d, c))),
        ("omit the factor 3/2", threshold, "split identity",
         replace(base, separator=lambda k, d, c: c / d)),
        ("halve the maximum location", right_hit, "split identity",
         replace(base, separator=lambda k, d, c: d / 3)),
        ("drop one copy of m", threshold, "peak residual",
         replace(base, gap=lambda k, d, x: gap(k, d, x, 1))),
        ("add one copy of m", left_hit, "peak residual",
         replace(base, gap=lambda k, d, x: gap(k, d, x, 3))),
        ("expand the interval", right_hit, "nested",
         replace(base, refine=lambda f, lo, hi: (lo - 1, hi))),
        ("stall", left_hit, "dyadic width",
         replace(base, refine=lambda f, lo, hi: (lo, hi))),
        ("always take left", right_hit, "orientation",
         replace(base, refine=lambda f, lo, hi: (lo, (lo + hi) / 2))),
        ("declare a false hit", left_hit, "exact hit",
         replace(base, refine=lambda f, lo, hi: (hi, hi))),
    ]
    for name, args, invariant, mutant in tests:
        check(*args, 4, base)
        try:
            check(*args, 4, mutant)
        except Rejected as exc:
            if str(exc) != invariant:
                raise
        else:
            raise RuntimeError(f"mutant survived: {name}")
    return len(tests)


def main():
    counts = [[0, 0, 0], [0, 0, 0]]
    steps = 0
    for k, d, c, depth in cases():
        roots = check(k, d, c, depth)
        counts[k - 1][roots] += 1
        if roots == 2:
            steps += 2 * depth
    print(json.dumps({
        "cases": sum(map(sum, counts)),
        "k1_counts_0_1_2": counts[0],
        "k2_counts_0_1_2": counts[1],
        "refinements": steps,
        "mutants_killed": kill_mutants(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
