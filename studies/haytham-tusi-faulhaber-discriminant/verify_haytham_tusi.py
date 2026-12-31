#!/usr/bin/env python3
"""Independent exact verifier for the Ibn al-Haytham / al-Tusi study.

Uses only `int` and `fractions.Fraction`; shares no code with the Lean sources.
Prints a deterministic JSON certificate and exits non-zero on any failure.
"""
import hashlib
import json
import sys
from fractions import Fraction

CHECKS = 0
FAILURES = []


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(label)


def pow_sum(m, n):
    return sum(k ** m for k in range(1, n + 1))


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def haytham():
    for m in range(13):
        for n in range(61):
            lhs = (n + 1) * pow_sum(m, n)
            rhs = pow_sum(m + 1, n) + sum(pow_sum(m, p) for p in range(1, n + 1))
            check(lhs == rhs, f"telescoping m={m} n={n}")
    for n in range(201):
        check(pow_sum(0, n) == n, f"S0 n={n}")
        check(2 * pow_sum(1, n) == n * (n + 1), f"S1 n={n}")
        check(6 * pow_sum(2, n) == n * (n + 1) * (2 * n + 1), f"S2 n={n}")
        check(4 * pow_sum(3, n) == n ** 2 * (n + 1) ** 2, f"S3 n={n}")
        check(30 * pow_sum(4, n) == n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n - 1), f"S4 n={n}")


def paraboloid():
    # Slice i of N contributes (N^2 - i^2)^2; the solid occupies 8/15 of n * n^4.
    target = Fraction(8, 15)
    prev_gap = None
    for n in range(1, 201):
        lower = sum((n * n - i * i) ** 2 for i in range(1, n + 1))
        upper = sum((n * n - i * i) ** 2 for i in range(0, n))
        check(upper == lower + n ** 4, f"gap n={n}")
        check(Fraction(lower, n ** 5) < target < Fraction(upper, n ** 5), f"pinch n={n}")
        gap = Fraction(upper - lower, n ** 5)
        check(gap == Fraction(1, n), f"gap=1/n n={n}")
        if prev_gap is not None:
            check(gap < prev_gap, f"gap decreasing n={n}")
        prev_gap = gap
    return str(target)


def faulhaber_wall():
    primes = [p for p in range(3, 98) if is_prime(p)]
    for p in primes:
        for m in range(1, p):
            r = pow_sum(m, p - 1) % p
            expected = p - 1 if m == p - 1 else 0
            check(r == expected, f"wall p={p} m={m}")
        for a in range(1, p):
            check(pow(a, p - 1, p) == 1, f"fermat p={p} a={a}")
    return primes


def tusi():
    grid = range(-30, 31)
    for a in grid:
        for x in grid:
            gap = 4 * a ** 3 - 27 * x * x * (a - x)
            check(gap == (3 * x - 2 * a) ** 2 * (3 * x + a), f"master a={a} x={x}")
            d = 3 * x - 2 * a
            check(gap == d * d * (3 * a + d), f"margin a={a} x={x}")
            check(x * x * (a - x) == (a - x) * (a - (a - x)) ** 2, f"duality a={a} x={x}")
            if a >= 0 and x >= 0:
                check(gap >= 0, f"bound a={a} x={x}")
            if a > 0 and x >= 0:
                check((gap == 0) == (3 * x == 2 * a), f"equality a={a} x={x}")
    for a in range(1, 31):
        crit = Fraction(2 * a, 3)
        for delta in (Fraction(k, 7) for k in range(-21, 22)):
            xq = crit + delta
            gapq = 4 * Fraction(a) ** 3 - 27 * xq * xq * (a - xq)
            check(gapq == 27 * a * delta ** 2 + 27 * delta ** 3, f"delta a={a} d={delta}")
        for c in range(1, 4 * a ** 3 // 27 + 1):
            if 27 * c < 4 * a ** 3:
                check(c * (4 * a ** 3 - 27 * c) > 0, f"disc a={a} c={c}")
    check(3 * 3 * (7 - 3) == 36 and 6 * 6 * (7 - 6) == 36, "witness pair")
    check(Fraction(3) < Fraction(14, 3) < Fraction(6), "witness order")


def main():
    haytham()
    ratio = paraboloid()
    primes = faulhaber_wall()
    tusi()
    cert = {
        "study": "haytham-tusi-faulhaber-discriminant",
        "checks": CHECKS,
        "failures": len(FAILURES),
        "paraboloid_ratio": ratio,
        "wall_primes": primes,
        "telescoping_range": {"m": [0, 12], "n": [0, 60]},
        "tusi_grid": [-30, 30],
    }
    body = json.dumps(cert, sort_keys=True, separators=(",", ":"))
    cert["sha256"] = hashlib.sha256(body.encode()).hexdigest()
    print(json.dumps(cert, sort_keys=True, indent=2))
    if FAILURES:
        for f in FAILURES[:20]:
            print("FAIL", f, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
