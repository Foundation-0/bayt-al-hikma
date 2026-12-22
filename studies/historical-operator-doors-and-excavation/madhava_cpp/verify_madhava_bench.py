"""Exact rational witnesses and independent checks on the benchmark grid."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
import math
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def add(a, b, c=1):
    return [
        [x + c * y for x, y in zip(u, v, strict=True)]
        for u, v in zip(a, b, strict=True)
    ]


def mul(a, b):
    return [[sum(x * y for x, y in zip(u, v, strict=True)) for v in zip(*b)] for u in a]


def inv(a):
    n = len(a)
    w = [u + v for u, v in zip(a, eye(n))]
    for i in range(n):
        # All inversions here are SPD.
        p = w[i][i]
        require(p > 0, "pivot")
        w[i] = [x / p for x in w[i]]
        for k in range(n):
            if k != i:
                w[k] = [x - w[k][i] * y for x, y in zip(w[k], w[i])]
    return [u[n:] for u in w]


def power(a, k):
    z = eye(len(a))
    for _ in range(k):
        z = mul(z, a)
    return z


def witness(a):
    i = eye(len(a))
    zero = add(i, i, -1)
    m = add(i, a)
    b = inv(add(add(i, i), a))
    t = mul(a, b)
    require(t == mul(b, a) == mul(add(m, i, -1), inv(add(m, i))), "Cayley")
    require(mul(add(b, b), inv(add(i, t))) == inv(m), "inverse")
    neg = add(i, m, -1)
    s = zero
    for n in range(5):
        c = zero
        for j in range(9):
            g = add(s, mul(power(neg, n), c))
            defect = add(i, mul(m, g), -1)
            require(
                defect
                == mul(power(neg, n + j), power(b, j))
                == mul(power(neg, n), power(add(zero, t, -1), j)),
                f"defect {n=} {j=}",
            )
            c = add(c, mul(add(b, b), power(add(zero, t, -1), j)))
        s = add(s, power(neg, n))


radii = list(map(Q, ["0.5", "0.9", "0.99", "1", "1.5", "4"]))


def rate(r, n, j):
    return r ** (n + j) / ((1 + r) * (2 + r) ** j)


def exact():
    for x in radii + [Q(-999999, 1000000)]:
        witness([[x]])
    witness([[Q(1, 2), Q(1, 4)], [Q(1, 4), Q(1, 2)]])
    witness([[Q(x, 15) for x in row] for row in ((7, 1, 4), (1, 7, 4), (4, 4, 4))])
    for k in (2, 4, 6):
        u, v = Q(3, 4), Q(1, 2 * 10**k)
        witness([[u + v - 1, u - v], [u - v, u + v - 1]])
    h = Q(3, 2)
    mean = h / 2
    for a, target in zip((0, 2, 3), (h, Q(1), Q(15, 16))):
        top = (h + a * mean) / (1 + a)
        require(
            top == target and (top < 1) == (h - 1 < a * (1 - mean)),
            "historical damping",
        )
    for peak, a in product((h, Q(5, 2), Q(6)), (0, Q(3, 20), Q(1, 2), 1)):
        top = (peak + a * mean) / (1 + a)
        require((top < 2) == (peak - 2 < a * (2 - mean)), "system damping")
    require(rate(Q(1), 0, 1) == Q(1, 6) > rate(Q(4), 0, 1) == Q(2, 15), "interior mode")


def validate(rows):
    grid = set(product((16, 64, 256), radii, (0, 2, 4), (1, 2, 4, 8)))
    systems = set()

    def group(s, d, k, t, p=0, a=0, e=0):
        for bits in [32, 64] if s == "D" else [64]:
            for method in "Direct CG Chebyshev Neumann Cayley InnerCG".split():
                systems.add((s, d, k, t, p, a, e, bits, method, 0, 0))
        if s == "D" or (s == "C" and a == 0):
            for j in (2, 4):
                for method, n in (("Restart", 0), ("Rescue", 8)):
                    systems.add((s, d, k, t, p, a, e, 64, method, n, j))

    for d, k, t in product((64, 256), (1, 16, 64), (1e-6, 1e-10)):
        group("B", d, k, t)
    for p, a in product((1.5, 2.5, 6), (0, 0.15, 0.5, 1)):
        group("C", 128, 1, 1e-10, p, a)
    for e in (0.01, 0.0001, 0.000001):
        group("D", 16, 1, 1e-6, e=e)
    for x in rows:
        s, d, n, j = (x[k] for k in ("suite", "d", "N", "j"))
        require(type(x["ns"]) is int and x["ns"] > 0, "time")
        if s == "A":
            r = Q(str(x["rho"]))
            key = (d, r, n, j)
            require(key in grid, "spectral grid")
            grid.remove(key)
            require(x["flops"] == d * (3 + 2 * n + 4 * j), "flops")
            for field in ("error", "theory"):
                require(
                    x[field] >= 0
                    and abs(Q(str(x[field])) - rate(r, n, j)) < Q(1, 10**10),
                    field,
                )
            continue
        p, a, lo, hi, t, m = (x[k] for k in ("spike", "a", "lo", "hi", "tol", "method"))
        key = (s, d, x["K"], t, p, a, lo if s == "D" else 0, x["bits"], m, n, j)
        require(key in systems, "solver grid")
        systems.remove(key)
        if s == "C":
            tail = [0.05 + 0.7 / i**0.65 for i in range(1, 128)]
            mean = (sum(tail) + p) / 128
            require(
                abs(hi - (p + a * mean) / (1 + a)) < 1e-13
                and abs(lo - (tail[-1] + a * mean) / (1 + a)) < 1e-13,
                "spectrum",
            )
            require((hi < 2) == (p - 2 < a * (2 - mean)), "threshold")
        else:
            require((lo, hi) == ((1, 1.75) if s == "B" else (lo, 1.5)), "endpoints")
        v = x["residual"]
        require(math.isfinite(v) and v >= 0 and x["iterations"] > 0, "residual")
        require(
            (x["setup_ns"] > 0) == (m in ("Direct", "Cayley", "Rescue", "Restart")),
            "setup",
        )
        require((x["inner"] >= x["first_inner"] > 0) == (m == "InnerCG"), "inner")
        if j:
            require(
                x["iterations"] == j and (x["prefix_residual"] > 0) == bool(n), "prefix"
            )
        elif s != "D":
            require((v <= t) == (m != "Neumann" or hi < 2), "target")
        elif x["bits"] == 64 and m in ("Direct", "CG"):
            require(v <= t, "reference")
    require(not grid and not systems, "missing records")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tamper-test", action="store_true")
    args = parser.parse_args()
    exact()
    rows = json.loads(Path(__file__).with_name("bench_results.json").read_text())
    validate(rows)
    print("PASS exact Q 12 witnesses x 45 defects, Cayley, damping, interior mode")
    print("PASS 216 spectral records and 204 solver records")
    if args.tamper_test:
        count = 0
        for field, value in dict(error=7, theory=7, rho=8, ns=-1, flops=1).items():
            bad = [dict(rows[0], **{field: value})] + rows[1:]
            try:
                validate(bad)
            except RuntimeError as exc:
                print("REJECT", field, exc)
                count += 1
            else:
                raise RuntimeError("accepted " + field)
        print("PASS tamper", count)


if __name__ == "__main__":
    main()
