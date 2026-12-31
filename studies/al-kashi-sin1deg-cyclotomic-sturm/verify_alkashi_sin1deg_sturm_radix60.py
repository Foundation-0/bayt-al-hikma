"""Cyclotomic trace construction, exact radical selection and Sturm isolation."""

from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt, lcm


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def trim(a):
    p = list(a)
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def combine(p, q, c=1):
    a = list(p) + [0] * max(0, len(q) - len(p))
    for k, v in enumerate(q):
        a[k] += c * v
    return trim(a)


def divide(p, q):
    r = p
    a = [0] * max(0, len(p) - len(q) + 1)
    while len(r) >= len(q):
        k = len(r) - len(q)
        a[k] = r[-1] if q[-1] == 1 else Q(r[-1], q[-1])
        r = combine(r, (0,) * k + q, -a[k])
    return tuple(a), r


@cache
def cyclotomic(n):
    p = (-1,) + (0,) * (n - 1) + (1,)
    for d in range(1, n):
        if n % d == 0:
            a, r = divide(p, cyclotomic(d))
            require(not r and all(v.denominator == 1 for v in a), "exact quotient")
            p = tuple(map(int, a))
    require(len(p) - 1 == sum(gcd(n, k) == 1 for k in range(1, n + 1)), "totient")
    return p


def real_poly(n):
    p = cyclotomic(n)
    m = len(p) // 2
    require(len(p) == 2 * m + 1 and p == p[::-1], "reciprocal")
    # z^k+z^(-k) at z+1/z=2x.
    prev, cur = (2,), (0, 2)
    out = (p[m],)
    for c in p[m + 1 :]:
        out = combine(out, cur, c)
        prev, cur = cur, combine((0,) + tuple(2 * v for v in cur), prev, -1)
    require(len(out) == m + 1 and out[-1] == 2**m and gcd(*out) == 1, "primitive")
    return out


def triple_compose(p):
    out = ()
    for a in reversed(p):
        out = combine((a,), combine((0,) + tuple(3 * v for v in out), (0, 0, 0) + out, -4))
    return out


def sturm(p):
    seq = [p, tuple(i * p[i] for i in range(1, len(p)))]
    while len(seq[-1]) > 1:
        _, r = divide(*seq[-2:])
        require(r, "multiple root")
        den = lcm(*(v.denominator for v in r))
        a = [int(-den * v) for v in r]
        seq.append(tuple(v // gcd(*a) for v in a))
    return seq


def scaled(p, x):
    # Homogenized Horner, multiplied by denominator^degree.
    n, d = x.numerator, x.denominator
    value, power = 0, 1
    for a in reversed(p):
        value = n * value + a * power
        power *= d
    return value


def variations(seq, x):
    v = [scaled(p, x) for p in seq]
    require(v[0] != 0, "endpoint root")
    signs = [a > 0 for a in v if a]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def radical():
    scale = 60**56

    def sqrt(x):
        n = isqrt(x * scale**2 // 1)
        a, b = Q(n, scale), Q(n + 1, scale)
        require(a * a <= x < b * b, "sqrt")
        return a, b

    a, b = sqrt(2)
    c, d = sqrt(5)
    e, f = sqrt(6)
    g, _ = sqrt(10 + 2 * c)
    _, h = sqrt(10 + 2 * d)
    require(e > b and c > 1, "interval signs")
    return ((e + a) * (c - 1) - (f - a) * h) / 16, ((f + b) * (d - 1) - (e - b) * g) / 16


def triple(x):
    return 3 * x - 4 * x**3


def sexagesimal(n, k):
    parts = []
    for _ in range(k):
        n, d = divmod(n, 60)
        parts.append(f"{d:02d}")
    return str(n) + ";" + ",".join(reversed(parts))


def run():
    p, s = real_poly(360), real_poly(120)
    require(len(p) == 49 and len(s) == 17 and triple_compose(s) == p, "trisection")
    print("P ascending", p)
    a, b = radical()
    B = Q(1, 16)
    require(0 < a < b < B and 12 * B**2 < 3 and b < triple(B), "small branch")
    seq = sturm(p)
    sseq = sturm(s)
    require(variations(sseq, a) - variations(sseq, b) == 1, "sin 3")
    require(variations(seq, 0) - variations(seq, B) == 1, "small branch uniqueness")
    # Each digit is selected by the radical enclosure, then certified by Sturm.
    n, D = 0, 1
    for k in range(1, 41):
        n *= 60
        D *= 60
        lo, hi = n, n + 60
        while hi - lo > 1:
            m = (lo + hi) // 2
            y = triple(Q(m, D))
            if y < a:
                lo = m
            else:
                require(b < y, "insufficient radical precision")
                hi = m
        n = lo
        x, y = Q(n, D), Q(n + 1, D)
        require(0 < x < y < B and triple(x) < a < b < triple(y), "cubic endpoints")
        require(variations(seq, x) == 24 and variations(seq, y) == 23, "Sturm cell")
    require(scaled(p, x) > 0 > scaled(p, y), "signs")
    print("Sturm variations", tuple(variations(seq, t) for t in (0, x, y, B)))
    print("cell numerator", n, "denominator", D)
    print("40 places", sexagesimal(n, 40))
    require(x * 10**68 // 1 == y * 10**68 // 1, "decimal cell")
    print("68 decimal places truncated", f"0.{x * 10**68 // 1:068d}")

    # Transmitted radius-60 chord and two reported sine readings.
    def pack(ds):
        z = 0
        for v in ds:
            z = 60 * z + v
        return z

    chord = pack((2, 5, 39, 26, 22, 29, 28, 32, 52, 33))
    reported = pack((1, 2, 49, 43, 11, 14, 44, 16, 26, 17))
    other = pack((1, 2, 49, 43, 11, 14, 44, 16, 19, 16))
    require(2 * reported == chord + 1, "rounded half chord")
    for name, r, common in (("half chord", reported, 9), ("other table", other, 8)):
        gap = 60**10 * x - r
        require(
            r // 60 ** (10 - common) == n // 60 ** (40 - common)
            and r // 60 ** (9 - common) != n // 60 ** (39 - common),
            "prefix",
        )
        require(variations(seq, Q(r, 60**10)) == variations(seq, Q(r + 1, 60**10)), "wrong cell")
        print(
            name,
            "common places",
            common,
            "error in 60^-10 units times 10^12 floored",
            gap * 10**12 // 1,
        )
        require(gap * 10**12 // 1 == (60**10 * y - r) * 10**12 // 1, "error floor")
    require(Q(1480, 1000) < 60**10 * x - reported < 60**10 * y - reported < Q(1481, 1000), "gap")
    require(
        n // 60**30 == reported + 1 and (2 * n + 60**30) // (2 * 60**30) == reported + 1, "tenth"
    )
    print("PASS: 40 nested radix-60 cells, truncation and rounding both end in 18 at ten places")


if __name__ == "__main__":
    run()
