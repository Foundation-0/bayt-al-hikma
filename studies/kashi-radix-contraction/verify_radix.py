# SPDX-License-Identifier: Apache-2.0
"""Recompute the chord, sine, rounding, carry, table and rotation witnesses."""

import json
import os
import stat
import sys
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

HALF = Q(1, 2)
TEN = 60**10


def scaled(x, n, bias=0):
    """Integer lattice index, n units per one. Nearest ties go up."""
    return (x * n + bias) // 1


def sex(digits):
    return sum(Q(d, 60**j) for j, d in enumerate(digits))


def expansion(x, places):
    out = []
    for _ in range(places + 1):
        a = x // 1
        out.append(a)
        x = (x - a) * 60
    return out


def radical(x):
    n = 10**50
    a = isqrt(x * n**2 // 1)
    return Q(a, n), Q(a + 1, n)


def constants():
    """sin(18-15) and its positive complementary cosine, rounded out."""
    a, A = radical(6)
    b, B = radical(2)
    d, D = radical(5)
    e = radical(10 + 2 * d)[0]
    E = radical(10 + 2 * D)[1]
    lo = ((a + b) * (d - 1) - (A - b) * E) / 16
    hi = ((A + B) * (D - 1) - (a - B) * e) / 16
    return {1: (lo, hi), 29: (radical(1 - hi**2)[0], radical(1 - lo**2)[1])}


def division(dividend, divisor, count):
    """Return [digit, remainder after subtraction, excess of cubes]."""
    x = Q(0)
    rows = []
    for j in range(count):
        n = 60**j
        digit = scaled(dividend / divisor, n)
        remainder = dividend - divisor * Q(digit, n)
        y = x + Q(digit, n)
        excess = y**3 - x**3
        rows.append([digit, remainder, excess])
        dividend = remainder + excess
        x = y
    return rows


def historical():
    chord = sex([6, 16, 49, 7, 59, 8, 56, 29, 40])
    sine = sex([3, 8, 24, 33, 59, 34, 28, 14, 29])
    first = division(3600 * chord, 10800, 10)
    second = division(900 * sine, 2700, 10)
    half = sex([r[0] for r in first]) / 2
    return dict(
        chord6=chord,
        sine3=sine,
        table1=first,
        table2=second,
        half=expansion(half, 10),
        half_nearest=expansion(Q(scaled(half, 60**9, HALF), 60**9), 9),
    )


def F(x):
    return 3 * x - 4 * x**3


def lock_window(i, j, n, bias):
    """Intersection for two indices. Left closed, right open, possibly empty."""
    a, z = sorted((F(Q(i, n)), F(Q(j, n))))
    return [z - 3 * bias / Q(n), a + 3 * (1 - bias) / Q(n)]


def fold_witness(sign):
    x = Q(sign, 2)
    return dict(x=x, c=F(x), multiplier=4 * x * x, curvature=8 * x, parameter=Q(1, 3))


def first_true(lo, stop, test):
    """Least true index of a false-then-true predicate, or stop."""
    while lo < stop:
        mid = (lo + stop) // 2
        if test(mid):
            stop = mid
        else:
            lo = mid + 1
    return lo


def root_cell(c, n):
    # Positive central branch. The two endpoints of the cell straddle c.
    right = first_true(0, n // 2 + 1, lambda j: F(Q(j, n)) >= c)
    return Q(right - 1, n), Q(right, n)


def locks(c, n, bias):
    """Inclusive indices on the full signed central grid. Empty if left > right."""
    m = n // 2

    def above(level):
        return first_true(-m, m + 1, lambda i: F(Q(i, n)) > level)

    left = above(c - 3 * (1 - bias) / Q(n))
    right = above(c + 3 * bias / Q(n)) - 1
    return [left, right]


def corrected(c):
    rows = division(54000 * c, 2700, 12)
    return [r[0] for r in rows]


def guard_errors(c, g):
    """Compare every intermediate to the exact value at the same prefix."""
    n = TEN * 60**g
    stored = Q(scaled(c, n), n)
    x = Q(0)
    misses = []
    for j in range(1, 11):
        square = Q(scaled(x * x, n), n)
        cube = Q(scaled(square * x, n), n)
        num = 15 * stored + 60 * cube
        ref = 15 * c + 60 * x**3
        quotient = Q(scaled(num / 45, n), n)
        pairs = dict(
            square=(square, x * x),
            cube=(cube, x**3),
            four_cube=(4 * cube, 4 * x**3),
            left=(15 * stored, 15 * c),
            right=(60 * cube, 60 * x**3),
            numerator=(num, ref),
            quotient=(quotient, ref / 45),
        )
        for name, (got, exact) in pairs.items():
            delta = scaled(got, TEN) - scaled(exact, TEN)
            if delta:
                misses.append([j, name, delta])
        x = Q(scaled(ref / 45, 60**j), 60**j)
    return misses


def raised_errors(sine, g):
    """Radius 60. Keep the division by 45 and subsequent shift distinct."""
    base = 60**9
    scale = base * 60**g
    stored = scaled(sine, scale)
    misses = []
    prefix = Q(0)
    for j in range(10):
        i = scaled(prefix, scale)
        square = i * i // scale
        cube = square * i // scale
        total = 900 * stored + cube
        divided = total // 45
        exact = 900 * sine + prefix**3
        for name, got, ref in [
            ("square", square, prefix**2),
            ("cube", cube, prefix**3),
            ("constant", 900 * stored, 900 * sine),
            ("sum", total, exact),
            ("div45", divided, exact / 45),
            ("shift", divided // 60, exact / 2700),
        ]:
            delta = got // 60**g - scaled(ref, base)
            if delta:
                misses.append([j + 1, name, delta])
        prefix = Q(scaled(exact / 2700, 60**j), 60**j)
    return misses


def orbit(c, n, bias, staged):
    """Zero seed. Exact integer equivalent of rounding with step 1/n."""
    i = 0
    offset = int(2 * bias)
    stored = scaled(c, n, bias)
    path = []
    for _ in range(3000):
        if staged:
            square = (2 * i * i + offset * n) // (2 * n)
            cube = (2 * square * i + offset * n) // (2 * n)
            j = (2 * (stored + 4 * cube) + 3 * offset) // 6
        else:
            j = scaled((c + 4 * Q(i, n) ** 3) / 3, n, bias)
        if i == j:
            return path
        path.append(j)
        i = j
    raise ArithmeticError("no lock within budget")


def dynamics(low, high):
    lo, hi = agree(root_cell(low, 60**22), root_cell(high, 60**22))
    runs = {}
    for mode, bias in [("floor", 0), ("nearest", HALF)]:
        a, z = agree(locks(low, TEN, bias), locks(high, TEN, bias))
        target = agree(scaled(lo, TEN, bias), scaled(hi, TEN, bias))
        results = []
        for staged in (False, True):
            attempts = []
            for g in range(3):
                n = TEN * 60**g
                path = agree(orbit(low, n, bias, staged), orbit(high, n, bias, staged))
                error = scaled(Q(path[-1], 60**g), 1, bias) - target
                attempts.append([len(path), error])
            results.append(attempts)
        runs[mode] = dict(
            locks=[a, z], count=z - a + 1, target=target, fused=results[0], staged=results[1]
        )
    return dict(root=[lo, hi], digits=expansion(lo, 16), runs=runs)


def radix(b):
    if type(b) is not int:
        raise TypeError("integer radix required")
    if b < 2:
        raise ValueError("radix")


def width(b, maximum):
    radix(b)
    if type(maximum) is not int:
        raise TypeError("integer maximum required")
    if maximum < 1:
        raise ValueError("positive maximum required")
    digits = 0
    while maximum:
        maximum //= b
        digits += 1
    return digits


def carry(b, d, shifts):
    if type(d) is not int:
        raise TypeError("integer digit count required")
    if type(shifts) is not list:
        raise TypeError("list of shifts required")
    if any(type(s) is not int for s in shifts):
        raise TypeError("integer shifts required")
    radix(b)
    if d < 1:
        raise ValueError("precision")
    if min(shifts) != 0:
        raise ValueError("normalise shifts first")
    maximum = (b**d - 1) * sum(b**i for i in shifts)
    size = width(b, maximum)
    return [maximum, size, size - d - max(shifts)]


def horner(b, digits):
    """Most significant digit first."""
    total = 0
    for a in digits:
        total = b * total + a
    return total


def cube_carry(b, digits):
    d = len(digits)
    shifts = [i + j + k for i in range(d) for j in range(d) for k in range(d)] * 4
    column = width(b, (b - 1) ** 3)
    padded = carry(b, column, shifts)
    maximum = 4 * (b**d - 1) ** 3
    # Shifted partial products, combined from the highest column down.
    coeff = [0] * (3 * d - 2)
    for i, a in enumerate(digits):
        for j, v in enumerate(digits):
            for k, w in enumerate(digits):
                coeff[i + j + k] += 4 * a * v * w
    return dict(
        column_digits=column,
        padded=padded,
        maximum=maximum,
        exact_digits=width(b, maximum),
        horner=horner(b, coeff),
    )


def interpolation(minutes, b):
    h = Q(22 * minutes, 7 * 180 * 60)
    linear = h * h / 8
    quadratic = h**3 * Q(153, 9 * 265)
    biruni = linear + 2 * quadratic
    # First k for which rounding is at most the analytic bound.
    orders = {}
    for name, bound, norm in [
        ("linear", linear, 1),
        ("parabola", quadratic, Q(5, 4)),
        ("qanun", biruni, Q(3, 2)),
    ]:
        k = 0
        while norm > 2 * b**k * bound:
            k += 1
        orders[name] = dict(analytic=bound, k=k, total_at_4=bound + Q(norm, 2 * b**4))
    k = 0
    while quadratic + Q(1, 8 * b**k) >= linear:
        k += 1
    return dict(minutes=minutes, orders=orders, parabola_better_from=k)


def ordinates(previous, centre, following, t):
    back = centre - previous
    forward = following - centre
    line = centre + t * forward
    difference = t * (1 - t) * (back - forward)
    return [line, line + difference / 2, line + difference]


def transverse_derivatives(r, relative):
    """First and third derivatives at initial contact, R = omega = 1."""
    absolute = 1 + relative
    return [1 - r + r * absolute, -(1 - r + r * absolute**3)]


def couple(t, n):
    """Unit outer radius. Include the transverse error for separate lookups."""
    a, s = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)

    def near(x):
        return Q(scaled(x, n, HALF), n)

    x, y = near(a), near(s)
    reflected = -y
    return dict(
        t=t,
        cos=a,
        sin=s,
        stored=[x, y],
        radial=x - a,
        norm_defect=x * x + y * y - 1,
        shared_y=(y + reflected) / 2,
        separate_y=(y + near(-s)) / 2,
        floor_y=Q(scaled(s, n) + scaled(-s, n), 2 * n),
    )


def agree(a, b):
    if a != b:
        raise ArithmeticError("interval endpoints disagree")
    return a


def certificate():
    angles = constants()
    low, high = angles[1]
    prefix = agree(corrected(low), corrected(high))
    source = historical()
    raised = {"table2": [], "corrected": []}
    guards = []
    for g in range(4):
        n = TEN * 60**g
        agree(scaled(low, n), scaled(high, n))
        guards.append(agree(guard_errors(low, g), guard_errors(high, g)))
        raised["corrected"].append(
            agree(raised_errors(60 * low, g), raised_errors(60 * high, g))
        )
        raised["table2"].append(raised_errors(source["sine3"], g))
    branches = {str(a): dynamics(l, h) for a, (l, h) in angles.items()}
    radices = {}
    for b in (2, 10, 60):
        digs = prefix[:10] if b == 60 else [b - 1] * 10
        radices[str(b)] = dict(
            cube=cube_carry(b, digs),
            tables=[interpolation(m, b) for m in (60, 15, 1)],
            rotations=[couple(t, b**3) for t in (Q(1, 2), Q(2, 3))],
        )
    fold = []
    windows = []
    for n in (9, 10, 60, 100):
        m = n // 2
        windows.append([n, lock_window(m, m + 1, n, 0), lock_window(m, m + 1, n, HALF)])
        for c in (1 - Q(2, n), 1 - Q(3, 2 * n), 1 - Q(1, n), Q(1)):
            fold.append([n, c, locks(c, n, 0), locks(c, n, HALF)])
    return dict(
        transmission=source,
        raised_errors=raised,
        inputs=angles,
        corrected=prefix,
        ten_place_errors=guards,
        branches=branches,
        radices=radices,
        fold=fold,
        windows=windows,
        jets=[fold_witness(s) for s in (-1, 1)],
        transverse=[
            transverse_derivatives(r, w) for r, w in [(HALF, -2), (Q(1, 3), -3), (HALF, -1)]
        ],
        square_midpoint=ordinates(Q(1), Q(0), Q(1), HALF),
        small_width=carry(2, 1, [0, 0, 0]),
    )


def render():
    return (json.dumps(certificate(), sort_keys=True, indent=2, default=str) + "\n").encode()


def verify(actual, expected):
    if type(actual) is not bytes:
        raise TypeError("bytes required")
    if type(expected) is not bytes:
        raise TypeError("bytes required")
    if actual != expected:
        raise ValueError("certificate mismatch")


def read_certificate(path, size):
    """Only a fixed-size, regular file may supply the comparison bytes."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise ValueError("regular file required")
        if info.st_size != size:
            raise ValueError("wrong certificate size")
        return os.read(fd, size + 1)
    finally:
        os.close(fd)


def main(argv):
    if argv == ["--standalone"]:
        sys.stdout.buffer.write(render())
        return
    if argv not in ([], ["--check"]):
        raise SystemExit("usage: verify_radix.py [--standalone | --check]")
    actual = render()
    path = Path(__file__).with_name("certificate.json")
    verify(actual, read_certificate(path, len(actual)))
    print("PASS")


if __name__ == "__main__":
    main(sys.argv[1:])
