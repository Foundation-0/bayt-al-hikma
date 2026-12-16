# SPDX-License-Identifier: Apache-2.0
"""Independent series, integer long division, local grid and adversarial checks."""

import importlib.util
import itertools
import os
import tempfile
import unittest
from fractions import Fraction as R
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("radix", HERE / "verify_radix.py")
v = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(v)
BASE = 60**10
DIGITS = [1, 2, 49, 43, 11, 14, 44, 16, 26, 18, 28, 49]


def arctan(d):
    terms = [R((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(40)]
    return sum(terms), sum(terms[:-1])


def sine(angle):
    # Consecutive alternating sums bound pi by Machin, then sine on [0, pi/2).
    l, h = arctan(5)
    p, q = arctan(239)
    lower, upper = (16 * l - 4 * q) * angle / 180, (16 * h - 4 * p) * angle / 180
    n = 10**54

    def series(x, count):
        return sum((-1) ** i * x ** (2 * i + 1) / factorial(2 * i + 1) for i in range(count))

    return series(R(lower * n // 1, n), 26), series(R(upper * n // 1 + 1, n), 27)


def packed(digits):
    return sum(d * 60**i for i, d in enumerate(reversed(digits)))


def quantise(x, n, near):
    i, r = divmod(x.numerator * n, x.denominator)
    return R(i + int(near and 2 * r >= x.denominator), n)


def reference_run(c, n, near, staged):
    def store(x):
        return quantise(x, n, near)

    x = R(0)
    indices = []
    for _ in range(900):
        if staged:
            y = store((store(c) + 4 * store(store(x * x) * x)) / 3)
        else:
            y = store(c / 3 + R(4, 3) * x * x * x)
        if x == y:
            return indices
        indices.append(int(y * n))
        x = y
    raise RuntimeError("no stabilisation")


class Proofs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = v.certificate()

    def test_primary_tables(self):
        source = self.data["transmission"]
        for key, num, den, divisor, expected in [
            (
                "table1",
                packed([6, 16, 49, 7, 59, 8, 56, 29, 40]),
                60**6,
                10800,
                [2, 5, 39, 26, 22, 29, 28, 32, 52, 33],
            ),
            (
                "table2",
                packed([47, 6, 8, 29, 53, 37, 3, 37, 15]),
                60**7,
                2700,
                [1, 2, 49, 43, 11, 14, 44, 16, 19, 16],
            ),
        ]:
            self.assertEqual([r[0] for r in source[key]], expected)
            last = 0
            for j, (digit, rem, change) in enumerate(source[key]):
                scale = 60**j
                point = last + digit
                # Evaluate the full numerator at the OLD prefix, no residual reuse.
                top = num * scale**3 + den * last**3
                bot = den * scale**2 * divisor
                self.assertEqual(top // bot, point)
                self.assertEqual(rem, R(top % bot, den * scale**3))
                self.assertEqual(change * scale**3, point**3 - last**3)
                last = 60 * point
        self.assertEqual(source["half"], DIGITS[:9] + [16, 30])
        self.assertEqual(source["half_nearest"], DIGITS[:9] + [17])
        self.assertEqual(self.data["corrected"], DIGITS)

    def test_series_and_guard_places(self):
        for angle in (1, 29):
            l, h = self.data["branches"][str(angle)]["root"]
            x, y = sine(angle)
            self.assertTrue(l < x < y < h)
            self.assertEqual(
                x * 60**16 // 1, packed(self.data["branches"][str(angle)]["digits"])
            )
            self.assertEqual(h - l, R(1, 60**22))
            a, z = self.data["inputs"][angle]
            u, w = sine(angle * 3)
            self.assertLess(max(a, u), min(z, w))
            self.assertTrue(3 * l - 4 * l**3 < a < z < 3 * h - 4 * h**3)
        x, y = sine(1)
        err = x * BASE - packed(DIGITS[:9] + [17])
        self.assertTrue(R(1480, 1000) < err < R(1481, 1000))
        self.assertLess(y * BASE - packed(DIGITS[:10]), R(1, 2))
        for g in range(4):
            # Rebuild all seven columns as scaled integers from the sine series.
            n = BASE * 60**g
            c = sine(3)[0]
            missed = []
            for j in range(10):
                i = packed(DIGITS[:j]) * 60 ** (10 + g - j)
                square = i * i // n
                cube = square * i // n
                left = 15 * (c * n // 1)
                num = left + 60 * cube
                x = R(i, n)
                pairs = [
                    ("square", square, x * x),
                    ("cube", cube, x**3),
                    ("four_cube", 4 * cube, 4 * x**3),
                    ("left", left, 15 * c),
                    ("right", 60 * cube, 60 * x**3),
                    ("numerator", num, 15 * c + 60 * x**3),
                    ("quotient", num // 45, (c + 4 * x**3) / 3),
                ]
                for name, got, exact in pairs:
                    diff = got // 60**g - exact * BASE // 1
                    if diff:
                        missed.append([j + 1, name, diff])
            self.assertEqual(missed, self.data["ten_place_errors"][g])
            self.assertEqual(bool(missed), g < 3)
            self.assertEqual(any(m[1] == "quotient" for m in missed), g == 0)

    def test_raised_divisor(self):
        table = self.data["transmission"]
        for name, value, digits in [
            ("table2", table["sine3"], [r[0] for r in table["table2"]]),
            ("corrected", sine(3)[0] * 60, DIGITS[:10]),
        ]:
            for g, misses in enumerate(self.data["raised_errors"][name]):

                def store(x):
                    return quantise(x, 60 ** (9 + g), False)

                failures = []
                for j in range(10):
                    p = R(packed(digits[:j]), 60 ** max(0, j - 1))
                    sq = store(p * p)
                    cube = store(sq * p)
                    total = 900 * store(value) + cube
                    ref = 900 * value + p**3
                    quotient = store(total / 45)
                    for label, got, target in [
                        ("square", sq, p * p),
                        ("cube", cube, p**3),
                        ("constant", 900 * store(value), 900 * value),
                        ("sum", total, ref),
                        ("div45", quotient, ref / 45),
                        ("shift", store(quotient / 60), ref / 2700),
                    ]:
                        diff = got * 60**9 // 1 - target * 60**9 // 1
                        if diff:
                            failures.append([j + 1, label, diff])
                self.assertEqual(misses, failures)
                self.assertFalse(any(m[1] == "shift" for m in misses))
                self.assertEqual(bool(misses), g < (1 if name == "table2" else 3))

    def test_locks_and_orbits(self):
        for angle in (1, 29):
            data = self.data["branches"][str(angle)]
            c = sine(3 * angle)[0]
            for near, name in enumerate(("floor", "nearest")):
                row = data["runs"][name]
                a, z = row["locks"]
                for i in range(a - 2, z + 3):
                    x = R(i, BASE)
                    self.assertEqual(
                        quantise(c / 3 + 4 * x**3 / 3, BASE, near) == x, a <= i <= z
                    )
                self.assertEqual(row["count"], 1 if angle == 1 else 17 - near)
                for staged, kind in enumerate(("fused", "staged")):
                    for g, (steps, error) in enumerate(row[kind]):
                        n = BASE * 60**g
                        path = reference_run(c, n, near, staged)
                        self.assertEqual(len(path), steps)
                        self.assertEqual(
                            path, v.orbit(self.data["inputs"][angle][0], n, R(near, 2), staged)
                        )
                        result = quantise(R(path[-1], n), BASE, near)
                        target = quantise(sine(angle)[0], BASE, near)
                        self.assertEqual((result - target) * BASE, error)

    def test_absorption(self):
        for i in range(-30, 31):
            a = R(i, 60)
            c = 3 * a - 4 * a**3
            for j in range(31 - abs(i)):
                r = R(j, 60)
                radius_bound = (1 - 4 * a * a) * r - 4 * abs(a) * r * r - 4 * r**3 / 3
                margin = min((c - v.F(a - r)) / 3, (v.F(a + r) - c) / 3)
                self.assertEqual(margin, radius_bound)
                self.assertTrue(0 <= margin <= (1 - abs(c)) / 3)
                self.assertEqual(margin == (1 - abs(c)) / 3, abs(i) + j == 30)

    def test_windows(self):
        for n, down, up in self.data["windows"]:
            m = n // 2
            for near, (l, h) in enumerate((down, up)):
                for c, result in [
                    (l - R(1, n**4), False),
                    (l, True),
                    ((l + h) / 2, True),
                    (h, False),
                ]:
                    locked = [
                        quantise((c + 4 * R(i, n) ** 3) / 3, n, near) * n == i
                        for i in (m, m + 1)
                    ]
                    self.assertEqual(all(locked), result)
        for jet in self.data["jets"]:
            x, c = jet["x"], jet["c"]
            self.assertEqual(
                (x * 2, jet["multiplier"], jet["curvature"], jet["parameter"]),
                (c, 1, 4 * c, R(1, 3)),
            )

    def test_signed_thresholds_and_fold(self):
        for n in (2, 3, 7, 10, 25):
            grid = [R(i, n) for i in range(-(n // 2), n // 2 + 1)]
            for near in (0, 1):
                for i in range(-2 * n, 2 * n + 1):
                    c = R(i, 2 * n)
                    output = [quantise((c + 4 * x**3) / 3, n, near) for x in grid]
                    self.assertEqual(output, sorted(output))
                    fixed = [int(x * n) for x, y in zip(grid, output) if x == y]
                    a, z = v.locks(c, n, R(near, 2))
                    self.assertEqual(fixed, list(range(a, z + 1)))
        for n, c, floor, nearest in self.data["fold"]:
            for near, pair in enumerate((floor, nearest)):
                fixed = [
                    i
                    for i in range(-(n // 2), n // 2 + 1)
                    if quantise((c + 4 * R(i, n) ** 3) / 3, n, near) * n == i
                ]
                self.assertEqual(pair, [min(fixed), max(fixed)])
        for sign in (-1, 1):
            for j in range(-20, 21):
                t = R(j, 40)
                self.assertEqual(v.F(sign * R(1, 2) + t), sign - 6 * sign * t * t - 4 * t**3)

    def test_carries_and_horner(self):
        for b in (2, 3, 5):
            for d in (1, 2):
                for k in (1, 2, 3):
                    for rest in itertools.product(range(3), repeat=k - 1):
                        shifts = [0, *rest]
                        bound, size, g = v.carry(b, d, shifts)
                        biggest = max(
                            sum(x * b**s for x, s in zip(values, shifts))
                            for values in itertools.product(range(b**d), repeat=k)
                        )
                        self.assertEqual(biggest, bound)
                        self.assertTrue(b ** (size - 1) <= biggest < b**size)
                        self.assertEqual(size, d + max(shifts) + g)
                        self.assertGreaterEqual(g, 0)
                        if g:
                            self.assertLess(b ** (g - 1), k)
        self.assertEqual(v.carry(2, 1, [0] * 3), [3, 2, 1])
        for b in (2, 10, 60):
            self.assertEqual(v.carry(b, 3, [0, 0, 9])[2], 0)
            self.assertEqual(v.carry(b, 3, [0] * 3)[2], 2 if b == 2 else 1)
            cube = self.data["radices"][str(b)]["cube"]
            a = packed(DIGITS[:10]) if b == 60 else b**10 - 1
            self.assertEqual(cube["horner"], 4 * a**3)
            for m, d in [(cube["maximum"], cube["exact_digits"]), cube["padded"][:2]]:
                self.assertTrue(b ** (d - 1) <= m < b**d)

    def test_interpolation(self):
        for j in range(21):
            t = R(j, 20)
            line, poly, qanun = v.ordinates(R(1), R(0), R(1), t)
            self.assertEqual((line, poly, qanun), (t, t * t, 2 * t * t - t))
            weights = [
                v.ordinates(*point, t) for point in [(R(1), 0, 0), (0, R(1), 0), (0, 0, R(1))]
            ]
            self.assertEqual(
                [sum(map(abs, w)) for w in zip(*weights)],
                [1, 1 + t * (1 - t), 1 + 2 * t * (1 - t)],
            )
        for base, cases in self.data["radices"].items():
            b = int(base)
            for row in cases["tables"]:
                h = R(row["minutes"] * 11, 37800)
                limits = [h**2 / 8, h**3 * R(17, 265), h**2 / 8 + 2 * h**3 * R(17, 265)]
                for name, bound, gain in zip(
                    ("linear", "parabola", "qanun"), limits, (1, R(5, 4), R(3, 2))
                ):
                    rec = row["orders"][name]
                    self.assertEqual(rec["analytic"], bound)
                    self.assertEqual(rec["total_at_4"], bound + R(gain, 2 * b**4))
                    k = rec["k"]
                    self.assertTrue(2 * b ** (k - 1) * bound < gain <= 2 * b**k * bound)
                k = row["parabola_better_from"]
                self.assertTrue(
                    8 * b ** (k - 1) * (limits[0] - limits[1])
                    <= 1
                    < 8 * b**k * (limits[0] - limits[1])
                )

    def test_transverse(self):
        self.assertEqual(self.data["transverse"], [[0, 0], [0, 2], [R(1, 2), -R(1, 2)]])
        for i in range(1, 10):
            r = R(i, 10)
            for j in range(-40, 11):
                w = R(j, 10)
                self.assertEqual(
                    v.transverse_derivatives(r, w) == [0, 0], r == R(1, 2) and w == -2
                )
        for base, cases in self.data["radices"].items():
            n = int(base) ** 3
            for row in cases["rotations"]:
                a, s = row["cos"], row["sin"]
                self.assertEqual(a * a + s * s, 1)
                self.assertEqual(row["shared_y"], 0)
                self.assertEqual(
                    row["floor_y"], 0 if (s * n).denominator == 1 else -R(1, 2 * n)
                )
                self.assertEqual(row["separate_y"], 0)
                self.assertLessEqual(abs(row["radial"]), R(1, 2 * n))
                x, y = row["stored"]
                self.assertEqual(x * x + y * y - 1, row["norm_defect"])
        self.assertEqual(quantise(R(1, 4), 2, 1) + quantise(R(-1, 4), 2, 1), R(1, 2))


class Controls(unittest.TestCase):
    def test_boundaries(self):
        for b, d, shifts, exc in [
            (1, 1, [0], ValueError),
            (3, 0, [0], ValueError),
            (2, 1, [-1], ValueError),
            (2, 1, [1], ValueError),
            (2, 1, [], ValueError),
            (2, True, [0], TypeError),
            (2, 1, [False], TypeError),
            (2, 1, (0,), TypeError),
            (R(2), 1, [0], TypeError),
        ]:
            with self.assertRaises(exc):
                v.carry(b, d, shifts)
        with self.assertRaisesRegex(ValueError, "radix"):
            v.radix(1)
        with self.assertRaisesRegex(TypeError, "radix"):
            v.radix(R(2))
        with self.assertRaisesRegex(ValueError, "precision"):
            v.carry(3, 0, [0])
        with self.assertRaises(ValueError):
            v.width(2, 0)
        with self.assertRaises(TypeError):
            v.width(2, True)
        with self.assertRaises(ArithmeticError):
            v.agree(0, 1)
        with self.assertRaises(SystemExit):
            v.main(["--unknown"])
        self.assertEqual(v.width(2, 1), 1)
        self.assertEqual(v.carry(2, 1, [0]), [1, 1, 0])

    def test_certificate(self):
        actual = v.render()
        self.assertEqual(actual, (HERE / "certificate.json").read_bytes())
        v.verify(actual, actual)
        for wrong in [
            b"",
            actual[:-1],
            actual + b" ",
            actual.replace(b"17", b"18", 1),
            b"{}",
            b"\x00" * len(actual),
            b'{"a":1,"a":2}',
        ]:
            with self.assertRaises(ValueError):
                v.verify(actual, wrong)
        for a, b in [(actual, bytearray(actual)), (bytearray(actual), actual)]:
            with self.assertRaises(TypeError):
                v.verify(a, b)

    def test_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "cert"
            path.write_bytes(b"abc")
            self.assertEqual(v.read_certificate(path, 3), b"abc")
            for size in [2, 4]:
                with self.assertRaises(ValueError):
                    v.read_certificate(path, size)
            link = Path(tmp) / "link"
            link.symlink_to(path)
            with self.assertRaises(OSError):
                v.read_certificate(link, 3)
            fifo = Path(tmp) / "pipe"
            os.mkfifo(fifo)
            with self.assertRaisesRegex(ValueError, "regular"):
                v.read_certificate(fifo, 0)


if __name__ == "__main__":
    unittest.main()
