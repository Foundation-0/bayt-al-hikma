"""Cross-checks for rounding, geometry, interpolation and its remainder."""

from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import unittest


here = Path(__file__).resolve().parent
model = run_path(str(here / "interpolation.py"))
table = model["table"]


class InterpolationTests(unittest.TestCase):
    def test_sines_and_chords(self):
        for kind, angle, square in (
            ("sine", 30, Q(1, 4)), ("sine", 135, Q(1, 2)),
            ("chord", 60, 3600), ("chord", 120, 10800),
        ):
            lo, hi = table(kind, angle)
            self.assertTrue(0 < lo <= hi < lo + Q(1, 60**13))
            self.assertTrue(lo**2 <= square <= hi**2)

    def test_eccentric_geometry(self):
        for angle in (0, 37, 90, 143, 180):
            self.assertEqual(table("centre", angle, 0), (0, 0))
            self.assertEqual(table("mean", angle, 0), (angle, angle))
            lo, hi = table("mean", angle)
            u, v = table("longitude", angle)
            a, b = table("equant", angle)
            self.assertTrue(lo - v <= b and a <= hi - u)
            self.assertEqual((a, b), table("equant", 180 - angle))
        x = Q(1, 24)
        lo, hi = table("centre", 90)
        self.assertTrue(x - x**3/3 < lo * model["PI_LO"] / 180)
        self.assertTrue(hi * model["PI_HI"] / 180 < x - x**3/3 + x**5/5)

    def test_quadratic(self):
        nodes = [a * 60**6 for a in (3, 6, 11)]
        for t in (0, Q(3, 7), 1, Q(11, 7), 2):
            self.assertEqual(model["_quadratic"](nodes, t), 3 + 2*t + t**2)

    def test_interior_error(self):
        # Independent Lagrange weights at t=11/7 on the final stencil.
        a, b, c = 98429115, 49215032, 0
        interpolated = Q(-6*a + 33*b + 22*c, 49 * 60**6)
        lo, hi = table("centre", Q(5037, 28), Q(1, 238))
        self.assertTrue(interpolated < lo - Q(1, 60**5) or
                        interpolated > hi + Q(1, 60**5))

    def test_rejections(self):
        for args in (("sine", -1), ("sine", 181), ("centre", 3, Q(1, 2)),
                     ("unknown", 20), ("sine", True)):
            with self.assertRaises(ValueError):
                table(*args)
        with self.assertRaises(ValueError):
            model["_node"]((Q(0), Q(1, 60**6)))
        with self.assertRaises(ValueError):
            model["_quadratic"]([1, 2, 3], Q(201, 100))


if __name__ == "__main__":
    unittest.main()
