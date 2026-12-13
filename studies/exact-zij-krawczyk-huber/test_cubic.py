"""Small exact controls, including two cases where a sign change is insufficient."""

from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import unittest


cubic = run_path(str(Path(__file__).with_name("cubic.py")))


class CubicTests(unittest.TestCase):
    def test_sturm_distinguishes_three_roots(self):
        # (1-7x)(2-7x)(4-7x) has opposite signs at 0 and 1.
        p = [8, -98, 343, -343]
        chain = cubic["sturm"](p)
        variations = cubic["variations"]
        self.assertEqual(variations(chain, Q(0)) - variations(chain, Q(1)), 3)
        with self.assertRaisesRegex(ValueError, "Sturm root count"):
            cubic["isolate"](p, Q(1), 3)
        with self.assertRaisesRegex(ValueError, "repeated root"):
            cubic["sturm"]([1, -2, 1])

    def test_krawczyk_needs_strict_inclusion(self):
        p = [-1, 0, 4]
        with self.assertRaisesRegex(ValueError, "strict inclusion"):
            cubic["krawczyk"](p, Q(0), Q(1))
        a, b, slope = cubic["krawczyk"](p, Q(3, 8), Q(5, 8))
        self.assertEqual((a, b, slope), (Q(15, 32), Q(17, 32), Q(1, 4)))

    def test_truncation_and_units(self):
        certificate = cubic["certify"]()
        self.assertEqual(certificate["unit_nearest"], "0;01,02,49,43,11,14,44,16,26,18")
        self.assertEqual(certificate["radius60_nearest"], "1;02,49,43,11,14,44,16,26,18,29")
        self.assertEqual(certificate["iteration"]["L"], "49/40000")
        with self.assertRaisesRegex(ValueError, "invariant interval"):
            cubic["iteration"]((Q(1, 20), Q(1, 16)), cubic["sin1_interval"]())

    def test_binary_ties(self):
        nearest = cubic["binary64"]
        self.assertEqual(nearest(1 + Q(1, 2**53)), 1)
        self.assertEqual(nearest(1 + Q(3, 2**53)), 1 + Q(1, 2**51))
        with self.assertRaisesRegex(ValueError, "normal range"):
            nearest(Q(1, 2**1023))


if __name__ == "__main__":
    unittest.main()
