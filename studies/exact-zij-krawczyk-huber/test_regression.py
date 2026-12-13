"""Finite-sample controls independent of the generated tables."""
from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import regression as reg


class FitTests(unittest.TestCase):
    def test_affine(self):
        line = [7 + i for i in reg.X]
        for a, b in reg.fits(line):
            self.assertEqual((a, b), (7, 1))
        with self.assertRaisesRegex(ValueError, "fit range"):
            reg.fits([3001] + line[1:])

    def test_vertical_replacement(self):
        # Moving the ten high-leverage responses farther out leaves the
        # unique weighted fit unchanged once their scores are saturated.
        for z in (2400, 3000):
            y = [7 + i if i < 30 else z for i in reg.X]
            self.assertEqual(reg.huber(y, reg.WEIGHTS, (7, 1)),
                             (Q(198465, 39929), Q(47227, 39929)))
            with self.assertRaisesRegex(ValueError, "uniqueness"):
                reg.huber(y, [1] * reg.N, (7, 1))
        self.assertEqual(reg.breakdown()["clean_pairs_10_to_12"], [435, 406, 378])

    def test_swaps(self):
        for a, b in ((10, 50), (20, 40), (3, 8)):
            for x, y in ((a, b), (b, a)):
                self.assertEqual(reg.swap(60 * 10 + x), 60 * 10 + y)
                self.assertEqual(reg.swap(60 * x + 1), 60 * y + 1)
        self.assertIsNone(reg.swap(0))

    def test_assignment(self):
        self.assertEqual(reg.assignment(reg.words(4), 4), 0x1440080)
        # 2^64 mod 40 = 16. Skip 15, then reject the repeated label 16.
        self.assertEqual(reg.assignment(iter([15, 16, 56, 59]), 2), (1 << 16) + (1 << 19))

    def test_calibration(self):
        self.assertEqual(reg.holm([2, 0, 10000, 0]), [6, 4, 10001, 4])
        self.assertEqual(reg.tail(4, 2, 2), Q(1, 130))
        self.assertEqual(reg.tail(4, 4, 4), Q(1, 91390))
        self.assertEqual(reg.tail(10, 40, 10), 1)
        self.assertEqual(reg.tail(10, 0, 0), 1)


if __name__ == "__main__":
    unittest.main()
