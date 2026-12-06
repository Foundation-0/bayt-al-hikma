"""Independent checks for the rational witnesses and their failure modes."""

import importlib.util
import io
import json
from pathlib import Path
import sys
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as F


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("verify_alkashi_cert", HERE / "verify_alkashi_cert.py")
cert = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = cert
SPEC.loader.exec_module(cert)


class AlKashiWitnessTests(unittest.TestCase):
    def test_planted_faults_pass_domain_and_fail_by_name(self):
        seen = set()
        for name, sample in cert.faults(cert.BASE):
            with self.subTest(name=name):
                cert.domain(sample)
                with self.assertRaises(cert.CertError) as caught:
                    cert.verify(sample)
                self.assertEqual(caught.exception.code, name)
                seen.add(name)
        self.assertEqual(len(seen), len(cert.faults(cert.BASE)))
        self.assertTrue(len(seen) >= 6)

    def test_conjugation_requires_the_scaled_sine(self):
        y = F(1, 57)
        s = F(52335956243, 10**12)
        expected = 60 * (4*y**3 + s) / 3
        self.assertEqual(cert.step(60*y, 54000*s, 2700), expected)
        self.assertEqual(expected - cert.step(60*y, 900*s, 2700), F(59, 3)*s)

    def test_four_unrounded_steps_are_trapped(self):
        sl, sh = cert.radical_bounds(cert.BASE)
        l, h = F(0), F(1, 50)
        for row in cert.BASE.rows:
            l, h = (4*l**3 + sl) / 3, (4*h**3 + sh) / 3
            self.assertTrue(F(row[0], cert.S) <= l <= h <= F(row[1], cert.S))

    def test_prefix_by_long_division_at_both_endpoints(self):
        w = cert.BASE
        for y in cert.bracket(w, *cert.radical_bounds(w)):
            v = 60*y
            digits = []
            for _ in w.prefix:
                whole = v.numerator // v.denominator
                digits.append(whole)
                v = 60*(v - whole)
            self.assertEqual(digits, [1, 2, 49, 43, 11, 14])

    def test_six_step_precision_is_absolute(self):
        e = F(cert.verify(cert.BASE)["base60_six_step_error_bound"])
        self.assertEqual(e, F(6, 5*625**6))
        self.assertTrue(e*60**9 < 1 < e*60**10)
        self.assertTrue(e*10**16 < 1 < e*10**17)

    def test_nonuniform_defects_match_expanded_sum(self):
        result = cert.cascade(cert.BASE)
        expected = sum((cert.R**j / g for j, g in enumerate(reversed(cert.GRIDS))), F(0))
        self.assertEqual(F(result["weighted_defects_bound"]), expected)
        self.assertEqual(F(result["final_error"]), F(1, 30000000000000))

    def test_cli_canonical_json(self):
        output = io.StringIO()
        with redirect_stdout(output):
            self.assertEqual(cert.main(["--check"]), 0)
        text = output.getvalue()
        parsed = json.loads(text)
        self.assertEqual(text, json.dumps(parsed, sort_keys=True, separators=(",", ":")) + "\n")
        self.assertEqual(parsed["rejected_controls"], sorted(k for k, _ in cert.faults(cert.BASE)))


if __name__ == "__main__":
    unittest.main(testRunner=unittest.TextTestRunner(stream=sys.stdout))
