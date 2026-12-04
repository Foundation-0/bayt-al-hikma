#!/usr/bin/env python3
"""
Assertion-free R5 test suite for studies/kashi-polygon-acceleration/.

Known answers, a cross-check against the repository's own polygon certifier in
veins-and-branches/ (no shared code), a second route through the leading terms
of the sine series, must-fail controls, and certificate tamper refusals.

Prints nothing and exits 0 when every test passes.
"""
from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import copy
from fractions import Fraction
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import kashi_acceleration_oracle as oracle  # noqa: E402
import verify_kashi_acceleration as cli  # noqa: E402

_REPO = _HERE.parent.parent
_VEINS_DIR = _REPO / "veins-and-branches"
_CERT = _HERE / "kashi_acceleration_certificate.json"
_STUDY_FILES = ("kashi_acceleration_oracle.py", "verify_kashi_acceleration.py", "test_kashi_acceleration_r5.py")

# Sixteen-digit bounds on pi, typed here and used only by the second route.
PI_LO = Fraction(3141592653589793, 10 ** 15)
PI_HI = Fraction(3141592653589794, 10 ** 15)


def _load_veins():
    path = _VEINS_DIR / "bayt_al_hikma_veins_certifier.py"
    spec = importlib.util.spec_from_file_location("veins_certifier_for_cross_check", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def _rehash(cert: dict) -> dict:
    out = copy.deepcopy(cert)
    psha = oracle.sha256_canonical(out["payload"])
    out["payload_sha256"] = psha
    out["certificate_sha256"] = oracle.sha256_canonical({
        "schema_version": out["schema_version"],
        "study_id": out["study_id"],
        "payload_sha256": psha,
    })
    return out


def _q(value: int) -> Fraction:
    return Fraction(value, oracle.SCALE)


def _run_cli(args: list[str]) -> tuple[int, str, str]:
    out_buf, err_buf = io.StringIO(), io.StringIO()
    with redirect_stdout(out_buf), redirect_stderr(err_buf):
        rc = cli.main(args)
    return rc, out_buf.getvalue(), err_buf.getvalue()


class _Patched:
    """Temporarily replace attributes of the oracle module."""

    def __init__(self, **changes) -> None:
        self.changes = changes
        self.saved: dict = {}

    def __enter__(self) -> "_Patched":
        for name, value in self.changes.items():
            self.saved[name] = getattr(oracle, name)
            setattr(oracle, name, value)
        return self

    def __exit__(self, *exc) -> None:
        for name, value in self.saved.items():
            setattr(oracle, name, value)


class KnownAnswers(unittest.TestCase):
    def test_interval_primitives(self) -> None:
        s = oracle.SCALE
        two = oracle.iv_const(2)
        root = oracle.iv_sqrt(two)
        self.assertTrue(root.lo * root.lo <= 2 * s * s < root.hi * root.hi)
        self.assertEqual(root.hi - root.lo, 1)
        four = oracle.iv_sqrt(oracle.iv_const(4))
        self.assertEqual((four.lo, four.hi), (2 * s, 2 * s))
        zero = oracle.iv_sqrt(oracle.Interval(0, 0))
        self.assertEqual((zero.lo, zero.hi), (0, 0))
        self.assertTrue(oracle.interval_contains(oracle.Interval(1, 3), Fraction(2, s)))
        self.assertTrue(oracle.interval_contains(oracle.Interval(1, 3), Fraction(3, s)))
        self.assertFalse(oracle.interval_contains(oracle.Interval(1, 3), Fraction(7, 2 * s)))
        self.assertFalse(oracle.interval_contains(oracle.Interval(1, 3), Fraction(1, 2 * s)))
        third = oracle.iv_div(oracle.iv_const(1), oracle.iv_const(3))
        self.assertTrue(3 * third.lo <= s <= 3 * third.hi and third.hi - third.lo == 1)
        neg = oracle.iv_div(oracle.iv_const(1), oracle.iv_const(-3))
        self.assertTrue(-3 * neg.hi <= s <= -3 * neg.lo and neg.hi - neg.lo == 1)
        prod = oracle.iv_mul(oracle.Interval(-2 * s, 3 * s), oracle.Interval(-5 * s, 7 * s))
        self.assertEqual((prod.lo, prod.hi), (-15 * s, 21 * s))
        diff = oracle.Interval(1, 2) - oracle.Interval(5, 9)
        self.assertEqual((diff.lo, diff.hi), (-8, -3))
        over = oracle.iv_over_int(oracle.Interval(-7, 7), 3)
        self.assertEqual((over.lo, over.hi), (-3, 3))
        q = oracle.iv_from_fraction(Fraction(1, 7))
        self.assertTrue(_q(q.lo) <= Fraction(1, 7) <= _q(q.hi) and q.hi - q.lo == 1)

    def test_digits_and_sexagesimal(self) -> None:
        s = oracle.SCALE
        self.assertEqual(oracle.base_digits(s // 8, 60, 3), [0, 7, 30, 0])
        self.assertEqual(oracle.base_digits(3 * s + s // 4, 10, 3), [3, 2, 5, 0])
        self.assertEqual(oracle.sexagesimal_to_fraction((1, 0, 59)), Fraction(3659, 3600))
        stated = oracle.sexagesimal_to_fraction(oracle.KASHI_1424_TWOPI_SEXAGESIMAL)
        horner = 0
        for digit in (6, 16, 59, 28, 1, 34, 51, 46, 14, 50):
            horner = horner * 60 + digit
        self.assertEqual(stated, Fraction(horner, 60 ** 9))
        self.assertEqual(oracle.places_agreeing(
            oracle.iv_from_fraction(Fraction(31416, 10000)), oracle.iv_from_fraction(Fraction(314159, 100000)), 10, 12), 3)

    def test_two_pi_reference(self) -> None:
        two_pi = oracle.two_pi_interval()
        self.assertEqual(oracle.decimal_text(two_pi, 40), "6.2831853071795864769252867665590057683943")
        self.assertTrue(2 * PI_LO < _q(two_pi.lo) and _q(two_pi.hi) < 2 * PI_HI)
        lo, hi = oracle.atan_inverse_bracket(5, 4)
        self.assertEqual(lo, Fraction(1, 5) - Fraction(1, 375) + Fraction(1, 15625) - Fraction(1, 546875))
        self.assertEqual(hi - lo, Fraction(1, 9 * 5 ** 9))

    def test_first_polygons(self) -> None:
        polys = oracle.polygon_perimeters(2)
        self.assertEqual([p["sides"] for p in polys], [6, 12, 24])
        s = oracle.SCALE
        hexagon = polys[0]
        self.assertEqual((hexagon["inscribed"].lo, hexagon["inscribed"].hi), (6 * s, 6 * s))
        # circumscribed hexagon: 4 * sqrt(3), so its square is 48
        self.assertTrue(_q(hexagon["circumscribed"].lo) ** 2 <= 48 <= _q(hexagon["circumscribed"].hi) ** 2)
        # inscribed 12-gon: side^2 = 2 - sqrt(3), so (2 - side^2)^2 = 3
        side_lo = _q(polys[1]["inscribed"].lo) / 12
        side_hi = _q(polys[1]["inscribed"].hi) / 12
        self.assertTrue((2 - side_hi ** 2) ** 2 <= 3 <= (2 - side_lo ** 2) ** 2)
        # circumscribed 12-gon: 24 * tan(15 deg) = 24 * (2 - sqrt(3))
        t_lo = _q(polys[1]["circumscribed"].lo) / 24
        t_hi = _q(polys[1]["circumscribed"].hi) / 24
        self.assertTrue((2 - t_hi) ** 2 <= 3 <= (2 - t_lo) ** 2)

    def test_rules_on_exact_fractions(self) -> None:
        self.assertEqual(oracle.seki_rule_q(Fraction(1), Fraction(3, 2), Fraction(7, 4)), Fraction(2))
        self.assertEqual(oracle.liu_hui_rule_q(Fraction(3, 2), Fraction(27, 16)), Fraction(7, 4))
        counts = oracle.check_limit_identities()
        self.assertEqual(counts["seki_rule_returns_the_limit_on_geometric_error_cases"], 20)
        self.assertEqual(counts["one_third_rule_returns_the_limit_cases_all_with_ratio_one_quarter"], 4)
        self.assertEqual(counts["one_third_rule_misses_the_limit_cases_all_with_other_ratios"], 16)
        counts = oracle.check_rule_coincidence()
        self.assertEqual(counts["rules_coincide_cases_all_with_ratio_one_quarter"], 9)
        self.assertEqual(counts["rules_differ_cases_all_with_other_ratios"], 36)
        self.assertEqual(counts["interval_forms_checked_against_exact_forms_cases"], 45)
        # the interval forms on exactly representable data: 1, 3/2, 7/4 has limit 2
        a, b, c = (oracle.iv_from_fraction(x) for x in (Fraction(1), Fraction(3, 2), Fraction(7, 4)))
        seki = oracle.seki_rule(a, b, c)
        liu = oracle.liu_hui_rule(b, c)
        two = 2 * oracle.SCALE
        self.assertTrue(seki.lo <= two <= seki.hi and seki.width() <= 4)
        self.assertTrue(liu.lo <= 11 * oracle.SCALE // 6 <= liu.hi and liu.width() <= 2)

    def test_error_records_and_comparisons(self) -> None:
        s = oracle.SCALE
        zero = oracle.Interval(0, 0)
        rec = oracle.error_record(oracle.Interval(s // 100, s // 100), zero)
        self.assertEqual(rec, {"value_lies": "above", "less_than_10_to_minus": 1, "greater_than_10_to_minus": 2,
                               "leading_digits_truncated": "1.00e-2"})
        rec = oracle.error_record(oracle.Interval(-(999 * s // 100000), -(999 * s // 100000)), zero)
        self.assertEqual(rec, {"value_lies": "below", "less_than_10_to_minus": 2, "greater_than_10_to_minus": 3,
                               "leading_digits_truncated": "9.99e-3"})
        self.assertEqual(oracle.distance_bounds(oracle.Interval(1, 2), oracle.Interval(5, 9)), (3, 8, "below"))
        self.assertEqual(oracle.distance_bounds(oracle.Interval(10, 12), oracle.Interval(5, 9)), (1, 7, "above"))
        self.assertTrue(oracle.certified_smaller(1, 2, 3, 4))
        self.assertFalse(oracle.certified_smaller(5, 6, 3, 4))
        self.assertEqual(oracle.first_true([False, False, True, True]), 2)
        self.assertEqual(oracle.first_true([True]), 0)
        self.assertEqual(oracle.require_exact_str("ab", "x"), "ab")
        self.assertEqual(oracle.require_hex64("0" * 63 + "f", "x"), "0" * 63 + "f")


class RepositorySequence(unittest.TestCase):
    """The polygons used here are the ones veins-and-branches certifies, checked with no shared code."""

    def test_against_the_veins_certifier(self) -> None:
        veins = _load_veins()
        polys = oracle.polygon_perimeters(oracle.KASHI_DOUBLINGS)
        slack = Fraction(1, 10 ** 18)
        for k in range(1, oracle.KASHI_DOUBLINGS + 1):
            ref = veins.archimedean_polygon_pi_bracket(k, 35)
            self.assertEqual(ref["sides"], polys[k]["sides"])
            ins_lo, ins_hi = _q(polys[k]["inscribed"].lo), _q(polys[k]["inscribed"].hi)
            circ_lo, circ_hi = _q(polys[k]["circumscribed"].lo), _q(polys[k]["circumscribed"].hi)
            # its lower end is a floor of the inscribed perimeter, its upper end a ceiling of the circumscribed one
            self.assertTrue(ref["twopi_lo"] <= ins_hi and ins_lo - ref["twopi_lo"] < slack)
            self.assertTrue(circ_lo <= ref["twopi_hi"] and ref["twopi_hi"] - circ_hi < slack)
        # the slack is far smaller than the step between the last two polygons
        last_step = _q(polys[27]["inscribed"].lo) - _q(polys[26]["inscribed"].hi)
        self.assertTrue(last_step > 40 * slack)

    def test_against_the_veins_certificate(self) -> None:
        raw = (_VEINS_DIR / "bayt_al_hikma_veins_certificate.json").read_bytes()
        committed = json.loads(raw.decode("utf-8"))["pillar3_kashi_banach_and_pi"]["kashi_3_times_2_28_gon_pi"]
        payload = oracle.build_payload()["kashi_polygon"]
        self.assertEqual(committed["polygon_sides"], payload["sides"])
        self.assertEqual(committed["kashi_1424_twopi_sexagesimal"], payload["stated_1424_two_pi_sexagesimal"])
        self.assertEqual(committed["twopi_lo_sexagesimal_floor"], payload["inscribed_perimeter_sexagesimal_10_truncated"])
        ceil_digits = list(payload["circumscribed_perimeter_sexagesimal_10_truncated"])
        ceil_digits[-1] += 1
        self.assertEqual(committed["twopi_hi_sexagesimal_ceil"], ceil_digits)
        self.assertTrue(committed["kashi_1424_value_strictly_inside_3x2_28_bracket"])
        self.assertTrue(payload["stated_value_strictly_inside_the_polygon_bracket"])
        self.assertEqual(payload["bracket_width"], "4.78e-17")
        self.assertEqual(committed["twopi_exact_width_e17_ceil"], "4.832703")


class SecondRoute(unittest.TestCase):
    """Leading terms of 2 n sin(pi/n) = 2 pi - pi^3/(3 n^2) + pi^5/(60 n^4) - ..., derived by hand."""

    def _within_one_part_in_a_thousand(self, lower: int, upper: int, pred_lo: Fraction, pred_hi: Fraction) -> None:
        self.assertTrue(pred_lo * Fraction(999, 1000) < _q(lower))
        self.assertTrue(_q(upper) < pred_hi * Fraction(1001, 1000))

    def test_leading_terms(self) -> None:
        two_pi = oracle.two_pi_interval()
        polys = oracle.polygon_perimeters(27)
        ins = [p["inscribed"] for p in polys]
        n_a, n_b, n_c = polys[25]["sides"], polys[26]["sides"], polys[27]["sides"]
        self.assertEqual((n_a, n_b, n_c), (201326592, 402653184, 805306368))

        lower, upper, side = oracle.distance_bounds(ins[27], two_pi)
        self.assertEqual(side, "below")
        self._within_one_part_in_a_thousand(lower, upper, PI_LO ** 3 / (3 * n_c ** 2), PI_HI ** 3 / (3 * n_c ** 2))

        lower, upper, side = oracle.distance_bounds(oracle.liu_hui_rule(ins[26], ins[27]), two_pi)
        self.assertEqual(side, "below")
        self._within_one_part_in_a_thousand(lower, upper, PI_LO ** 5 / (240 * n_b ** 4), PI_HI ** 5 / (240 * n_b ** 4))

        lower, upper, side = oracle.distance_bounds(oracle.seki_rule(ins[25], ins[26], ins[27]), two_pi)
        self.assertEqual(side, "above")
        self._within_one_part_in_a_thousand(lower, upper, PI_LO ** 5 / (960 * n_a ** 4), PI_HI ** 5 / (960 * n_a ** 4))

    def test_headline_numbers(self) -> None:
        payload = oracle.build_payload()
        raw = payload["kashi_polygon"]
        seki = payload["seki_rule_on_the_last_three_polygons"]
        liu = payload["liu_hui_rule_on_the_last_two_polygons"]
        self.assertEqual(raw["inscribed_perimeter_error_against_two_pi"]["leading_digits_truncated"], "1.59e-17")
        self.assertEqual(raw["inscribed_half_perimeter_error_against_pi"]["greater_than_10_to_minus"], 18)
        self.assertEqual(seki["on_inscribed_perimeters_error_against_two_pi"]["leading_digits_truncated"], "1.94e-34")
        self.assertEqual(seki["on_inscribed_perimeters_halved_error_against_pi"]["less_than_10_to_minus"], 34)
        self.assertEqual(seki["on_inscribed_perimeters_halved_error_against_pi"]["greater_than_10_to_minus"], 35)
        self.assertEqual(liu["on_inscribed_perimeters_error_against_two_pi"]["leading_digits_truncated"], "4.85e-35")
        self.assertEqual((raw["inscribed_decimal_places_agreeing_with_two_pi"],
                          seki["on_inscribed_decimal_places_agreeing_with_two_pi"],
                          liu["on_inscribed_decimal_places_agreeing_with_two_pi"]), (16, 33, 34))
        self.assertEqual((raw["inscribed_sexagesimal_places_agreeing_with_two_pi"],
                          seki["on_inscribed_sexagesimal_places_agreeing_with_two_pi"],
                          liu["on_inscribed_sexagesimal_places_agreeing_with_two_pi"]), (9, 18, 19))
        fewest = payload["fewest_doublings_to_beat_the_last_polygon_alone"]
        self.assertEqual((fewest["seki_rule_doublings"], fewest["liu_hui_rule_doublings"]), (13, 13))
        self.assertEqual(fewest["seki_rule_polygons_used_sides"], [12288, 24576, 49152])
        self.assertEqual(len(fewest["table"]), 26)
        self.assertEqual([row["seki_rule_beats_the_805306368_gon"] for row in fewest["table"]], [False] * 11 + [True] * 15)
        sens = payload["input_sensitivity"]
        self.assertEqual(sens["seki_rule_output_uncertainty_at_most_this_many_times_the_input"], 7)
        self.assertEqual(sens["liu_hui_rule_output_uncertainty_at_most_this_many_times_the_input"], 2)


class MustFail(unittest.TestCase):
    def _raises(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(oracle.KashiAccelerationError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_guards(self) -> None:
        self._raises("INTERVAL_ORDER", oracle.Interval, 2, 1)
        self._raises("INTERVAL_NOT_INT", oracle.Interval, True, 2)
        self._raises("INTERVAL_DIVISOR_HAS_ZERO", oracle.iv_div, oracle.iv_const(1), oracle.Interval(-1, 1))
        self._raises("INTERVAL_DIVISOR_HAS_ZERO", oracle.iv_div, oracle.iv_const(1), oracle.Interval(0, 5))
        self._raises("INTERVAL_SQRT_NEGATIVE", oracle.iv_sqrt, oracle.Interval(-1, 4))
        self._raises("INT_OUT_OF_RANGE", oracle.iv_over_int, oracle.iv_const(1), 0)
        self._raises("INT_OUT_OF_RANGE", oracle.iv_times_int, oracle.iv_const(1), 0)
        self._raises("SEKI_RULE_DEGENERATE", oracle.seki_rule_q, Fraction(1), Fraction(2), Fraction(3))
        self._raises("ATAN_ODD_TERMS", oracle.atan_inverse_bracket, 5, 3)
        self._raises("DIGITS_NEGATIVE", oracle.base_digits, -1, 10, 3)
        self._raises("INT_OUT_OF_RANGE", oracle.sexagesimal_to_fraction, (6, 60))
        self._raises("INT_OUT_OF_RANGE", oracle.polygon_perimeters, -1)
        self._raises("INVALID_INT", oracle.polygon_perimeters, True)
        overlap = oracle.Interval(5, 9)
        self._raises("INTERVALS_NOT_SEPARATED", oracle.distance_bounds, overlap, oracle.Interval(9, 12))
        wide = oracle.Interval(0, oracle.SCALE)
        self._raises("DIGITS_NOT_PINNED", oracle.pinned_digits, wide, 10, 3)
        same = oracle.iv_from_fraction(Fraction(1, 3))
        self._raises("AGREEMENT_NOT_BOUNDED", oracle.places_agreeing, same, same, 10, 5)
        self._raises("INTERVALS_NOT_SEPARATED", oracle.distance_bounds, oracle.Interval(9, 12), overlap)
        half, three_halves = oracle.iv_from_fraction(Fraction(1, 2)), oracle.iv_from_fraction(Fraction(3, 2))
        self._raises("WHOLE_PARTS_DIFFER", oracle.places_agreeing, half, three_halves, 10, 3)
        self._raises("SEXAGESIMAL_TOO_SHORT", oracle.sexagesimal_to_fraction, (6,))
        self._raises("INVALID_FRACTION", oracle.iv_from_fraction, 1)
        self._raises("INVALID_STR", oracle.require_exact_str, 5, "x")
        self._raises("EMPTY_STR", oracle.require_exact_str, "", "x")
        self._raises("INVALID_HEX64", oracle.require_hex64, "g" * 64, "x")
        self._raises("INVALID_HEX64", oracle.require_hex64, "0" * 65, "x")
        self._raises("COMPARISON_UNDECIDED", oracle.certified_smaller, 1, 3, 3, 4)
        self._raises("COMPARISON_UNDECIDED", oracle.certified_smaller, 4, 6, 3, 4)
        self._raises("FIRST_WIN_MISSING", oracle.first_true, [False, False])
        self._raises("NOT_MONOTONE", oracle.first_true, [False, True, False])
        s = oracle.SCALE
        zero = oracle.Interval(0, 0)
        self._raises("ERROR_STRADDLES_POWER_OF_TEN", oracle.error_record, oracle.Interval(s // 10 - 1, s // 10 + 1), zero)
        self._raises("ERROR_DIGITS_AMBIGUOUS", oracle.error_record, oracle.Interval(s // 50, 3 * s // 100), zero)

    def test_json_tree_limits(self) -> None:
        def nest(depth: int) -> list:
            node: list = []
            for _ in range(depth):
                node = [node]
            return node

        oracle.validate_strict_json_tree(nest(oracle.MAX_JSON_DEPTH))
        self._raises("JSON_DEPTH_EXCEEDED", oracle.validate_strict_json_tree, nest(oracle.MAX_JSON_DEPTH + 1))
        self._raises("INVALID_JSON_KEY", oracle.validate_strict_json_tree, {1: 2})
        oracle.validate_strict_json_tree({"n": 10 ** (oracle.MAX_JSON_INT_DIGITS - 1)})
        self._raises("INT_TOO_LARGE", oracle.validate_strict_json_tree, {"n": 10 ** oracle.MAX_JSON_INT_DIGITS})
        self._raises("FORBIDDEN_JSON_TYPE", oracle.validate_strict_json_tree, {"n": (1, 2)})

    def test_wrong_rules_miss(self) -> None:
        two_pi = oracle.two_pi_interval()
        polys = oracle.polygon_perimeters(27)
        a, b, c = (polys[k]["inscribed"] for k in (25, 26, 27))
        bound_good = Fraction(1, 10 ** 33)
        _, upper, _ = oracle.distance_bounds(oracle.seki_rule(a, b, c), two_pi)
        self.assertTrue(_q(upper) < bound_good)
        d1, d2 = b - a, c - b
        wrong_sign = b + oracle.iv_div(oracle.iv_mul(d1, d2), d1 + d2)
        lower, _, _ = oracle.distance_bounds(wrong_sign, two_pi)
        self.assertTrue(_q(lower) > Fraction(1, 10 ** 17))
        one_half = c + oracle.iv_over_int(c - b, 2)
        lower, _, side = oracle.distance_bounds(one_half, two_pi)
        self.assertTrue(side == "above" and _q(lower) > Fraction(1, 10 ** 18))
        # the rule on three polygons that are not consecutive
        lower, _, _ = oracle.distance_bounds(oracle.seki_rule(polys[24]["inscribed"], b, c), two_pi)
        self.assertTrue(_q(lower) > Fraction(1, 10 ** 18))

    def test_a_perturbed_perimeter_is_noticed(self) -> None:
        two_pi = oracle.two_pi_interval()
        polys = oracle.polygon_perimeters(27)
        a, b, c = (polys[k]["inscribed"] for k in (25, 26, 27))
        nudge = oracle.SCALE // 10 ** 30
        moved = oracle.Interval(c.lo + nudge, c.hi + nudge)
        lower, _, _ = oracle.distance_bounds(oracle.seki_rule(a, b, moved), two_pi)
        self.assertTrue(_q(lower) > Fraction(1, 10 ** 30))
        lower, _, _ = oracle.distance_bounds(oracle.liu_hui_rule(b, moved), two_pi)
        self.assertTrue(_q(lower) > Fraction(1, 10 ** 30))

    def test_changed_constants_fail_closed(self) -> None:
        with _Patched(KASHI_1424_TWOPI_SEXAGESIMAL=(6, 16, 59, 28, 1, 34, 51, 46, 14, 51)):
            self._raises("STATED_VALUE_NOT_ROUNDED", oracle.build_payload)
        with _Patched(KASHI_1424_TWOPI_SEXAGESIMAL=(6, 16, 59, 28, 1, 34, 51, 46, 14, 49)):
            self._raises("STATED_VALUE_NOT_ROUNDED", oracle.build_payload)
        with _Patched(KASHI_DOUBLINGS=26):
            self._raises("KASHI_SIDES", oracle.build_payload)
        with _Patched(KASHI_SIDES=805306367):
            self._raises("KASHI_SIDES", oracle.build_payload)
        with _Patched(PREC_DIGITS=40, SCALE=10 ** 40):
            with self.assertRaises(oracle.KashiAccelerationError):
                oracle.build_payload()
        with _Patched(liu_hui_rule_q=lambda b, c: c + (c - b) / 2):
            self._raises("ONE_THIRD_RULE_RATIO", oracle.check_limit_identities)
            self._raises("RULES_COINCIDE_RATIO", oracle.check_rule_coincidence)
        with _Patched(seki_rule_q=lambda a, b, c: b + (b - a) * (c - b) / ((b - a) + (c - b))):
            self._raises("SEKI_NOT_EXACT_ON_GEOMETRIC", oracle.check_limit_identities)
        with _Patched(seki_rule=lambda a, b, c: b + oracle.iv_div(oracle.iv_mul(b - a, c - b), (b - a) + (c - b))):
            self._raises("INTERVAL_SEKI_RULE_DISAGREES", oracle.check_rule_coincidence)
        with _Patched(liu_hui_rule=lambda b, c: c + oracle.iv_over_int(c - b, 2)):
            self._raises("INTERVAL_LIU_HUI_RULE_DISAGREES", oracle.check_rule_coincidence)
        with _Patched(IDENTITY_RATIOS=(Fraction(1, 3),)):
            counts = oracle.check_limit_identities()
            self.assertEqual(counts["one_third_rule_returns_the_limit_cases_all_with_ratio_one_quarter"], 0)
        # a stated value within half a unit of the ninth place but below the inscribed polygon
        with _Patched(KASHI_1424_TWOPI_SEXAGESIMAL=(6, 16, 59, 28, 1, 34, 51, 46, 14, 49, 30)):
            self._raises("STATED_VALUE_OUTSIDE_BRACKET", oracle.build_payload)
        with _Patched(PREC_DIGITS=100, SCALE=10 ** 100):
            self._raises("TWO_PI_BRACKET_TOO_WIDE", oracle.two_pi_interval)
        with _Patched(PREC_DIGITS=4, SCALE=10 ** 4):
            self._raises("POLYGON_SIDE_NOT_POSITIVE", oracle.polygon_perimeters, 12)

    def test_a_corrupted_polygon_sequence_is_refused(self) -> None:
        genuine = oracle.polygon_perimeters
        two_pi = oracle.two_pi_interval()

        def corrupted(change):
            def fake(doublings: int) -> list:
                polys = [dict(p) for p in genuine(doublings)]
                return change(polys)
            return fake

        def drop_last(polys: list) -> list:
            return polys[:-1]

        def wrong_sides(polys: list) -> list:
            polys[5]["sides"] += 1
            return polys

        def inscribed_touching(polys: list) -> list:
            polys[5]["inscribed"] = oracle.Interval(polys[4]["inscribed"].hi, polys[5]["inscribed"].hi)
            return polys

        def circumscribed_touching(polys: list) -> list:
            polys[5]["circumscribed"] = oracle.Interval(polys[5]["circumscribed"].lo, polys[4]["circumscribed"].lo)
            return polys

        def circumscribed_below_two_pi(polys: list) -> list:
            polys[27]["circumscribed"] = oracle.Interval(two_pi.lo - 2, two_pi.lo - 1)
            return polys

        def inscribed_above_two_pi(polys: list) -> list:
            polys[27]["inscribed"] = oracle.Interval(two_pi.hi + 1, two_pi.hi + 2)
            return polys

        for change, code in (
            (drop_last, "POLYGON_COUNT"),
            (wrong_sides, "POLYGON_SIDES"),
            (inscribed_touching, "INSCRIBED_NOT_INCREASING"),
            (circumscribed_touching, "CIRCUMSCRIBED_NOT_DECREASING"),
            (circumscribed_below_two_pi, "ARCHIMEDES_BRACKET"),
            (inscribed_above_two_pi, "ARCHIMEDES_BRACKET"),
        ):
            with _Patched(polygon_perimeters=corrupted(change)):
                self._raises(code, oracle.build_payload)


class CertificateAndCli(unittest.TestCase):
    def _refused(self, raw: bytes, code: str) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "cert.json"
            path.write_bytes(raw)
            rc, out, err = _run_cli(["--check", str(path)])
        self.assertEqual(rc, 1)
        self.assertEqual(out, "")
        self.assertEqual(json.loads(err)["error_code"], code)

    def test_committed_certificate_is_reproduced(self) -> None:
        raw = _CERT.read_bytes()
        cert = oracle.build_certificate()
        self.assertEqual(raw, oracle.canonical_json_bytes(cert) + b"\n")
        self.assertEqual(cert["payload"]["novelty_classification"], "N0_prior_art")
        rc, out, err = _run_cli(["--check", str(_CERT)])
        self.assertEqual((rc, err), (0, ""))
        summary = json.loads(out)
        self.assertTrue(summary["valid"] and summary["full_replay"])
        self.assertEqual(summary["file_sha256"], hashlib.sha256(raw).hexdigest())
        rc, out, err = _run_cli([])
        self.assertEqual((rc, err), (0, ""))
        rc, out, err = _run_cli(["--check", str(_CERT), "--no-replay"])
        self.assertEqual(rc, 0)
        self.assertFalse(json.loads(out)["full_replay"])

    def test_three_interpreter_modes_agree(self) -> None:
        env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, str(_HERE / "verify_kashi_acceleration.py"), "--standalone"],
                capture_output=True, env=env, check=False, timeout=120,
            )
            self.assertEqual((proc.returncode, proc.stderr), (0, b""))
            outputs.append(proc.stdout)
        self.assertEqual(len(set(outputs)), 1)
        self.assertEqual(outputs[0], _CERT.read_bytes())

    def test_write_round_trip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "out.json"
            rc, out, err = _run_cli(["--write", str(path)])
            self.assertEqual((rc, err), (0, ""))
            self.assertEqual(path.read_bytes(), _CERT.read_bytes())
            self.assertEqual(json.loads(out)["file_sha256"], hashlib.sha256(_CERT.read_bytes()).hexdigest())
            rc, out, err = _run_cli(["--write", str(Path(tmp) / "missing" / "out.json")])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "PARENT_MISSING")
            rc, out, err = _run_cli(["--write", tmp])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "OPEN_FAILED")
            fifo = Path(tmp) / "fifo"
            os.mkfifo(fifo)
            rc, out, err = _run_cli(["--write", str(fifo)])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "OPEN_FAILED")
            rc, out, err = _run_cli(["--check", str(fifo)])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "NON_REGULAR_FILE")
            rc, out, err = _run_cli(["--write", os.devnull])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "NON_REGULAR_FILE")
            # an existing file is replaced, not appended to
            path.write_bytes(b"x" * (2 * len(_CERT.read_bytes())))
            rc, out, err = _run_cli(["--write", str(path)])
            self.assertEqual((rc, err), (0, ""))
            self.assertEqual(path.read_bytes(), _CERT.read_bytes())

    def test_tampered_certificates_are_refused(self) -> None:
        raw = _CERT.read_bytes()
        cert = json.loads(raw.decode("utf-8"))

        def dump(obj: dict) -> bytes:
            return oracle.canonical_json_bytes(obj) + b"\n"

        edited = copy.deepcopy(cert)
        edited["payload"]["kashi_polygon"]["sides"] = 805306367
        self._refused(dump(edited), "PAYLOAD_SHA_MISMATCH")
        self._refused(dump(_rehash(edited)), "REPLAY_MISMATCH")

        better = copy.deepcopy(cert)
        better["payload"]["seki_rule_on_the_last_three_polygons"]["on_inscribed_sexagesimal_places_agreeing_with_two_pi"] = 19
        self._refused(dump(_rehash(better)), "REPLAY_MISMATCH")

        relabelled = copy.deepcopy(cert)
        relabelled["payload"]["novelty_classification"] = "N1"
        self._refused(dump(_rehash(relabelled)), "NOVELTY_LABEL")

        bad_seal = copy.deepcopy(cert)
        bad_seal["certificate_sha256"] = "0" * 64
        self._refused(dump(bad_seal), "CERT_SHA_MISMATCH")

        extra = copy.deepcopy(cert)
        extra["note"] = "x"
        self._refused(dump(extra), "CERT_KEYS_MISMATCH")

        wrong_schema = copy.deepcopy(cert)
        wrong_schema["schema_version"] = "other"
        self._refused(dump(wrong_schema), "SCHEMA_MISMATCH")

        wrong_study = copy.deepcopy(cert)
        wrong_study["study_id"] = "OTHER"
        self._refused(dump(wrong_study), "STUDY_ID_MISMATCH")

        payload_list = copy.deepcopy(cert)
        payload_list["payload"] = []
        self._refused(dump(payload_list), "PAYLOAD_NOT_DICT")

        bad_hex = copy.deepcopy(cert)
        bad_hex["payload_sha256"] = "z" * 64
        self._refused(dump(bad_hex), "INVALID_HEX64")

        self._refused(raw + b"\n", "NON_CANONICAL_CERT_BYTES")
        self._refused(raw.replace(b"\n", b"\r\n"), "CR_FORBIDDEN")
        self._refused(json.dumps(cert, indent=1).encode("ascii") + b"\n", "NON_CANONICAL_CERT_BYTES")
        self._refused(raw.replace(b'"sides":805306368', b'"sides":805306368.0'), "JSON_FLOAT_FORBIDDEN")
        self._refused(raw.replace(b'"sides":805306368', b'"sides":NaN'), "JSON_CONSTANT_FORBIDDEN")
        self._refused(raw.replace(b'"sides":805306368', b'"sides":805306368,"sides":805306368'), "JSON_DUPLICATE_KEY")
        self._refused(b"", "EMPTY_JSON")
        self._refused(b" " * cli.MAX_JSON_BYTES, "EMPTY_JSON")
        self._refused(b" " * (cli.MAX_JSON_BYTES + 1), "FILE_TOO_LARGE")
        deep = b"[" * 40 + b"]" * 40 + b"\n"
        self._refused(deep, "JSON_DEPTH_EXCEEDED")
        self._refused(b'{"n":1' + b"0" * 200 + b"}\n", "INT_TOO_LARGE")
        self._refused(b"{", "JSON_SYNTAX_ERROR")
        self._refused(b"[]\n", "CERT_NOT_DICT")
        self._refused(b"\xff\xfe\n", "INVALID_UTF8")

    def test_cli_refusals(self) -> None:
        rc, out, err = _run_cli(["--standalone", "--no-replay"])
        self.assertEqual(rc, 1)
        self.assertEqual(json.loads(err)["error_code"], "INVALID_CLI_ARGS")
        rc, out, err = _run_cli("--standalone")
        self.assertEqual(rc, 1)
        self.assertEqual(json.loads(err)["error_code"], "INVALID_CLI_ARGS")
        rc, out, err = _run_cli(["--write", str(_CERT), "--no-replay"])
        self.assertEqual(rc, 1)
        self.assertEqual(json.loads(err)["error_code"], "INVALID_CLI_ARGS")
        with tempfile.TemporaryDirectory() as tmp:
            rc, out, err = _run_cli(["--check", str(Path(tmp) / "absent.json")])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "OPEN_FAILED")
            rc, out, err = _run_cli(["--check", tmp])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "NON_REGULAR_FILE")
            link = Path(tmp) / "link.json"
            os.symlink(_CERT, link)
            rc, out, err = _run_cli(["--check", str(link)])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(err)["error_code"], "SYMLINK_FORBIDDEN")

    def test_validate_refuses_non_bool_replay_flag(self) -> None:
        cert = oracle.build_certificate()
        with self.assertRaises(oracle.KashiAccelerationError) as ctx:
            oracle.validate_certificate_payload(cert, full_replay=1)
        self.assertEqual(ctx.exception.code, "INVALID_BOOL")


class Hygiene(unittest.TestCase):
    def test_certificate_holds_no_float(self) -> None:
        with self.assertRaises(oracle.KashiAccelerationError) as ctx:
            oracle.canonical_json_bytes({"x": 1 / 2})
        self.assertEqual(ctx.exception.code, "FORBIDDEN_JSON_TYPE")
        oracle.validate_strict_json_tree(json.loads(_CERT.read_bytes().decode("utf-8")))

    def test_no_bare_assert_no_float_no_crlf(self) -> None:
        allowed = {
            "__future__", "argparse", "ast", "contextlib", "copy", "errno", "fractions", "hashlib", "importlib.util",
            "io", "json", "math", "os", "pathlib", "stat", "subprocess", "sys", "tempfile", "typing", "unittest",
            "kashi_acceleration_oracle", "verify_kashi_acceleration",
        }
        for name in _STUDY_FILES:
            raw = (_HERE / name).read_bytes()
            self.assertNotIn(b"\r", raw)
            tree = ast.parse(raw.decode("utf-8"))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert)
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, (float, complex))
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(node.func.id, "float")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(alias.name, allowed)
                if isinstance(node, ast.ImportFrom):
                    self.assertIn(node.module, allowed)


def _run() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    if result.wasSuccessful() and result.testsRun > 0:
        return 0
    sys.stderr.write(stream.getvalue())
    return 1


if __name__ == "__main__":
    raise SystemExit(_run())
