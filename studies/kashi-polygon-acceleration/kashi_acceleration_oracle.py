#!/usr/bin/env python3
"""
Pure-integer (zero IEEE-754 floats, zero bare asserts) oracle for the study
studies/kashi-polygon-acceleration/ in Foundation-0/bayt-al-hikma.

Object: the sequence of regular polygons with 6 * 2^k sides, k = 0..27, in a
circle of radius 1. Its last member, 3 * 2^28 = 805,306,368 sides, is the
polygon certified for Jamshid al-Kashi (1424) in veins-and-branches/.

Question: what do two later extrapolation rules give when they are applied to
the last members of that sequence?
  - the one-third rule read into Liu Hui's correction of 263:  c + (c - b) / 3
  - Seki Takakazu (published 1712):  b + (b - a)(c - b) / ((b - a) - (c - b))

Every number is a closed interval of scaled integers with outward rounding.
The reference value of 2*pi is a Machin arctangent bracket computed here.
This is a counterfactual computation. It makes no claim that al-Kashi knew
either rule, and no claim of transmission between the three traditions.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from typing import Any

SCHEMA_VERSION = "bayt_al_hikma.kashi_polygon_acceleration.v1"
STUDY_ID = "KASHI_POLYGON_ACCELERATION"
MAX_JSON_DEPTH = 32
MAX_JSON_INT_DIGITS = 128

PREC_DIGITS = 110
SCALE = 10 ** PREC_DIGITS
KASHI_DOUBLINGS = 27
KASHI_SIDES = 805306368
# 2*pi as stated in al-Risala al-Muhitiyya (1424), as recorded in
# veins-and-branches/bayt_al_hikma_veins_certifier.py: 6;16,59,28,1,34,51,46,14,50
KASHI_1424_TWOPI_SEXAGESIMAL = (6, 16, 59, 28, 1, 34, 51, 46, 14, 50)
SENSITIVITY_EXPONENT = 40

_HEX_LOWER = frozenset("0123456789abcdef")


class KashiAccelerationError(ValueError):
    """Fail-closed domain error with a machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    """Explicit guard that python -O cannot strip."""
    if cond is not True:
        raise KashiAccelerationError(code, message)


def require_exact_int(val: Any, label: str, lo: int | None = None, hi: int | None = None) -> int:
    require_ok(type(val) is int, "INVALID_INT", f"{label} must be exact int")
    if lo is not None:
        require_ok(val >= lo, "INT_OUT_OF_RANGE", f"{label} < {lo}")
    if hi is not None:
        require_ok(val <= hi, "INT_OUT_OF_RANGE", f"{label} > {hi}")
    return val


def require_exact_str(val: Any, label: str, *, min_len: int = 1) -> str:
    require_ok(type(val) is str, "INVALID_STR", f"{label} must be exact str")
    require_ok(len(val) >= min_len, "EMPTY_STR", f"{label} too short")
    return val


def require_hex64(val: Any, label: str) -> str:
    s = require_exact_str(val, label, min_len=64)
    require_ok(len(s) == 64 and all(ch in _HEX_LOWER for ch in s), "INVALID_HEX64", f"{label} invalid hex64")
    return s


def validate_strict_json_tree(obj: Any, path: str = "root", depth: int = 0) -> None:
    require_ok(depth <= MAX_JSON_DEPTH, "JSON_DEPTH_EXCEEDED", f"{path}: depth > {MAX_JSON_DEPTH}")
    t = type(obj)
    if t is dict:
        for k, v in obj.items():
            require_ok(type(k) is str, "INVALID_JSON_KEY", f"{path}: non-str key")
            validate_strict_json_tree(v, f"{path}.{k}", depth + 1)
    elif t is list:
        for idx, item in enumerate(obj):
            validate_strict_json_tree(item, f"{path}[{idx}]", depth + 1)
    elif t is int:
        require_ok(len(str(abs(obj))) <= MAX_JSON_INT_DIGITS, "INT_TOO_LARGE", f"{path}: integer digit cap exceeded")
    elif t is str or t is bool or obj is None:
        return
    else:
        raise KashiAccelerationError("FORBIDDEN_JSON_TYPE", f"{path}: forbidden JSON type {t.__name__}")


def canonical_json_bytes(obj: Any) -> bytes:
    validate_strict_json_tree(obj, "canonical")
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return text.encode("ascii")


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


# ---------------------------------------------------------------------------
# Interval arithmetic on integers scaled by SCALE, rounded outward
# ---------------------------------------------------------------------------

def _floor_div(num: int, den: int) -> int:
    return num // den


def _ceil_div(num: int, den: int) -> int:
    return -((-num) // den)


class Interval:
    """Closed interval [lo, hi] of integers that stand for lo/SCALE and hi/SCALE."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int) -> None:
        require_ok(type(lo) is int and type(hi) is int, "INTERVAL_NOT_INT", "interval ends must be exact int")
        require_ok(lo <= hi, "INTERVAL_ORDER", "interval lower end exceeds upper end")
        self.lo = lo
        self.hi = hi

    def __add__(self, other: "Interval") -> "Interval":
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Interval") -> "Interval":
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def width(self) -> int:
        return self.hi - self.lo


def iv_const(n: int) -> Interval:
    require_exact_int(n, "interval constant")
    return Interval(n * SCALE, n * SCALE)


def iv_from_fraction(q: Fraction) -> Interval:
    require_ok(type(q) is Fraction, "INVALID_FRACTION", "expected exact Fraction")
    return Interval(_floor_div(q.numerator * SCALE, q.denominator), _ceil_div(q.numerator * SCALE, q.denominator))


def iv_times_int(a: Interval, k: int) -> Interval:
    require_exact_int(k, "interval integer factor", lo=1)
    return Interval(a.lo * k, a.hi * k)


def iv_over_int(a: Interval, k: int) -> Interval:
    require_exact_int(k, "interval integer divisor", lo=1)
    return Interval(_floor_div(a.lo, k), _ceil_div(a.hi, k))


def iv_mul(a: Interval, b: Interval) -> Interval:
    products = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    return Interval(_floor_div(min(products), SCALE), _ceil_div(max(products), SCALE))


def iv_div(a: Interval, b: Interval) -> Interval:
    require_ok(b.lo > 0 or b.hi < 0, "INTERVAL_DIVISOR_HAS_ZERO", "divisor interval contains zero")
    pairs = ((a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi))
    return Interval(
        min(_floor_div(n * SCALE, d) for n, d in pairs),
        max(_ceil_div(n * SCALE, d) for n, d in pairs),
    )


def iv_sqrt(a: Interval) -> Interval:
    require_ok(a.lo >= 0, "INTERVAL_SQRT_NEGATIVE", "square root of a negative interval")
    top = a.hi * SCALE
    root_hi = math.isqrt(top)
    return Interval(math.isqrt(a.lo * SCALE), root_hi + (0 if root_hi * root_hi == top else 1))


def iv_widen(a: Interval, delta: int) -> Interval:
    require_exact_int(delta, "widening", lo=0)
    return Interval(a.lo - delta, a.hi + delta)


# ---------------------------------------------------------------------------
# The polygon sequence and the reference value
# ---------------------------------------------------------------------------

def polygon_perimeters(doublings: int) -> list[dict[str, Any]]:
    """Perimeters of the regular 6 * 2^k-gons in and around a circle of radius 1, k = 0..doublings.

    side_0^2 = 1 (hexagon). With root = sqrt(4 - side^2) = 2 cos(pi/n):
      inscribed perimeter     = n * side          (below 2*pi)
      circumscribed perimeter = 2 * n * side/root (above 2*pi)
      next side^2             = side^2 / (2 + root)
    The last line is 2 - sqrt(4 - side^2) with the subtraction removed.
    """
    steps = require_exact_int(doublings, "doublings", lo=0, hi=40)
    side_sq = iv_const(1)
    sides = 6
    out: list[dict[str, Any]] = []
    for k in range(steps + 1):
        side = iv_sqrt(side_sq)
        root = iv_sqrt(iv_const(4) - side_sq)
        inscribed = iv_times_int(side, sides)
        circumscribed = iv_div(iv_times_int(side, 2 * sides), root)
        out.append({"doublings": k, "sides": sides, "inscribed": inscribed, "circumscribed": circumscribed})
        side_sq = iv_div(side_sq, iv_const(2) + root)
        require_ok(side_sq.lo > 0, "POLYGON_SIDE_NOT_POSITIVE", "side^2 must stay positive")
        sides *= 2
    return out


def atan_inverse_bracket(x: int, terms: int) -> tuple[Fraction, Fraction]:
    """Bracket of arctan(1/x) from its alternating series; an even number of terms."""
    require_exact_int(x, "arctan argument", lo=2)
    require_exact_int(terms, "arctan terms", lo=2)
    require_ok(terms % 2 == 0, "ATAN_ODD_TERMS", "an even number of terms is required")
    total = Fraction(0)
    for k in range(terms):
        term = Fraction(1, (2 * k + 1) * x ** (2 * k + 1))
        total += term if k % 2 == 0 else -term
    return (total, total + Fraction(1, (2 * terms + 1) * x ** (2 * terms + 1)))


def two_pi_interval() -> Interval:
    """2*pi = 32 arctan(1/5) - 8 arctan(1/239) (Machin, 1706), as a certified interval."""
    lo5, hi5 = atan_inverse_bracket(5, 84)
    lo239, hi239 = atan_inverse_bracket(239, 26)
    lo = 32 * lo5 - 8 * hi239
    hi = 32 * hi5 - 8 * lo239
    out = Interval(_floor_div(lo.numerator * SCALE, lo.denominator), _ceil_div(hi.numerator * SCALE, hi.denominator))
    require_ok(out.width() < 10 ** (PREC_DIGITS - 100), "TWO_PI_BRACKET_TOO_WIDE", "2*pi bracket wider than 1e-100")
    return out


# ---------------------------------------------------------------------------
# The two rules
# ---------------------------------------------------------------------------

def seki_rule(a: Interval, b: Interval, c: Interval) -> Interval:
    """b + (b - a)(c - b) / ((b - a) - (c - b)); published 1712, rediscovered by Aitken in 1926."""
    d1 = b - a
    d2 = c - b
    return b + iv_div(iv_mul(d1, d2), d1 - d2)


def liu_hui_rule(b: Interval, c: Interval) -> Interval:
    """c + (c - b) / 3; the one-third rule read into Liu Hui's correction of 263."""
    return c + iv_over_int(c - b, 3)


def seki_rule_q(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    d1 = b - a
    d2 = c - b
    require_ok(d1 != d2, "SEKI_RULE_DEGENERATE", "equal successive differences")
    return b + d1 * d2 / (d1 - d2)


def liu_hui_rule_q(b: Fraction, c: Fraction) -> Fraction:
    return c + (c - b) / 3


# ---------------------------------------------------------------------------
# Certified comparisons
# ---------------------------------------------------------------------------

def distance_bounds(value: Interval, target: Interval) -> tuple[int, int, str]:
    """(lower, upper, side): lower < |value - target| < upper in scaled units, value strictly on one side."""
    if value.hi < target.lo:
        return (target.lo - value.hi, target.hi - value.lo, "below")
    require_ok(target.hi < value.lo, "INTERVALS_NOT_SEPARATED", "value interval is not separated from the target")
    return (value.lo - target.hi, value.hi - target.lo, "above")


def error_record(value: Interval, target: Interval) -> dict[str, Any]:
    """|value - target| is certified below 10^-g and above 10^-h, with three leading digits.

    "value_lies" says on which side of the target the value is.
    """
    lower, upper, side = distance_bounds(value, target)
    g = 0
    while upper * 10 ** (g + 1) < SCALE:
        g += 1
    h = 0
    while lower * 10 ** h < SCALE:
        h += 1
    require_ok(h == g + 1, "ERROR_STRADDLES_POWER_OF_TEN", "error bounds straddle a power of ten")
    shift = 10 ** (h + 2)
    digits_lo = _floor_div(lower * shift, SCALE)
    digits_hi = _floor_div(upper * shift, SCALE)
    require_ok(digits_lo == digits_hi and 100 <= digits_lo <= 999, "ERROR_DIGITS_AMBIGUOUS", "leading digits not pinned")
    text = str(digits_lo)
    return {
        "value_lies": side,
        "less_than_10_to_minus": g,
        "greater_than_10_to_minus": h,
        "leading_digits_truncated": f"{text[0]}.{text[1:]}e-{h}",
    }


def halved(a: Interval) -> Interval:
    return iv_over_int(a, 2)


def base_digits(value: int, base: int, places: int) -> list[int]:
    """Whole part and the first `places` digits in `base` of value/SCALE, truncated."""
    require_ok(value >= 0, "DIGITS_NEGATIVE", "digits of a negative value")
    require_exact_int(base, "base", lo=2)
    require_exact_int(places, "places", lo=1, hi=60)
    whole, frac = divmod(value, SCALE)
    out = [whole]
    for _ in range(places):
        digit, frac = divmod(frac * base, SCALE)
        out.append(digit)
    return out


def pinned_digits(value: Interval, base: int, places: int) -> list[int]:
    lo_digits = base_digits(value.lo, base, places)
    require_ok(lo_digits == base_digits(value.hi, base, places), "DIGITS_NOT_PINNED", "interval ends differ in the digits asked for")
    return lo_digits


def places_agreeing(value: Interval, target: Interval, base: int, places: int) -> int:
    """Number of leading fractional places in `base` on which value and target agree."""
    v = pinned_digits(value, base, places)
    t = pinned_digits(target, base, places)
    require_ok(v[0] == t[0], "WHOLE_PARTS_DIFFER", "whole parts differ")
    count = 0
    for dv, dt in zip(v[1:], t[1:]):
        if dv != dt:
            return count
        count += 1
    raise KashiAccelerationError("AGREEMENT_NOT_BOUNDED", "values agree on every place asked for")


def decimal_text(value: Interval, places: int) -> str:
    digits = pinned_digits(value, 10, places)
    return f"{digits[0]}." + "".join(str(d) for d in digits[1:])


def sexagesimal_to_fraction(digits: tuple[int, ...]) -> Fraction:
    require_ok(len(digits) >= 2, "SEXAGESIMAL_TOO_SHORT", "need a whole part and one place")
    total = Fraction(require_exact_int(digits[0], "sexagesimal whole part", lo=0))
    for place, digit in enumerate(digits[1:], start=1):
        require_exact_int(digit, "sexagesimal digit", lo=0, hi=59)
        total += Fraction(digit, 60 ** place)
    return total


# ---------------------------------------------------------------------------
# The exact identities behind the two rules
# ---------------------------------------------------------------------------

IDENTITY_LIMITS = (Fraction(3), Fraction(-7, 5))
IDENTITY_AMPLITUDES = (Fraction(1, 2), Fraction(-4, 3))
IDENTITY_RATIOS = (Fraction(1, 4), Fraction(1, 3), Fraction(-2, 5), Fraction(9, 10), Fraction(1, 16))
# Finite decimals, so that each one is a point interval at SCALE.
COINCIDENCE_STARTS = (Fraction(0), Fraction(5, 8), Fraction(-11, 4))
COINCIDENCE_FIRST_STEPS = (Fraction(1), Fraction(-3, 8), Fraction(22, 5))
COINCIDENCE_RATIOS = (Fraction(1, 4), Fraction(1, 2), Fraction(-2, 5), Fraction(9, 10), Fraction(1, 16))


def check_limit_identities() -> dict[str, int]:
    """On x_n = limit + amplitude * ratio^n: Seki's rule returns the limit for every ratio,
    and the one-third rule returns it exactly when the ratio is 1/4."""
    geometric = 0
    third_exact = 0
    third_inexact = 0
    for limit in IDENTITY_LIMITS:
        for amplitude in IDENTITY_AMPLITUDES:
            for ratio in IDENTITY_RATIOS:
                x = [limit + amplitude * ratio ** n for n in range(3)]
                require_ok(seki_rule_q(x[0], x[1], x[2]) == limit, "SEKI_NOT_EXACT_ON_GEOMETRIC", "rule misses the limit")
                geometric += 1
                hits = liu_hui_rule_q(x[1], x[2]) == limit
                require_ok(hits is (ratio == Fraction(1, 4)), "ONE_THIRD_RULE_RATIO", "one-third rule exact iff ratio 1/4")
                if hits:
                    third_exact += 1
                else:
                    third_inexact += 1
    return {
        "seki_rule_returns_the_limit_on_geometric_error_cases": geometric,
        "one_third_rule_returns_the_limit_cases_all_with_ratio_one_quarter": third_exact,
        "one_third_rule_misses_the_limit_cases_all_with_other_ratios": third_inexact,
    }


def interval_contains(a: Interval, q: Fraction) -> bool:
    scaled = q.numerator * SCALE
    return a.lo * q.denominator <= scaled <= a.hi * q.denominator


def check_rule_coincidence() -> dict[str, int]:
    """On any a, b, c the two rules agree exactly when (c - b) / (b - a) = 1/4.

    The same cases check the interval forms of the rules, which are the ones applied to the
    polygons, against the exact rational forms.
    """
    coincide = 0
    differ = 0
    for start in COINCIDENCE_STARTS:
        for step in COINCIDENCE_FIRST_STEPS:
            for ratio in COINCIDENCE_RATIOS:
                a, b = start, start + step
                c = b + step * ratio
                seki_q = seki_rule_q(a, b, c)
                liu_q = liu_hui_rule_q(b, c)
                same = seki_q == liu_q
                require_ok(same is (ratio == Fraction(1, 4)), "RULES_COINCIDE_RATIO", "rules coincide iff ratio 1/4")
                ia, ib, ic = iv_from_fraction(a), iv_from_fraction(b), iv_from_fraction(c)
                require_ok(interval_contains(seki_rule(ia, ib, ic), seki_q), "INTERVAL_SEKI_RULE_DISAGREES", "interval form misses the exact value")
                require_ok(interval_contains(liu_hui_rule(ib, ic), liu_q), "INTERVAL_LIU_HUI_RULE_DISAGREES", "interval form misses the exact value")
                if same:
                    coincide += 1
                else:
                    differ += 1
    return {
        "rules_coincide_cases_all_with_ratio_one_quarter": coincide,
        "rules_differ_cases_all_with_other_ratios": differ,
        "interval_forms_checked_against_exact_forms_cases": coincide + differ,
    }


def certified_smaller(lower: int, upper: int, ref_lower: int, ref_upper: int) -> bool:
    """True if [lower, upper] lies wholly below [ref_lower, ref_upper], False if wholly above."""
    if upper < ref_lower:
        return True
    require_ok(lower > ref_upper, "COMPARISON_UNDECIDED", "the two error intervals overlap")
    return False


def first_true(flags: list[bool]) -> int:
    """Index of the first True in a list that must read False, ..., False, True, ..., True."""
    require_ok(True in flags, "FIRST_WIN_MISSING", "the rule never gets ahead")
    first = flags.index(True)
    require_ok(False not in flags[first:], "NOT_MONOTONE", "once ahead the rule must stay ahead")
    return first


# ---------------------------------------------------------------------------
# The study
# ---------------------------------------------------------------------------

def build_payload() -> dict[str, Any]:
    two_pi = two_pi_interval()
    pi = halved(two_pi)
    polys = polygon_perimeters(KASHI_DOUBLINGS)
    require_ok(len(polys) == KASHI_DOUBLINGS + 1, "POLYGON_COUNT", "unexpected polygon count")
    for prev, cur in zip(polys, polys[1:]):
        require_ok(cur["sides"] == 2 * prev["sides"], "POLYGON_SIDES", "sides must double")
        require_ok(prev["inscribed"].hi < cur["inscribed"].lo, "INSCRIBED_NOT_INCREASING", "inscribed perimeters must rise")
        require_ok(cur["circumscribed"].hi < prev["circumscribed"].lo, "CIRCUMSCRIBED_NOT_DECREASING", "circumscribed perimeters must fall")
    for p in polys:
        require_ok(p["inscribed"].hi < two_pi.lo and two_pi.hi < p["circumscribed"].lo, "ARCHIMEDES_BRACKET", "2*pi must lie between the two perimeters")

    last = polys[KASHI_DOUBLINGS]
    require_ok(last["sides"] == KASHI_SIDES, "KASHI_SIDES", "last polygon must have 3 * 2^28 sides")
    ins = [p["inscribed"] for p in polys]
    circ = [p["circumscribed"] for p in polys]
    k = KASHI_DOUBLINGS

    stated = iv_from_fraction(sexagesimal_to_fraction(KASHI_1424_TWOPI_SEXAGESIMAL))
    _, stated_upper, _ = distance_bounds(stated, two_pi)
    stated_rounded = stated_upper < _floor_div(SCALE, 2 * 60 ** 9)
    require_ok(stated_rounded, "STATED_VALUE_NOT_ROUNDED", "stated value is not within half a unit of the ninth place")
    stated_inside = ins[k].hi < stated.lo and stated.hi < circ[k].lo
    require_ok(stated_inside, "STATED_VALUE_OUTSIDE_BRACKET", "stated value outside the polygon bracket")

    seki_ins = seki_rule(ins[k - 2], ins[k - 1], ins[k])
    seki_circ = seki_rule(circ[k - 2], circ[k - 1], circ[k])
    liu_ins = liu_hui_rule(ins[k - 1], ins[k])
    liu_circ = liu_hui_rule(circ[k - 1], circ[k])

    quarter = iv_from_fraction(Fraction(1, 4))
    ratio_ins = iv_div(ins[k] - ins[k - 1], ins[k - 1] - ins[k - 2])
    ratio_circ = iv_div(circ[k] - circ[k - 1], circ[k - 1] - circ[k - 2])

    # Fewest doublings at which each rule, on inscribed polygons, beats the last polygon alone.
    raw_lower, raw_upper, _ = distance_bounds(ins[k], two_pi)
    seki_flags: list[bool] = []
    liu_flags: list[bool] = []
    for j in range(2, k + 1):
        s_lower, s_upper, _ = distance_bounds(seki_rule(ins[j - 2], ins[j - 1], ins[j]), two_pi)
        l_lower, l_upper, _ = distance_bounds(liu_hui_rule(ins[j - 1], ins[j]), two_pi)
        seki_flags.append(certified_smaller(s_lower, s_upper, raw_lower, raw_upper))
        liu_flags.append(certified_smaller(l_lower, l_upper, raw_lower, raw_upper))
    first_seki = 2 + first_true(seki_flags)
    first_liu = 2 + first_true(liu_flags)
    table = [
        {
            "doublings": j,
            "sides_of_largest_polygon_used": polys[j]["sides"],
            "seki_rule_beats_the_805306368_gon": seki_flags[j - 2],
            "liu_hui_rule_beats_the_805306368_gon": liu_flags[j - 2],
        }
        for j in range(2, k + 1)
    ]

    # How far an uncertainty in the perimeters travels through each rule.
    delta = 10 ** (PREC_DIGITS - SENSITIVITY_EXPONENT)
    seki_wide = seki_rule(iv_widen(ins[k - 2], delta), iv_widen(ins[k - 1], delta), iv_widen(ins[k], delta))
    liu_wide = liu_hui_rule(iv_widen(ins[k - 1], delta), iv_widen(ins[k], delta))
    seki_factor = _ceil_div(seki_wide.width(), 2 * delta)
    liu_factor = _ceil_div(liu_wide.width(), 2 * delta)

    def sides_of(indices: tuple[int, ...]) -> list[int]:
        return [polys[i]["sides"] for i in indices]

    def rule_block(formula: str, used: tuple[int, ...], value_ins: Interval, value_circ: Interval) -> dict[str, Any]:
        return {
            "formula": formula,
            "polygons_used_sides": sides_of(used),
            "on_inscribed_perimeters_error_against_two_pi": error_record(value_ins, two_pi),
            "on_inscribed_perimeters_halved_error_against_pi": error_record(halved(value_ins), pi),
            "on_circumscribed_perimeters_error_against_two_pi": error_record(value_circ, two_pi),
            "on_inscribed_value_decimal_40_truncated": decimal_text(value_ins, 40),
            "on_inscribed_decimal_places_agreeing_with_two_pi": places_agreeing(value_ins, two_pi, 10, 50),
            "on_inscribed_sexagesimal_places_agreeing_with_two_pi": places_agreeing(value_ins, two_pi, 60, 30),
        }

    return {
        "schema_version": SCHEMA_VERSION,
        "study_id": STUDY_ID,
        "oracle_class": "exact",
        "novelty_classification": "N0_prior_art",
        "pure_integer_zero_float": True,
        "precision_decimal_digits": PREC_DIGITS,
        "quantity": "2*pi as the perimeter of regular polygons with 6*2^k sides, k = 0..27, in and around a circle of radius 1",
        "scope": [
            "counterfactual computation on the polygon sequence replayed in veins-and-branches",
            "no claim that al-Kashi knew either rule or could have used it",
            "no claim of transmission between the Chinese, Japanese and Persian traditions",
            "whether al-Kashi recorded the perimeters of the two polygons before the last was not checked",
            "the stated 1424 value is taken from veins-and-branches and was not re-read from a source here",
        ],
        "two_pi_reference": {
            "method": "Machin arctangent series bracket, 2*pi = 32 arctan(1/5) - 8 arctan(1/239)",
            "bracket_width_less_than_10_to_minus": 100,
            "decimal_40_truncated": decimal_text(two_pi, 40),
            "sexagesimal_20_truncated": pinned_digits(two_pi, 60, 20),
        },
        "kashi_polygon": {
            "doublings_from_the_hexagon": k,
            "sides": last["sides"],
            "inscribed_perimeter_error_against_two_pi": error_record(ins[k], two_pi),
            "inscribed_half_perimeter_error_against_pi": error_record(halved(ins[k]), pi),
            "circumscribed_perimeter_error_against_two_pi": error_record(circ[k], two_pi),
            "bracket_width": error_record(circ[k], ins[k])["leading_digits_truncated"],
            "inscribed_perimeter_decimal_40_truncated": decimal_text(ins[k], 40),
            "inscribed_perimeter_sexagesimal_10_truncated": pinned_digits(ins[k], 60, 10),
            "circumscribed_perimeter_sexagesimal_10_truncated": pinned_digits(circ[k], 60, 10),
            "inscribed_decimal_places_agreeing_with_two_pi": places_agreeing(ins[k], two_pi, 10, 50),
            "inscribed_sexagesimal_places_agreeing_with_two_pi": places_agreeing(ins[k], two_pi, 60, 30),
            "stated_1424_two_pi_sexagesimal": list(KASHI_1424_TWOPI_SEXAGESIMAL),
            "stated_value_strictly_inside_the_polygon_bracket": stated_inside,
            "stated_value_within_half_a_unit_of_the_ninth_sexagesimal_place": stated_rounded,
            "stated_value_error_against_two_pi": error_record(stated, two_pi),
        },
        "seki_rule_on_the_last_three_polygons": rule_block(
            "b + (b - a)(c - b) / ((b - a) - (c - b))", (k - 2, k - 1, k), seki_ins, seki_circ),
        "liu_hui_rule_on_the_last_two_polygons": rule_block(
            "c + (c - b) / 3", (k - 1, k), liu_ins, liu_circ),
        "ratio_of_the_last_two_differences": {
            "inscribed_distance_from_one_quarter": error_record(ratio_ins, quarter),
            "circumscribed_distance_from_one_quarter": error_record(ratio_circ, quarter),
        },
        "fewest_doublings_to_beat_the_last_polygon_alone": {
            "comparison": "error of the rule on inscribed perimeters against the error of the inscribed 805306368-gon",
            "seki_rule_doublings": first_seki,
            "seki_rule_polygons_used_sides": sides_of((first_seki - 2, first_seki - 1, first_seki)),
            "seki_rule_error_against_two_pi": error_record(
                seki_rule(ins[first_seki - 2], ins[first_seki - 1], ins[first_seki]), two_pi),
            "liu_hui_rule_doublings": first_liu,
            "liu_hui_rule_polygons_used_sides": sides_of((first_liu - 1, first_liu)),
            "liu_hui_rule_error_against_two_pi": error_record(liu_hui_rule(ins[first_liu - 1], ins[first_liu]), two_pi),
            "table": table,
        },
        "input_sensitivity": {
            "each_perimeter_widened_by_plus_or_minus_10_to_minus": SENSITIVITY_EXPONENT,
            "seki_rule_output_uncertainty_at_most_this_many_times_the_input": seki_factor,
            "liu_hui_rule_output_uncertainty_at_most_this_many_times_the_input": liu_factor,
            "reading": "to reach the accuracy above, each perimeter must itself be known to about that accuracy",
        },
        "identities": {**check_limit_identities(), **check_rule_coincidence()},
    }


def build_certificate() -> dict[str, Any]:
    """Compute everything from scratch and seal the canonical envelope."""
    payload = build_payload()
    payload_sha = sha256_canonical(payload)
    cert_sha = sha256_canonical({
        "schema_version": SCHEMA_VERSION,
        "study_id": STUDY_ID,
        "payload_sha256": payload_sha,
    })
    return {
        "schema_version": SCHEMA_VERSION,
        "study_id": STUDY_ID,
        "payload_sha256": payload_sha,
        "payload": payload,
        "certificate_sha256": cert_sha,
    }


def validate_certificate_payload(cert: Any, *, full_replay: bool = True) -> dict[str, Any]:
    """Fail-closed validation of the envelope, then a full recomputation unless told otherwise."""
    require_ok(type(full_replay) is bool, "INVALID_BOOL", "full_replay must be exact bool")
    require_ok(type(cert) is dict, "CERT_NOT_DICT", "certificate root must be dict")
    expected_top = {"schema_version", "study_id", "payload_sha256", "payload", "certificate_sha256"}
    require_ok(set(cert.keys()) == expected_top, "CERT_KEYS_MISMATCH", "unexpected envelope keys")
    require_ok(cert["schema_version"] == SCHEMA_VERSION, "SCHEMA_MISMATCH", "bad schema_version")
    require_ok(cert["study_id"] == STUDY_ID, "STUDY_ID_MISMATCH", "bad study_id")
    payload = cert["payload"]
    require_ok(type(payload) is dict, "PAYLOAD_NOT_DICT", "payload must be dict")
    validate_strict_json_tree(cert, "certificate")

    claimed_payload_sha = require_hex64(cert["payload_sha256"], "payload_sha256")
    computed_payload_sha = sha256_canonical(payload)
    require_ok(claimed_payload_sha == computed_payload_sha, "PAYLOAD_SHA_MISMATCH", "payload digest mismatch")
    claimed_cert_sha = require_hex64(cert["certificate_sha256"], "certificate_sha256")
    computed_cert_sha = sha256_canonical({
        "schema_version": cert["schema_version"],
        "study_id": cert["study_id"],
        "payload_sha256": computed_payload_sha,
    })
    require_ok(claimed_cert_sha == computed_cert_sha, "CERT_SHA_MISMATCH", "certificate digest mismatch")
    require_ok(payload.get("novelty_classification") == "N0_prior_art", "NOVELTY_LABEL", "novelty label must stay N0")

    if full_replay:
        rebuilt = build_certificate()
        require_ok(
            rebuilt["payload_sha256"] == computed_payload_sha and rebuilt["payload"] == payload,
            "REPLAY_MISMATCH",
            "recomputed certificate differs from the committed payload",
        )
    return {
        "valid": True,
        "schema_version": SCHEMA_VERSION,
        "full_replay": full_replay,
        "payload_sha256": computed_payload_sha,
        "certificate_sha256": computed_cert_sha,
    }
