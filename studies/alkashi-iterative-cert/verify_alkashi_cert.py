"""Exact endpoint and trajectory checker. Run with --check for the JSON receipt.

The analytic inputs are the positive-root formulas for sin(18), cos(18),
sin(15), cos(15), sin(3) = sin(18 - 15), and the triple-angle identity.
Angles are in degrees. The irrational sines are never Fraction objects.
"""

import json
import sys
from dataclasses import dataclass, replace
from fractions import Fraction as F


S = 10**12
UNIT_D = F(3, 4)
B = F(1, 50)
BASE60_B = F(6, 5)
R = F(1, 625)
GRIDS = tuple(10**p for p in range(8, 14))


class CertError(ValueError):
    def __init__(self, code):
        self.code = code
        super().__init__(code)


def require(condition, code):
    if not condition:
        raise CertError(code)


@dataclass(frozen=True)
class Witness:
    # Pairs are integer endpoints with implicit denominator S.
    roots: tuple = (
        (1414213562373, 1414213562374),
        (1732050807568, 1732050807569),
        (2236067977499, 2236067977500),
        (3804226065180, 3804226065181),
    )
    s3: tuple = (52335956242, 52335956244)
    rows: tuple = (
        (17445318747, 17455985415),
        (17452397805, 17452410799),
        (17452406426, 17452406443),
        (17452406436, 17452406438),
    )
    prefix: tuple = (1, 2, 49, 43, 11, 14)
    ratio_a_tight: F = F(49, 37500)
    base60_c_multiplier: int = 54000
    six_base60_places: int = 9
    perturbed: tuple = (
        1666049, 16666660, 166666666, 1666666667, 16666666666, 166666666667,
    )


BASE = Witness()


def interval(pair):
    return F(pair[0], S), F(pair[1], S)


def domain(w):
    """Shape, sign and range only; faults must pass independently of truth."""
    require(len(w.roots) == 4 and len(w.rows) == 4, "E_SHAPE")
    for a, b in (*w.roots, w.s3, *w.rows):
        require(type(a) is int and type(b) is int and 0 < a < b, "E_DOMAIN")
    require(all(S < lo for lo, _ in w.roots), "E_DOMAIN")
    require(w.s3[1] < S and all(F(hi, S) <= B for _, hi in w.rows), "E_DOMAIN")
    require(len(w.prefix) == 6 and w.prefix[0] == 1, "E_DOMAIN")
    require(all(type(i) is int and 0 <= i < 60 for i in w.prefix), "E_DOMAIN")
    require(isinstance(w.ratio_a_tight, F) and 0 < w.ratio_a_tight < 1, "E_DOMAIN")
    require(type(w.base60_c_multiplier) is int and w.base60_c_multiplier > 0, "E_DOMAIN")
    require(type(w.six_base60_places) is int and 1 <= w.six_base60_places <= 12, "E_DOMAIN")
    require(len(w.perturbed) == len(GRIDS), "E_SHAPE")
    for n, g in zip(w.perturbed, GRIDS):
        require(type(n) is int and 0 < F(n, g) < B, "E_DOMAIN")


def radical_bounds(w):
    (a, A), (b, B3), (c, C), (d, D) = map(interval, w.roots)
    for name, n, lo, hi in (("2", 2, a, A), ("3", 3, b, B3), ("5", 5, c, C)):
        require(lo**2 < n, "E_SQRT" + name + "_LO")
        require(n < hi**2, "E_SQRT" + name + "_HI")
    require(d**2 < 10 + 2*c, "E_NESTED_LO")
    require(10 + 2*C < D**2, "E_NESTED_HI")
    # sin(18 - 15); all factors positive. In subtraction the endpoints cross.
    low = ((c - 1)*a*(b + 1) - D*A*(B3 - 1)) / 16
    high = ((C - 1)*A*(B3 + 1) - d*a*(b - 1)) / 16
    sl, sh = interval(w.s3)
    require(sl < low, "E_S3_LO")
    require(high < sh, "E_S3_HI")
    return sl, sh


def step(x, c, divisor):
    return F(x**3 + c, divisor)


def ratio(divisor, bound):
    return F(3 * bound**2, divisor)


def precision(w):
    wide = ratio(45, F(1, 6))
    tight = ratio(45, F(7, 50))
    require(wide == F(1, 540) and wide < F(1, 100) < F(1, 60), "E_RATIO_A")
    require(tight == w.ratio_a_tight and tight < F(1, 600), "E_RATIO_A_TIGHT")
    require(ratio(2700, BASE60_B) == ratio(UNIT_D, B) == R, "E_RATIO_BC")

    # Coefficients of y^3 and s, not just agreement at a sample point.
    require(F(60, 1) / UNIT_D == F(60**3, 2700), "E_CUBIC_SCALE")
    require(F(60, 4) / UNIT_D == F(w.base60_c_multiplier, 2700), "E_CONJUGACY")
    require(R < F(1, 60) and R < F(1, 100), "E_ONE_STEP")
    require(R**2 < F(1, 60**3), "E_TWO_STEPS")
    error = BASE60_B * R**6
    require(error < F(1, 60**w.six_base60_places), "E_SIX_BASE60")
    require(R**6 < error < F(1, 10**16), "E_SIX_DEC")
    return {"D45_B1/6": str(wide), "D45_B7/50": str(tight),
            "sexagesimal": str(R), "unit": str(R)}, error


def cell(digits):
    n = 0
    for digit in digits:
        n = 60*n + digit
    den = 60**(len(digits) - 1)
    return F(n, den), F(n + 1, den)


def bracket(w, sl, sh):
    xl, xh = F(0), B
    require(step(xh, sh/4, UNIT_D) <= B, "E_SELF_MAP")
    for pair in w.rows:
        yl, yh = interval(pair)
        require(yl <= step(xl, sl/4, UNIT_D), "E_STEP_LO")
        require(step(xh, sh/4, UNIT_D) <= yh, "E_STEP_HI")
        require(xl <= yl < yh <= xh, "E_NESTING")
        xl, xh = yl, yh

    # Independent check via the cubic residual instead of iterates.
    # 3y-4y^3 increases on [0,1/2]; sin(1) lies there by acute-angle order.
    require(3*xl - 4*xl**3 < sl < sh < 3*xh - 4*xh**3, "E_RESIDUAL")
    left, right = cell(w.prefix)
    require(left <= 60*xl < 60*xh < right, "E_PREFIX")
    return xl, xh


def cascade(w):
    # A genuinely rational fixed point, not an approximation labeled sin(1).
    target, c = F(1, 60), F(2699, 216000)
    require(step(target, c, UNIT_D) == target, "E_FIXED_POINT")
    x, weight, geometric, power = F(0), F(0), F(0), F(1)
    uniform = F(1, GRIDS[0])
    for n, grid in zip(w.perturbed, GRIDS):
        y = F(n, grid)
        eps = F(1, grid)
        tx = step(x, c, UNIT_D)
        require(abs(y - tx) <= eps, "E_DEFECT")
        require(abs(tx - target) <= R*abs(x - target), "E_LIPSCHITZ")
        weight = R*weight + eps
        geometric = R*geometric + 1
        power *= R
        require(abs(y - target) <= power*target + weight, "E_STAGE_A")
        require((1 - R)*geometric == 1 - power, "E_TELESCOPE")
        ceiling = (1 - R)*power*target + (1 - power)*uniform
        require((1 - R)*abs(y - target) <= ceiling <=
                (1 - R)*power*target + uniform, "E_STAGE_B")
        x = y
    return {"depth": len(GRIDS), "fixed_point": str(target),
            "final_error": str(abs(x - target)), "weighted_defects_bound": str(weight)}


def verify(w):
    domain(w)
    sl, sh = radical_bounds(w)
    ratios, error = precision(w)
    xl, xh = bracket(w, sl, sh)
    return {
        "cascade": cascade(w),
        "radical_scale": S,
        "ratios": ratios,
        "base60_c_multiplier_of_sin3": w.base60_c_multiplier,
        "base60_prefix": list(w.prefix),
        "base60_six_step_abs_error_lt": ["1/60^9", "1/10^16"],
        "base60_six_step_error_bound": str(error),
        "base60_witness_bracket": [str(60*xl), str(60*xh)],
        "sin3_radical_bracket": [str(sl), str(sh)],
    }


def faults(w):
    def shift(pair):
        return pair[0] + 1, pair[1] + 1

    return (
        ("E_SQRT2_LO", replace(w, roots=(shift(w.roots[0]), *w.roots[1:]))),
        ("E_NESTED_LO", replace(w, roots=(*w.roots[:3], shift(w.roots[3])))),
        ("E_S3_HI", replace(w, s3=(w.s3[0], w.s3[1] - 1))),
        ("E_RATIO_A_TIGHT", replace(w, ratio_a_tight=F(49, 37501))),
        ("E_CONJUGACY", replace(w, base60_c_multiplier=900)),
        ("E_SIX_BASE60", replace(w, six_base60_places=10)),
        ("E_STEP_LO", replace(w, rows=((w.rows[0][0] + 1, w.rows[0][1]), *w.rows[1:]))),
        ("E_PREFIX", replace(w, prefix=(*w.prefix[:-1], w.prefix[-1] + 1))),
        ("E_DEFECT", replace(w, perturbed=(*w.perturbed[:-1], w.perturbed[-1] + 1))),
    )


def checked_receipt():
    result = verify(BASE)
    rejected = []
    for expected, mutant in faults(BASE):
        domain(mutant)
        try:
            verify(mutant)
        except CertError as failure:
            require(failure.code == expected, "E_MISDIAGNOSED_" + expected)
        else:
            raise CertError("E_SURVIVED_" + expected)
        rejected.append(expected)
    result["rejected_controls"] = sorted(rejected)
    return result


def main(args):
    if args != ["--check"]:
        print("usage: python3 verify_alkashi_cert.py --check", file=sys.stderr)
        return 2
    print(json.dumps(checked_receipt(), sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
