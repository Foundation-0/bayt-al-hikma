#!/usr/bin/env python3
"""Deterministic exact-arithmetic checks for five historical operator units."""

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.joinpath("lean")
CORE_PATH = LEAN_DIR.joinpath("HistoricalChakravalaDayanNikkassuCore.lean")
CHECK_PATH = LEAN_DIR.joinpath("check_axioms.lean")
TOOLCHAIN_PATH = HERE.joinpath("lean-toolchain")
MODULE = "HistoricalChakravalaDayanNikkassu"
CORE_MODULE = MODULE + "Core"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.37.1"
EXPECTED_THEOREMS = 75
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|set_option)\b")
THEOREM_RE = re.compile(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_]+)", re.MULTILINE)
PRINT_RE = re.compile(
    r"^#print axioms " + re.escape(MODULE) + r"\.([A-Za-z0-9_]+)\s*$",
    re.MULTILINE,
)


class Failure(Exception):
    """A failed exact check."""


class Ledger:
    """Count checks and stop at the first failure."""

    def __init__(self):
        self.checks = 0

    def require(self, condition, label):
        self.checks = self.checks + 1
        if condition is not True:
            raise Failure(label)


def int_pow(base, exponent):
    """Raise an integer to a nonnegative integer power without float operators."""
    if type(base) is not int or type(exponent) is not int or exponent < 0:
        raise Failure("invalid integer power")
    result = 1
    factor = base
    remaining = exponent
    while remaining > 0:
        if remaining & 1:
            result = result * factor
        remaining = remaining // 2
        if remaining > 0:
            factor = factor * factor
    return result


def pell_norm(d, x, y):
    return x * x - d * y * y


def bhaskara_compose(d, x1, y1, x2, y2):
    return (x1 * x2 + d * y1 * y2, x1 * y2 + y1 * x2)


def chakravala_lhs(d, a, b, m):
    left = a * m + d * b
    right = a + b * m
    return left * left - d * right * right


def chakravala_rhs(d, a, b, m):
    return (a * a - d * b * b) * (m * m - d)


def madhava_r1_lhs(n):
    return (n - 1) * (2 * n - 1) + n * (2 * n - 1) - 4 * n * (n - 1)


def madhava_r2_lhs(n):
    return (
        n * (4 * (n - 1) * (n - 1) + 1) * (2 * n - 1)
        + (n - 1) * (4 * n * n + 1) * (2 * n - 1)
        - (4 * n * n + 1) * (4 * (n - 1) * (n - 1) + 1)
    )


def madhava_r3_lhs(n):
    return (
        (n * n + 1)
        * (4 * (n - 1) * (n - 1) * (n - 1) + 5 * (n - 1))
        * (2 * n - 1)
        + ((n - 1) * (n - 1) + 1) * (4 * n * n * n + 5 * n) * (2 * n - 1)
        - (4 * n * n * n + 5 * n)
        * (4 * (n - 1) * (n - 1) * (n - 1) + 5 * (n - 1))
    )


def dayan_value(m1, m2, u, v, r1, r2):
    return r1 * v * m2 + r2 * u * m1


def smooth5(a, b, c):
    return int_pow(2, a) * int_pow(3, b) * int_pow(5, c)


def smooth_cofactor(a, b, c, k):
    return (
        int_pow(2, 2 * k - a)
        * int_pow(3, k - b)
        * int_pow(5, k - c)
    )


def greedy_denominator(p, q):
    return (q + p - 1) // p


def check_pell_fundamental(ledger, norm_fn=pell_norm):
    ledger.require(norm_fn(61, 1766319049, 226153980) == 1, "Pell 61 witness")
    ledger.require(norm_fn(61, 1766319049, -226153980) == 1, "Pell conjugate")


def check_composition_law(ledger, compose_fn=bhaskara_compose):
    d, x1, y1, x2, y2 = 5, 2, 1, 3, -1
    x, y = compose_fn(d, x1, y1, x2, y2)
    ledger.require(
        pell_norm(d, x, y) == pell_norm(d, x1, y1) * pell_norm(d, x2, y2),
        "composition norm",
    )


def check_chakravala_identity(ledger, rhs_fn=chakravala_rhs):
    ledger.require(
        chakravala_lhs(61, 8, 1, 7) == rhs_fn(61, 8, 1, 7),
        "Chakravala identity",
    )


def check_madhava_r1(ledger, lhs_fn=madhava_r1_lhs):
    ledger.require(lhs_fn(7) == 1, "Madhava R1")


def check_madhava_r2(ledger, lhs_fn=madhava_r2_lhs):
    ledger.require(lhs_fn(7) == -4, "Madhava R2")


def check_dayan_reconstruction(ledger, value_fn=dayan_value):
    m1, m2, u, v, r1, r2 = 3, 5, 2, -1, 2, 3
    value = value_fn(m1, m2, u, v, r1, r2)
    ledger.require(u * m1 + v * m2 == 1, "Dayan Bezout")
    ledger.require((value - r1) % m1 == 0, "Dayan first residue")
    ledger.require((value - r2) % m2 == 0, "Dayan second residue")


def check_dayan_uniqueness(ledger, modulus_fn):
    m1, m2, x, y = 3, 5, 23, 8
    ledger.require((x - y) % m1 == 0, "Dayan unique first modulus")
    ledger.require((x - y) % m2 == 0, "Dayan unique second modulus")
    ledger.require((x - y) % modulus_fn(m1, m2) == 0, "Dayan unique product")


def check_smooth_closure(ledger, smooth_fn=smooth5):
    a1, b1, c1, a2, b2, c2 = 2, 1, 0, 1, 2, 3
    ledger.require(
        smooth_fn(a1, b1, c1) * smooth_fn(a2, b2, c2)
        == smooth_fn(a1 + a2, b1 + b2, c1 + c2),
        "smooth closure",
    )


def check_smooth_witness(ledger, smooth_fn=smooth5):
    ledger.require(smooth_fn(1, 0, 0) == 2, "smooth factor two")
    ledger.require(smooth_fn(0, 1, 0) == 3, "smooth factor three")
    ledger.require(smooth_fn(0, 0, 1) == 5, "smooth factor five")


def check_smooth_cofactor(ledger, cofactor_fn=smooth_cofactor):
    a, b, c, k = 2, 1, 1, 2
    ledger.require(
        smooth5(a, b, c) * cofactor_fn(a, b, c, k) == int_pow(60, k),
        "smooth cofactor",
    )


def check_power_residues(ledger, base, prime, allowed):
    for k in range(16):
        ledger.require(int_pow(base, k) % prime in allowed, "power residue cycle")


def check_irregular_prime(ledger, prime):
    for k in range(16):
        ledger.require(int_pow(60, k) % prime != 0, "irregular prime obstruction")


def check_egyptian_step(
    ledger, denominator_fn=greedy_denominator, remainder_delta=0
):
    p, q = 4, 5
    r = denominator_fn(p, q)
    remainder = p * r - q + remainder_delta
    next_q = q * r
    ledger.require(r >= 2, "Egyptian denominator bound")
    ledger.require(q <= p * r, "Egyptian ceiling lower bound")
    ledger.require(p * r < q + p, "Egyptian ceiling upper bound")
    ledger.require(0 <= remainder < p, "Egyptian remainder decrease")
    ledger.require(remainder < next_q, "Egyptian proper remainder")
    ledger.require(p * r == q + remainder, "Egyptian cleared denominator")
    ledger.require(
        Fraction(p, q) == Fraction(1, r) + Fraction(remainder, next_q),
        "Egyptian value preserved",
    )


def check_rhind_split(ledger, second_fn):
    k = 2
    first = k + 1
    second = second_fn(k)
    ledger.require(first != second, "Rhind distinct denominators")
    ledger.require(
        Fraction(2, 2 * k + 1) == Fraction(1, first) + Fraction(1, second),
        "Rhind fraction split",
    )


def theorem_names(source):
    return THEOREM_RE.findall(source)


def audit_theorem_inventory(ledger, source):
    names = theorem_names(source)
    ledger.require(len(names) == EXPECTED_THEOREMS, "theorem count")
    ledger.require(len(set(names)) == len(names), "unique theorem names")


def audit_check_coverage(ledger, source, check_source):
    names = theorem_names(source)
    printed = PRINT_RE.findall(check_source)
    ledger.require(len(printed) == len(names), "axiom print count")
    ledger.require(set(printed) == set(names), "axiom print coverage")
    ledger.require(len(set(printed)) == len(printed), "unique axiom prints")


def audit_forbidden_tokens(ledger, source):
    ledger.require(len(FORBIDDEN.findall(source)) == 0, "forbidden Lean token")


def audit_python_source(ledger, source):
    tree = ast.parse(source, filename="verify_historical_chakravala_dayan_nikkassu.py")
    counts = {
        "bare_asserts": 0,
        "division_nodes": 0,
        "float_literals": 0,
        "power_nodes": 0,
        "unsafe_calls": 0,
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            counts["bare_asserts"] = counts["bare_asserts"] + 1
        elif isinstance(node, ast.Div):
            counts["division_nodes"] = counts["division_nodes"] + 1
        elif isinstance(node, ast.Pow):
            counts["power_nodes"] = counts["power_nodes"] + 1
        elif isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            counts["float_literals"] = counts["float_literals"] + 1
        elif (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id in ("float", "complex", "pow", "eval", "exec")
        ):
            counts["unsafe_calls"] = counts["unsafe_calls"] + 1
    for label, count in counts.items():
        ledger.require(count == 0, "Python hygiene " + label)
    return counts


def unit_chakravala(ledger):
    for d in (-3, 0, 2, 5, 61):
        for x1 in range(-2, 3):
            for y1 in range(-2, 3):
                for x2 in range(-2, 3):
                    for y2 in range(-2, 3):
                        x, y = bhaskara_compose(d, x1, y1, x2, y2)
                        ledger.require(
                            pell_norm(d, x, y)
                            == pell_norm(d, x1, y1) * pell_norm(d, x2, y2),
                            "Pell multiplicativity",
                        )
                        ledger.require(
                            bhaskara_compose(d, x1, y1, x2, y2)
                            == bhaskara_compose(d, x2, y2, x1, y1),
                            "composition commutativity",
                        )
                        ledger.require(
                            chakravala_lhs(d, x1, y1, x2)
                            == chakravala_rhs(d, x1, y1, x2),
                            "Chakravala step",
                        )
    check_pell_fundamental(ledger)
    check_composition_law(ledger)
    check_chakravala_identity(ledger)
    x, y = bhaskara_compose(61, 1766319049, 226153980, 1766319049, 226153980)
    ledger.require(pell_norm(61, x, y) == 1, "Pell 61 square")
    ledger.require(8 * 8 - 61 == 3, "Chakravala 61 norm")
    ledger.require(8 + 7 == 3 * 5, "Chakravala 61 divisibility witness")
    ledger.require((7 * 7 - 61) % 3 == 0, "Chakravala 61 quotient")


def unit_madhava(ledger):
    for n in range(-12, 13):
        ledger.require(madhava_r1_lhs(n) == 1, "Madhava R1 grid")
        ledger.require(madhava_r2_lhs(n) == -4, "Madhava R2 grid")
        ledger.require(madhava_r3_lhs(n) == 9, "Madhava R3 grid")
        ledger.require(0 < 4 * n * n + 1, "Madhava R2 denominator")
        ledger.require(
            4 * n * n * n + 5 * n == n * (4 * n * n + 5),
            "Madhava R3 factor",
        )
        if n >= 2:
            ledger.require(0 < 4 * n * (n - 1) * (2 * n - 1), "Madhava R1 denominator")
    for a in range(-4, 5):
        for b in range(-4, 5):
            if b <= a:
                ledger.require(-a + b <= 0, "alternating even step")
                ledger.require(0 <= a - b, "alternating odd step")
                ledger.require(7 - a + b <= 7, "alternating decrease")
                ledger.require(7 <= 7 + a - b, "alternating increase")
    check_madhava_r1(ledger)
    check_madhava_r2(ledger)


def unit_dayan(ledger):
    pairs = ((3, 5, 2, -1), (3, 7, -2, 1), (5, 7, 3, -2), (4, 9, -2, 1))
    for m1, m2, u, v in pairs:
        ledger.require(u * m1 + v * m2 == 1, "Dayan pair Bezout")
        for r1 in range(m1):
            for r2 in range(m2):
                value = dayan_value(m1, m2, u, v, r1, r2)
                ledger.require((value - r1) % m1 == 0, "Dayan reconstruction m1")
                ledger.require((value - r2) % m2 == 0, "Dayan reconstruction m2")
                for t in (-2, 3):
                    shifted_u = u + t * m2
                    shifted_v = v - t * m1
                    shifted = dayan_value(m1, m2, shifted_u, shifted_v, r1, r2)
                    ledger.require(
                        shifted_u * m1 + shifted_v * m2 == 1,
                        "Dayan shifted Bezout",
                    )
                    ledger.require(
                        (value - shifted) % (m1 * m2) == 0,
                        "Dayan shift invariance",
                    )
        value = dayan_value(m1, m2, u, v, 1 % m1, 1 % m2)
        other = value + 7 * m1 * m2
        ledger.require((value - other) % (m1 * m2) == 0, "Dayan uniqueness")
    ledger.require(23 % 3 == 2 and 23 % 5 == 3 and 23 % 7 == 2, "Sunzi 23")
    u = 2 * -2 * 3 + 2 * 1 * 7 + -1 * -2 * 5
    v = -1 * 1
    ledger.require(u * 3 + v * (5 * 7) == 1, "Dayan three modulus Bezout")
    check_dayan_reconstruction(ledger)
    check_dayan_uniqueness(ledger, lambda m1, m2: m1 * m2)


def unit_nikkassu(ledger):
    for a in range(4):
        for b in range(4):
            for c in range(4):
                value = smooth5(a, b, c)
                ledger.require(value > 0, "smooth positive")
                k = max(max((a + 1) // 2, b), c)
                ledger.require(int_pow(60, k) % value == 0, "smooth divides sixty power")
                larger_k = k + 1
                ledger.require(
                    value * smooth_cofactor(a, b, c, larger_k)
                    == int_pow(60, larger_k),
                    "smooth exact cofactor",
                )
                for a2 in range(3):
                    for b2 in range(3):
                        for c2 in range(3):
                            ledger.require(
                                value * smooth5(a2, b2, c2)
                                == smooth5(a + a2, b + b2, c + c2),
                                "smooth multiplication",
                            )
    for k in range(9):
        ledger.require(
            int_pow(60, k)
            == int_pow(2, 2 * k) * int_pow(3, k) * int_pow(5, k),
            "sixty power factor",
        )
    check_power_residues(ledger, 4, 7, (1, 2, 4))
    check_power_residues(ledger, 8, 13, (1, 8, 12, 5))
    check_power_residues(ledger, 5, 11, (1, 5, 3, 4, 9))
    check_irregular_prime(ledger, 7)
    check_irregular_prime(ledger, 13)
    check_irregular_prime(ledger, 11)
    check_smooth_closure(ledger)
    check_smooth_witness(ledger)
    check_smooth_cofactor(ledger)


def unit_egyptian(ledger):
    for p in range(1, 10):
        for q in range(p + 1, 13):
            r = greedy_denominator(p, q)
            remainder = p * r - q
            next_q = q * r
            ledger.require(r >= 2, "Egyptian r bound grid")
            ledger.require(q <= p * r < q + p, "Egyptian ceiling grid")
            ledger.require(0 <= remainder < p, "Egyptian decrease grid")
            ledger.require(remainder < next_q, "Egyptian proper grid")
            ledger.require(p * r == q + remainder, "Egyptian cleared grid")
            ledger.require(
                Fraction(p, q) == Fraction(1, r) + Fraction(remainder, next_q),
                "Egyptian value grid",
            )
    p, q = 4, 5
    original = Fraction(p, q)
    denominators = []
    total = Fraction(0, 1)
    while p != 0:
        r = greedy_denominator(p, q)
        denominators.append(r)
        total = total + Fraction(1, r)
        p, q = p * r - q, q * r
        ledger.require(len(denominators) <= 8, "Egyptian termination bound")
    ledger.require(denominators == [2, 4, 20], "Egyptian 4/5 denominators")
    ledger.require(total == original, "Egyptian 4/5 sum")
    for k in range(1, 21):
        first = k + 1
        second = (k + 1) * (2 * k + 1)
        ledger.require(2 * (k + 1) == (2 * k + 1) + 1, "Rhind cleared split")
        ledger.require(first != second, "Rhind distinct grid")
        ledger.require(
            Fraction(2, 2 * k + 1) == Fraction(1, first) + Fraction(1, second),
            "Rhind split grid",
        )
    check_egyptian_step(ledger)
    check_rhind_split(ledger, lambda k: (k + 1) * (2 * k + 1))


def expect_reject(ledger, name, callback):
    try:
        callback()
    except Failure:
        ledger.require(True, name)
        return
    raise Failure("mutation survived " + name)


def run_mutation_traps(ledger, source, check_source):
    names = []

    def trap(name, callback):
        expect_reject(ledger, name, callback)
        names.append(name)

    trap(
        "pell_sign",
        lambda: check_pell_fundamental(ledger, lambda d, x, y: x * x + d * y * y),
    )
    trap(
        "composition_cross_term",
        lambda: check_composition_law(
            ledger,
            lambda d, x1, y1, x2, y2: (
                x1 * x2 + d * y1 * y2,
                x1 * y2 - y1 * x2,
            ),
        ),
    )
    trap(
        "chakravala_rhs",
        lambda: check_chakravala_identity(
            ledger, lambda d, a, b, m: chakravala_rhs(d, a, b, m) + 1
        ),
    )
    trap("madhava_r1_constant", lambda: check_madhava_r1(ledger, lambda n: madhava_r1_lhs(n) + 1))
    trap("madhava_r2_constant", lambda: check_madhava_r2(ledger, lambda n: madhava_r2_lhs(n) + 4))
    trap(
        "dayan_reconstruction_value",
        lambda: check_dayan_reconstruction(ledger, lambda m1, m2, u, v, r1, r2: 0),
    )
    trap(
        "dayan_unique_sum",
        lambda: check_dayan_uniqueness(ledger, lambda m1, m2: m1 + m2),
    )
    trap(
        "smooth_closure_offset",
        lambda: check_smooth_closure(ledger, lambda a, b, c: smooth5(a, b, c) + 1),
    )
    trap(
        "smooth_wrong_base",
        lambda: check_smooth_witness(
            ledger,
            lambda a, b, c: int_pow(2, a) * int_pow(3, b) * int_pow(7, c),
        ),
    )
    trap("smooth_cofactor_missing", lambda: check_smooth_cofactor(ledger, lambda a, b, c, k: 1))
    trap("power_residue_missing", lambda: check_power_residues(ledger, 4, 7, (1, 2, 3)))
    trap("irregular_prime_wrong", lambda: check_irregular_prime(ledger, 5))
    trap(
        "egyptian_floor_denominator",
        lambda: check_egyptian_step(ledger, lambda p, q: q // p),
    )
    trap("egyptian_remainder_offset", lambda: check_egyptian_step(ledger, greedy_denominator, 1))
    trap(
        "rhind_second_denominator",
        lambda: check_rhind_split(ledger, lambda k: (k + 1) * (2 * k + 1) + 1),
    )
    trap(
        "theorem_count",
        lambda: audit_theorem_inventory(
            ledger, source.replace("theorem pellNorm_mul", "theorem_mutant pellNorm_mul", 1)
        ),
    )
    trap(
        "axiom_coverage",
        lambda: audit_check_coverage(
            ledger,
            source,
            "\n".join(
                line
                for line in check_source.splitlines()
                if "alternating_bracket_step" not in line
            ),
        ),
    )
    trap(
        "forbidden_token",
        lambda: audit_forbidden_tokens(ledger, source + "\nset_option maxHeartbeats 1\n"),
    )
    return names


def canonical_bytes(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def main():
    try:
        static = Ledger()
        source = CORE_PATH.read_text(encoding="utf-8")
        check_source = CHECK_PATH.read_text(encoding="utf-8")
        toolchain = TOOLCHAIN_PATH.read_text(encoding="utf-8").strip()
        static.require(toolchain == EXPECTED_TOOLCHAIN, "toolchain")
        static.require(
            re.findall(r"^import\s+([A-Za-z0-9_.]+)", source, re.MULTILINE) == ["Init"],
            "Init only import",
        )
        audit_forbidden_tokens(static, source)
        audit_theorem_inventory(static, source)
        audit_check_coverage(static, source, check_source)
        static.require(len(list(HERE.rglob("*.olean"))) == 0, "no Lean build artifacts")
        python_audit = audit_python_source(
            static, Path(__file__).read_text(encoding="utf-8")
        )

        unit_functions = (
            ("chakravala", unit_chakravala),
            ("madhava", unit_madhava),
            ("dayan", unit_dayan),
            ("nikkassu", unit_nikkassu),
            ("egyptian", unit_egyptian),
        )
        units = {}
        total_checks = static.checks
        for name, function in unit_functions:
            ledger = Ledger()
            function(ledger)
            units[name] = {"checks": ledger.checks, "status": "ok"}
            total_checks = total_checks + ledger.checks

        mutation_ledger = Ledger()
        trap_names = run_mutation_traps(mutation_ledger, source, check_source)
        total_checks = total_checks + mutation_ledger.checks
        body = {
            "schema": "historical-operators-exact-verifier.v1",
            "status": "ok",
            "lean_toolchain": EXPECTED_TOOLCHAIN,
            "theorem_count": EXPECTED_THEOREMS,
            "axiom_coverage": EXPECTED_THEOREMS,
            "units": units,
            "mutation_traps": {
                "passed": len(trap_names),
                "total": 18,
                "names": trap_names,
            },
            "python_audit": python_audit,
            "checks": total_checks,
        }
        body["payload_sha256"] = hashlib.sha256(canonical_bytes(body)).hexdigest()
        sys.stdout.write(json.dumps(body, sort_keys=True, separators=(",", ":")) + "\n")
        return 0
    except Failure as exc:
        sys.stderr.write("FAIL " + str(exc) + "\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
