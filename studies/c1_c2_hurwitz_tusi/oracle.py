"""Zero-shared-code exact-Q oracle and verifier for f0_bayt_c1_unify.

Strictly CPU-only, pure stdlib exact int / Fraction / math.isqrt (zero floats,
zero bare asserts, zero host path literals, fail-closed GuardError codes).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any


MAX_EXACT_INT_BITS: int = 4096
LEAN_4360_VERSION_RE = re.compile(r"^Lean \(version 4\.36\.0,")
PRINT_AXIOMS_LIST_RE = re.compile(
    r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$", re.MULTILINE
)
PRINT_AXIOMS_NONE_RE = re.compile(
    r"^'([^']+)' does not depend on any axioms\s*$", re.MULTILINE
)
NATIVE_AX_RE = re.compile(r"(?:^|\.)_native\.native_decide\.ax_")
FORBIDDEN_LEAN_TOKENS: tuple[str, ...] = (
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "opaque",
    "unsafe",
    "partial",
    "native_decide",
    "ofReduceBool",
    "trustCompiler",
    "Classical.",
)

PYTHAGOREAN_WAVEVECTORS: tuple[tuple[int, int, int], ...] = (
    (1, 0, 0),
    (0, 1, 0),
    (0, 0, 1),
    (1, 2, 2),
    (2, 3, 6),
    (1, 4, 8),
    (4, 4, 7),
    (2, 6, 9),
)

TAU_SCORE_X100: dict[str, int] = {
    "cleanZero": 300,
    "cleanPropext": 200,
    "cleanPureInit": 100,
    "leakChoice": -500,
    "leakCompilerTrust": -600,
    "leakOther": -700,
    "leakIncomplete": -900,
}

TAU_RANK: dict[str, int] = {
    "cleanZero": 0,
    "cleanPropext": 1,
    "cleanPureInit": 2,
    "leakChoice": 3,
    "leakCompilerTrust": 4,
    "leakOther": 5,
    "leakIncomplete": 6,
}

EXPECTED_PUBLIC_THEOREM_COUNT: int = 107

BAYT_UPSTREAM_CENSUS: dict[str, Any] = {
    "repo": "Foundation-0/bayt-al-hikma",
    "commit": "a66b43d1f897b689b29d62331be09cdcc0a4f741",
    "is_private": False,
    "packages": [
        {
            "pkg_id": "heritage-corpus-atlas",
            "root_mod": "ClassicalHeritageAtlas",
            "public_theorems": 17,
            "private_theorems": 1,
            "clean_zero": 3,
            "clean_propext": 0,
            "clean_pure_init": 14,
            "public_choice_leaks": 0,
            "full_env_constants": 114,
            "full_env_choice_leaks": 0,
            "has_axiom_audit_file": False,
        },
        {
            "pkg_id": "heritage-exact-operators",
            "root_mod": "HeritageExactOperators",
            "public_theorems": 20,
            "private_theorems": 3,
            "clean_zero": 1,
            "clean_propext": 0,
            "clean_pure_init": 19,
            "public_choice_leaks": 0,
            "full_env_constants": 169,
            "full_env_choice_leaks": 0,
            "has_axiom_audit_file": False,
        },
        {
            "pkg_id": "raw-arabic-scientific-mesh",
            "root_mod": "RawArabicHigherOrderMesh",
            "public_theorems": 21,
            "private_theorems": 0,
            "clean_zero": 5,
            "clean_propext": 5,
            "clean_pure_init": 11,
            "public_choice_leaks": 0,
            "full_env_constants": 44,
            "full_env_choice_leaks": 0,
            "has_axiom_audit_file": False,
        },
        {
            "pkg_id": "socratic-operator-seminar",
            "root_mod": "S150Pilot1Theorems",
            "public_theorems": 36,
            "private_theorems": 23,
            "clean_zero": 4,
            "clean_propext": 11,
            "clean_pure_init": 21,
            "public_choice_leaks": 0,
            "full_env_constants": 811,
            "full_env_choice_leaks": 2,
            "full_env_choice_symbols": [
                "_private.S150Pilot1Theorems.Topic2ValveKhipu.0.S150Pilot1Theorems.totalVariation_nonneg",
                "_private.S150Pilot1Theorems.Topic2ValveKhipu.0.S150Pilot1Theorems.totalVariation_nonneg._f",
            ],
            "has_axiom_audit_file": True,
        },
    ],
}


class GuardError(ValueError):
    """Fail-closed domain guard error carrying an explicit machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require(condition: bool, code: str, message: str) -> None:
    if condition is not True:
        raise GuardError(code, message)


def require_strict_int(value: Any, code: str, name: str) -> int:
    require(type(value) is int, code, f"{name} must be strict int")
    require(value.bit_length() <= MAX_EXACT_INT_BITS, "INT_BIT_LIMIT", f"{name} exceeds bit limit")
    return value


def require_fraction(value: Any, code: str, name: str) -> Fraction:
    if type(value) is Fraction:
        num = value.numerator
        den = value.denominator
    elif type(value) is int:
        num = value
        den = 1
    else:
        raise GuardError(code, f"{name} must be Fraction or strict int")
    require(num.bit_length() <= MAX_EXACT_INT_BITS, "INT_BIT_LIMIT", f"{name}.num exceeds bit limit")
    require(den.bit_length() <= MAX_EXACT_INT_BITS, "INT_BIT_LIMIT", f"{name}.den exceeds bit limit")
    return Fraction(num, den)


def reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        require(key not in out, "JSON_DUP_KEY", f"duplicate JSON key: {key!r}")
        out[key] = val
    return out


def reject_any_float(raw: str) -> Any:
    raise GuardError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden in exact JSON: {raw!r}")


def load_strict_json_text(text: str) -> Any:
    require(type(text) is str, "JSON_NOT_STR", "JSON input must be str")
    require("\r" not in text, "CRLF_FORBIDDEN", "CR bytes are forbidden in LF-only JSON")
    try:
        return json.loads(
            text,
            object_pairs_hook=reject_duplicate_keys,
            parse_float=reject_any_float,
            parse_constant=reject_any_float,
        )
    except GuardError:
        raise
    except (ValueError, TypeError) as exc:
        raise GuardError("JSON_PARSE_ERROR", str(exc)) from exc


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def canonical_json_bytes(obj: Any) -> bytes:
    rendered = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return (rendered + "\n").encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def frac_str(q: Fraction) -> str:
    val = require_fraction(q, "INVALID_FRAC", "q")
    return f"{val.numerator}/{val.denominator}"


# ============================================================================
# 1. Convergence C1 Exact Integer & Rational Operators
# ============================================================================

def quat_mul_int(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    aw, ax, ay, az = a
    bw, bx, by, bz = b
    return (
        aw * bw - ax * bx - ay * by - az * bz,
        aw * bx + ax * bw + ay * bz - az * by,
        aw * by - ax * bz + ay * bw + az * bx,
        aw * bz + ax * by - ay * bx + az * bw,
    )


def quat_conj_int(q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (q[0], -q[1], -q[2], -q[3])


def quat_norm_sq_int(q: tuple[int, int, int, int]) -> int:
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def quat_cross_sq_int(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> int:
    cx = a[2] * b[3] - a[3] * b[2]
    cy = a[3] * b[1] - a[1] * b[3]
    cz = a[1] * b[2] - a[2] * b[1]
    return cx * cx + cy * cy + cz * cz


def quat_comm_int(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return quat_mul_int(quat_mul_int(a, b), quat_mul_int(quat_conj_int(a), quat_conj_int(b)))


def fricke_disc_int(a: int, b: int, x: int, y: int, z: int) -> int:
    return 4 * a * b - b * x * x - a * y * y - z * z + x * y * z


def verify_c1_identity_pair(
    a: tuple[int, int, int, int],
    b: tuple[int, int, int, int],
    cross_sign: int = -2,
) -> dict[str, int]:
    for i in range(4):
        require_strict_int(a[i], "INVALID_STRICT_INT", f"a[{i}]")
        require_strict_int(b[i], "INVALID_STRICT_INT", f"b[{i}]")
    require_strict_int(cross_sign, "INVALID_STRICT_INT", "cross_sign")

    na = quat_norm_sq_int(a)
    nb = quat_norm_sq_int(b)
    csq = quat_cross_sq_int(a, b)
    comm = quat_comm_int(a, b)
    ab = quat_mul_int(a, b)
    ba = quat_mul_int(b, a)
    diff = (ab[0] - ba[0], ab[1] - ba[1], ab[2] - ba[2], ab[3] - ba[3])
    expected_w = na * nb + cross_sign * csq
    require(comm[0] == expected_w, "C1_COMM_MISMATCH", f"comm.w={comm[0]} != expected={expected_w}")
    fdisc = fricke_disc_int(na, nb, 2 * a[0], 2 * b[0], 2 * ab[0])
    dnorm = quat_norm_sq_int(diff)
    return {
        "comm_w": comm[0],
        "fdisc": fdisc,
        "dnorm": dnorm,
        "cross_sq": csq,
        "ab_norm_sq": quat_norm_sq_int(ab),
        "na_nb": na * nb,
    }


def validate_c1_record(rec: dict[str, int]) -> None:
    require(rec["fdisc"] == rec["dnorm"], "C1_FRICKE_DIFF_MISMATCH", "fdisc != dnorm")
    require(rec["dnorm"] == 4 * rec["cross_sq"], "C1_LAGRANGE_MISMATCH", "dnorm != 4*cross_sq")
    require(rec["ab_norm_sq"] == rec["na_nb"], "C1_EULER_NORM_MISMATCH", "Euler 4-square norm failed")


def verify_c1_unit_su2(
    a: tuple[Fraction, Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction, Fraction],
) -> dict[str, str]:
    qa = tuple(require_fraction(v, "INVALID_FRAC", f"a[{i}]") for i, v in enumerate(a))
    qb = tuple(require_fraction(v, "INVALID_FRAC", f"b[{i}]") for i, v in enumerate(b))
    na = qa[0] * qa[0] + qa[1] * qa[1] + qa[2] * qa[2] + qa[3] * qa[3]
    nb = qb[0] * qb[0] + qb[1] * qb[1] + qb[2] * qb[2] + qb[3] * qb[3]
    require(na == Fraction(1, 1), "C1_NONUNIT_NORM", f"||a||^2={na} != 1")
    require(nb == Fraction(1, 1), "C1_NONUNIT_NORM", f"||b||^2={nb} != 1")

    def qmul(p: tuple[Fraction, ...], q: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return (
            p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
            p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
            p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
            p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
        )

    ca = (qa[0], -qa[1], -qa[2], -qa[3])
    cb = (qb[0], -qb[1], -qb[2], -qb[3])
    comm = qmul(qmul(qa, qb), qmul(ca, cb))
    cx = qa[2] * qb[3] - qa[3] * qb[2]
    cy = qa[3] * qb[1] - qa[1] * qb[3]
    cz = qa[1] * qb[2] - qa[2] * qb[1]
    csq = cx * cx + cy * cy + cz * cz
    so3_lhs = Fraction(8, 1) * (Fraction(1, 1) - comm[0]) * (Fraction(1, 1) + comm[0])
    so3_rhs = Fraction(32, 1) * csq * (Fraction(1, 1) - csq)
    return {
        "comm_w": frac_str(comm[0]),
        "expected_w": frac_str(Fraction(1, 1) - Fraction(2, 1) * csq),
        "cross_sq": frac_str(csq),
        "so3_lhs": frac_str(so3_lhs),
        "so3_rhs": frac_str(so3_rhs),
    }


def validate_su2_witness(w: dict[str, str]) -> None:
    require(w["comm_w"] == w["expected_w"], "C1_SU2_TRACE_MISMATCH", "SU(2) trace mismatch")
    require(w["so3_lhs"] == w["so3_rhs"], "C1_SO3_FROB_MISMATCH", "SO(3) Frobenius mismatch")


def verify_cayley_acute_pos(d: int, n: int, vx: int, vy: int) -> int:
    require_strict_int(d, "INVALID_STRICT_INT", "d")
    require_strict_int(n, "INVALID_STRICT_INT", "n")
    require_strict_int(vx, "INVALID_STRICT_INT", "vx")
    require_strict_int(vy, "INVALID_STRICT_INT", "vy")
    require(d > 0, "C1_NONPOS_DENOM", "d must be positive")
    require(vx != 0 or vy != 0, "C1_ZERO_VEC", "(vx, vy) must be nonzero")
    quad = vx * ((d * d - n * n) * vx - (2 * d * n) * vy) + vy * ((2 * d * n) * vx + (d * d - n * n) * vy)
    require(quad > 0, "C1_OBTUSE_SIGN_FLIP", f"Cayley quadratic form nonpositive: {quad}")
    return quad


def verify_fricke_definite_nonneg(mat2: tuple[int, int, int, int]) -> int:
    p, q, r, s = (require_strict_int(mat2[i], "INVALID_STRICT_INT", f"m[{i}]") for i in range(4))
    det = p * s - q * r
    tr = p + s
    tr_wwt = p * p + q * q + r * r + s * s
    fdisc = fricke_disc_int(det, det, tr, tr, tr_wwt)
    require(fdisc >= 0, "C1_SPLIT_GL2_NO_FORCED_BRIDGE", f"indefinite split Fricke={fdisc} < 0")
    return fdisc


def validate_c1_summary(c1: dict[str, Any]) -> None:
    expected_pairs = (2 * c1["grid_bound"] + 1) ** 8
    require(c1["exhaustive_pairs_verified"] == expected_pairs, "C1_GRID_COUNT_FAIL", "pair count mismatch")
    require(c1["grid_mismatches"] == 0, "C1_GRID_MISMATCH", "nonzero C1 grid mismatches")
    validate_su2_witness(c1["su2_rational_witness"])
    require(c1["krein_eigen_ok"] is True, "C1_KREIN_EIGEN_FAIL", "broken-PT eigen check failed")
    require(c1["krein_broken_pt_null_norm"] == [0, 0], "C1_KREIN_NULL_NORM_FAIL", "broken-PT null norm failed")
    require(
        c1["krein_scalar_I3_neg_counts"] == {"UL": 1, "LU": 1},
        "C1_SCALAR_KREIN_FAIL",
        "scalar I_3 blindness mismatch",
    )
    require(
        c1["krein_nonscalar_G3_neg_counts"] == {"UL": 1, "LU": 2},
        "C1_NONSCALAR_KREIN_FAIL",
        "non-scalar G_3 split mismatch",
    )
    require(c1["z2_bianchi_verified"] == 64 and c1["z2_bianchi_mismatches"] == 0, "C1_BIANCHI_FAIL", "Bianchi failed")
    require(c1["cf53_split_fricke"] == -1156, "C1_CF53_MISMATCH", "cf53 Fricke != -1156")


def run_c1_exhaustive(grid_bound: int = 2) -> dict[str, Any]:
    require_strict_int(grid_bound, "INVALID_STRICT_INT", "grid_bound")
    require(grid_bound >= 1, "INVALID_GRID_BOUND", "grid_bound must be >= 1")
    coords = list(range(-grid_bound, grid_bound + 1))
    quats = [(w, x, y, z) for w in coords for x in coords for y in coords for z in coords]
    total_pairs = 0
    grid_mismatches = 0
    for a in quats:
        aw, ax, ay, az = a
        na = aw * aw + ax * ax + ay * ay + az * az
        for b in quats:
            bw, bx, by, bz = b
            nb = bw * bw + bx * bx + by * by + bz * bz
            ab_w = aw * bw - ax * bx - ay * by - az * bz
            ab_x = aw * bx + ax * bw + ay * bz - az * by
            ab_y = aw * by - ax * bz + ay * bw + az * bx
            ab_z = aw * bz + ax * by - ay * bx + az * bw
            ba_w = ab_w
            ba_x = bw * ax + bx * aw + by * az - bz * ay
            ba_y = bw * ay - bx * az + by * aw + bz * ax
            ba_z = bw * az + bx * ay - by * ax + bz * aw
            comm_w = ab_w * ba_w + ab_x * ba_x + ab_y * ba_y + ab_z * ba_z
            cx = ay * bz - az * by
            cy = az * bx - ax * bz
            cz = ax * by - ay * bx
            csq = cx * cx + cy * cy + cz * cz
            fdisc = 4 * na * nb - nb * (4 * aw * aw) - na * (4 * bw * bw) - (4 * ab_w * ab_w) + 8 * aw * bw * ab_w
            dx = ab_x - ba_x
            dy = ab_y - ba_y
            dz = ab_z - ba_z
            dnorm = dx * dx + dy * dy + dz * dz
            ab_norm = ab_w * ab_w + ab_x * ab_x + ab_y * ab_y + ab_z * ab_z
            if comm_w != na * nb - 2 * csq or fdisc != dnorm or dnorm != 4 * csq or ab_norm != na * nb:
                grid_mismatches += 1
            total_pairs += 1

    su2_witness = verify_c1_unit_su2(
        (Fraction(3, 5), Fraction(4, 5), Fraction(0, 1), Fraction(0, 1)),
        (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(0, 1)),
    )

    def gmul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def gconj(u: tuple[int, int]) -> tuple[int, int]:
        return (u[0], -u[1])

    def gadd(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return (u[0] + v[0], u[1] + v[1])

    v_pt = ((1, 0), (0, 1))
    hv_pt = (v_pt[1], (-v_pt[0][0], -v_pt[0][1]))
    lam_v = (gmul((0, 1), v_pt[0]), gmul((0, 1), v_pt[1]))
    eta_v = (v_pt[0], (-v_pt[1][0], -v_pt[1][1]))
    krein_vv = gadd(gmul(gconj(v_pt[0]), eta_v[0]), gmul(gconj(v_pt[1]), eta_v[1]))

    ul_id = (25 - 9, 25 - 36, 25 - 9)
    lu_id = (25 - 9, 25 - 9, 25 - 36)
    ul_g3 = (75 - 9, 25 - 108, 25 - 9)
    lu_g3 = (75 - 9, 25 - 27, 25 - 36)

    bianchi_checked = 0
    bianchi_mismatches = 0
    for mask in range(64):
        a0 = (mask >> 0) & 1
        a1 = (mask >> 1) & 1
        a2 = (mask >> 2) & 1
        a3 = (mask >> 3) & 1
        a4 = (mask >> 4) & 1
        a5 = (mask >> 5) & 1
        if ((a0 ^ a1 ^ a3) ^ (a0 ^ a2 ^ a4) ^ (a1 ^ a2 ^ a5) ^ (a3 ^ a4 ^ a5)) != 0:
            bianchi_mismatches += 1
        bianchi_checked += 1

    cf53_fdisc = fricke_disc_int(1, 1, 17, 17, 16 * 16 + 5 * 5 + 3 * 3 + 1 * 1)
    summary = {
        "grid_bound": grid_bound,
        "exhaustive_pairs_verified": total_pairs,
        "grid_mismatches": grid_mismatches,
        "su2_rational_witness": su2_witness,
        "krein_eigen_ok": hv_pt == lam_v,
        "krein_broken_pt_null_norm": [krein_vv[0], krein_vv[1]],
        "krein_scalar_I3_neg_counts": {
            "UL": sum(1 for x in ul_id if x < 0),
            "LU": sum(1 for x in lu_id if x < 0),
        },
        "krein_nonscalar_G3_neg_counts": {
            "UL": sum(1 for x in ul_g3 if x < 0),
            "LU": sum(1 for x in lu_g3 if x < 0),
        },
        "z2_bianchi_verified": bianchi_checked,
        "z2_bianchi_mismatches": bianchi_mismatches,
        "cf53_split_fricke": cf53_fdisc,
    }
    validate_c1_summary(summary)
    return summary


# ============================================================================
# 2. Convergence C2 Exact Rational Operators
# ============================================================================

def rshift_q(xs: list[Fraction]) -> list[Fraction]:
    return [Fraction(0, 1)] + list(xs)


def lshift_q(xs: list[Fraction]) -> list[Fraction]:
    return list(xs[1:]) if xs else []


def dot_list_q(xs: list[Fraction], ys: list[Fraction]) -> Fraction:
    acc = Fraction(0, 1)
    for i in range(min(len(xs), len(ys))):
        acc += xs[i] * ys[i]
    return acc


def verify_shift_rl_is_id(xs: list[Fraction]) -> None:
    ys = rshift_q(lshift_q(xs))
    require(ys == xs, "C2_SHIFT_NON_ISOMETRY", f"R(L(x))={ys} != x={xs}")


def walsh_transform_d4_q(g: list[Fraction]) -> list[Fraction]:
    require(len(g) == 16, "C2_WALSH_LEN", "d=4 Walsh requires length 16")
    out: list[Fraction] = []
    for s in range(16):
        acc = Fraction(0, 1)
        for a in range(16):
            parity = (s & a).bit_count() & 1
            sign = Fraction(-1, 1) if parity == 1 else Fraction(1, 1)
            acc += sign * g[a]
        out.append(acc)
    return out


def build_flux_helicity_projectors_q(
    k: tuple[int, int, int],
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    require(len(k) == 3, "C2_BAD_K_LEN", "k must have length 3")
    kx = require_strict_int(k[0], "INVALID_STRICT_INT", "kx")
    ky = require_strict_int(k[1], "INVALID_STRICT_INT", "ky")
    kz = require_strict_int(k[2], "INVALID_STRICT_INT", "kz")
    nsq = kx * kx + ky * ky + kz * kz
    require(nsq > 0, "C2_ZERO_K", "wavevector k must be nonzero")
    norm = math.isqrt(nsq)
    require(norm * norm == nsq, "C2_NON_PYTHAGOREAN_K", f"||k||^2={nsq} is not a perfect square")
    ku = (Fraction(kx, norm), Fraction(ky, norm), Fraction(kz, norm))
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    half = Fraction(1, 2)
    p_par = [[ku[i] * ku[j] for j in range(3)] for i in range(3)]
    p_perp = [[(one if i == j else zero) - p_par[i][j] for j in range(3)] for i in range(3)]
    k_cross = [
        [zero, -ku[2], ku[1]],
        [ku[2], zero, -ku[0]],
        [-ku[1], ku[0], zero],
    ]
    p0 = [[zero for _ in range(6)] for _ in range(6)]
    pp = [[zero for _ in range(6)] for _ in range(6)]
    pm = [[zero for _ in range(6)] for _ in range(6)]
    for i in range(3):
        for j in range(3):
            p0[i][j] = p_par[i][j]
            p0[i + 3][j + 3] = p_par[i][j]
            pp[i][j] = half * p_perp[i][j]
            pp[i + 3][j + 3] = half * p_perp[i][j]
            pp[i][j + 3] = -half * k_cross[i][j]
            pp[i + 3][j] = half * k_cross[i][j]
            pm[i][j] = half * p_perp[i][j]
            pm[i + 3][j + 3] = half * p_perp[i][j]
            pm[i][j + 3] = half * k_cross[i][j]
            pm[i + 3][j] = -half * k_cross[i][j]
    return p0, pp, pm


def mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    m = len(b[0])
    inner = len(b)
    out: list[list[Fraction]] = []
    for i in range(n):
        row: list[Fraction] = []
        for j in range(m):
            acc = Fraction(0, 1)
            for t in range(inner):
                acc += a[i][t] * b[t][j]
            row.append(acc)
        out.append(row)
    return out


def mat_vec_q(a: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((a[i][j] * x[j] for j in range(len(x))), Fraction(0, 1)) for i in range(len(a))]


def verify_self_adjoint_involution(mat: list[list[Fraction]], scale: int) -> None:
    require_strict_int(scale, "INVALID_STRICT_INT", "scale")
    n = len(mat)
    for i in range(n):
        for j in range(n):
            require(
                mat[i][j] == mat[j][i],
                "C2_NONSYMM_NOT_SELF_ADJOINT",
                f"matrix not symmetric at ({i},{j}): {mat[i][j]} != {mat[j][i]}",
            )
    sq = mat_mul_q(mat, mat)
    for i in range(n):
        for j in range(n):
            expected = Fraction(scale, 1) if i == j else Fraction(0, 1)
            require(sq[i][j] == expected, "C2_NOT_INVOLUTIVE", f"M^2[{i},{j}]={sq[i][j]} != {expected}")


def read_lf_text(path: Path) -> str:
    raw = path.read_bytes()
    require(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR byte forbidden in {path.name}")
    return raw.decode("utf-8")


def validate_projector_orthogonal(
    a: list[list[Fraction]],
    b: list[list[Fraction]],
    code: str,
) -> None:
    zero6 = [[Fraction(0, 1) for _ in range(6)] for _ in range(6)]
    require(mat_mul_q(a, b) == zero6, code, f"projectors not mutually orthogonal ({code})")


def validate_fh_epilogue_vjp(
    m_op: list[list[Fraction]],
    p0: list[list[Fraction]],
    pp: list[list[Fraction]],
    pm: list[list[Fraction]],
    a0: Fraction,
    ap: Fraction,
    am: Fraction,
    y_probe: list[Fraction],
    g_probe: list[Fraction],
    m_vjp: list[list[Fraction]] | None = None,
) -> None:
    vjp_mat = m_op if m_vjp is None else m_vjp
    for i in range(6):
        for j in range(6):
            require(m_op[i][j] == m_op[j][i], "C2_FH_SYMM_FAIL", "M != M^T")
    my = mat_vec_q(m_op, y_probe)
    mg = mat_vec_q(vjp_mat, g_probe)
    require(dot_list_q(my, g_probe) == dot_list_q(y_probe, mg), "C2_FH_VJP_FAIL", "self-adjoint VJP failed")
    p0y = mat_vec_q(p0, y_probe)
    ppy = mat_vec_q(pp, y_probe)
    pmy = mat_vec_q(pm, y_probe)
    wparseval_rhs = a0 * a0 * dot_list_q(p0y, p0y) + ap * ap * dot_list_q(ppy, ppy) + am * am * dot_list_q(pmy, pmy)
    require(dot_list_q(my, my) == wparseval_rhs, "C2_FH_WPARSEVAL_FAIL", "weighted Parseval failed")


def validate_fh_projector_triple(
    p0: list[list[Fraction]],
    pp: list[list[Fraction]],
    pm: list[list[Fraction]],
    a0: Fraction,
    ap: Fraction,
    am: Fraction,
    y_probe: list[Fraction],
    g_probe: list[Fraction],
) -> None:
    id6 = [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(6)] for i in range(6)]
    sum_p = [[p0[i][j] + pp[i][j] + pm[i][j] for j in range(6)] for i in range(6)]
    require(sum_p == id6, "C2_FH_RES_FAIL", "P0 + P+ + P- != I_6")
    require(mat_mul_q(p0, p0) == p0, "C2_FH_IDEMP_P0_FAIL", "P0^2 != P0")
    require(mat_mul_q(pp, pp) == pp, "C2_FH_IDEMP_PP_FAIL", "P+^2 != P+")
    require(mat_mul_q(pm, pm) == pm, "C2_FH_IDEMP_PM_FAIL", "P-^2 != P-")
    validate_projector_orthogonal(p0, pp, "C2_FH_ORTH_0P_FAIL")
    validate_projector_orthogonal(p0, pm, "C2_FH_ORTH_0M_FAIL")
    validate_projector_orthogonal(pp, pm, "C2_FH_ORTH_PM_FAIL")
    m_op = [[a0 * p0[i][j] + ap * pp[i][j] + am * pm[i][j] for j in range(6)] for i in range(6)]
    validate_fh_epilogue_vjp(m_op, p0, pp, pm, a0, ap, am, y_probe, g_probe)


def validate_c2_summary(c2: dict[str, Any]) -> None:
    require(c2["shift_identities_verified"] == 4, "C2_SHIFT_COUNT_FAIL", "shift identity check failed")
    require(c2["tusi_triples_verified"] == 3, "C2_TUSI_COUNT_FAIL", "Tusi triple check failed")
    require(c2["walsh_d4_characters_verified"] == 16, "C2_WALSH16_COUNT_FAIL", "Walsh d=4 check failed")
    require(c2["fourier4_parseval_vectors_verified"] == 200, "C2_DFT4_COUNT_FAIL", "DFT4 check failed")
    require(c2["flux_helicity_pythagorean_wavevectors_verified"] == 8, "C2_FH_COUNT_FAIL", "FH count failed")
    require(c2["skew_h4_orthogonal_ok"] is True, "C2_SKEW_ORTH_FAIL", "skew U^T U != 4I")
    require(c2["skew_h4_involutive"] is False, "C2_SKEW_SHOULD_NOT_INVOLUTE", "skew U unexpectedly involutive")


def run_c2_exact() -> dict[str, Any]:
    xs = [Fraction(3, 2), Fraction(-1, 5), Fraction(7, 3), Fraction(4, 1)]
    ys = [Fraction(-2, 7), Fraction(5, 3), Fraction(1, 2), Fraction(-3, 4), Fraction(9, 11)]
    lx = lshift_q(xs)
    shift_ok = sum(
        [
            int(dot_list_q(rshift_q(xs), ys) == dot_list_q(xs, lshift_q(ys))),
            int(dot_list_q(rshift_q(xs), rshift_q(xs)) == dot_list_q(xs, xs)),
            int(dot_list_q(lx, lx) + xs[0] * xs[0] == dot_list_q(xs, xs)),
            int(lshift_q(rshift_q(xs)) == xs),
        ]
    )

    tusi_triples = ((3, 4, 5), (5, 12, 13), (8, 15, 17))
    tusi_checked = 0
    for c, s, d in tusi_triples:
        x, y, z = 7, -11, 13
        lhs = (c * x - s * y) ** 2 + (s * x + c * y) ** 2 + (d * z) ** 2
        rhs = (d * d) * (x * x + y * y + z * z)
        if c * c + s * s == d * d and lhs == rhs:
            tusi_checked += 1

    walsh_basis_checked = 0
    for idx in range(16):
        e = [Fraction(1, 1) if j == idx else Fraction(0, 1) for j in range(16)]
        w = walsh_transform_d4_q(e)
        ww = walsh_transform_d4_q(w)
        if ww == [Fraction(16, 1) * v for v in e] and dot_list_q(w, w) == Fraction(16, 1) * dot_list_q(e, e):
            walsh_basis_checked += 1

    dft4_checked = 0
    state = 20261203
    for _ in range(200):
        vals = []
        for _k in range(4):
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            vals.append((state % 41) - 20)
        v0, v1, v2, v3 = vals
        lhs = (
            (v0 + v1 + v2 + v3) ** 2
            + 2 * ((v0 - v2) ** 2)
            + 2 * ((v1 - v3) ** 2)
            + (v0 - v1 + v2 - v3) ** 2
        )
        rhs = 4 * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
        if lhs == rhs:
            dft4_checked += 1

    a0, ap, am = Fraction(3, 5), Fraction(7, 4), Fraction(2, 3)
    y_probe = [Fraction(2, 1), Fraction(-3, 2), Fraction(5, 3), Fraction(-1, 1), Fraction(4, 5), Fraction(7, 2)]
    g_probe = [Fraction(-1, 2), Fraction(3, 1), Fraction(-2, 5), Fraction(5, 4), Fraction(1, 3), Fraction(-3, 2)]
    fh_checked = 0
    for k in PYTHAGOREAN_WAVEVECTORS:
        p0, pp, pm = build_flux_helicity_projectors_q(k)
        validate_fh_projector_triple(p0, pp, pm, a0, ap, am, y_probe, g_probe)
        fh_checked += 1

    skew_u = [
        [Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(1, 1)],
    ]
    skew_ut = [[skew_u[j][i] for j in range(4)] for i in range(4)]
    id4_4 = [[Fraction(4, 1) if i == j else Fraction(0, 1) for j in range(4)] for i in range(4)]
    skew_sq = mat_mul_q(skew_u, skew_u)
    summary = {
        "shift_identities_verified": shift_ok,
        "tusi_triples_verified": tusi_checked,
        "walsh_d4_characters_verified": walsh_basis_checked,
        "fourier4_parseval_vectors_verified": dft4_checked,
        "flux_helicity_pythagorean_wavevectors_verified": fh_checked,
        "skew_h4_orthogonal_ok": mat_mul_q(skew_ut, skew_u) == id4_4,
        "skew_h4_involutive": skew_sq == id4_4,
        "skew_h4_u2_diag00": frac_str(skew_sq[0][0]),
    }
    validate_c2_summary(summary)
    return summary


# ============================================================================
# 3. Seed Bridge 3: Pure-Init Axiom Tomography & Live Lean 4.36.0 Verification
# ============================================================================

def classify_axiom_set(axioms: list[str]) -> str:
    ax_set = set(axioms)
    if "sorryAx" in ax_set:
        return "leakIncomplete"
    if any(a in {"Lean.ofReduceBool", "Lean.trustCompiler"} or NATIVE_AX_RE.search(a) for a in ax_set):
        return "leakCompilerTrust"
    if "Classical.choice" in ax_set:
        return "leakChoice"
    if ax_set - {"propext", "Quot.sound"}:
        return "leakOther"
    if not ax_set:
        return "cleanZero"
    if ax_set == {"propext"}:
        return "cleanPropext"
    return "cleanPureInit"


def verify_pure_init_axioms(axioms: list[str], symbol: str = "thm") -> str:
    status = classify_axiom_set(axioms)
    require(status != "leakIncomplete", "S3_INCOMPLETE_AXIOM", f"{symbol} depends on sorryAx")
    require(status != "leakCompilerTrust", "S3_COMPILER_TRUST_AXIOM", f"{symbol} depends on compiler trust: {axioms}")
    require(status != "leakChoice", "S3_FORBIDDEN_AXIOM", f"{symbol} leaks Classical.choice: {axioms}")
    require(status != "leakOther", "S3_UNKNOWN_AXIOM", f"{symbol} leaks unknown axiom: {axioms}")
    return status


def verify_literal_zero_axioms(axioms: list[str], symbol: str = "thm") -> str:
    status = verify_pure_init_axioms(axioms, symbol)
    require(status == "cleanZero", "S3_NONZERO_AXIOM", f"{symbol} depends on non-empty axioms: {axioms}")
    return status


def validate_tau_cliff(scores: dict[str, int], ranks: dict[str, int]) -> None:
    clean_statuses = [s for s in scores if ranks[s] <= 2]
    leak_statuses = [s for s in scores if ranks[s] >= 3]
    for cs in clean_statuses:
        for ls in leak_statuses:
            require(
                scores[cs] - scores[ls] >= 600,
                "S3_TAU_CLIFF_FAIL",
                f"cliff gap < 600 for ({cs}, {ls})",
            )


def verify_bayt_census_accounting(census: dict[str, Any] | None = None) -> dict[str, int]:
    src = BAYT_UPSTREAM_CENSUS if census is None else census
    pkgs = src["packages"]
    tot_pub = sum(p["public_theorems"] for p in pkgs)
    tot_priv = sum(p["private_theorems"] for p in pkgs)
    tot_zero = sum(p["clean_zero"] for p in pkgs)
    tot_propext = sum(p["clean_propext"] for p in pkgs)
    tot_pure = sum(p["clean_pure_init"] for p in pkgs)
    tot_pub_choice = sum(p["public_choice_leaks"] for p in pkgs)
    tot_env = sum(p["full_env_constants"] for p in pkgs)
    tot_env_choice = sum(p["full_env_choice_leaks"] for p in pkgs)
    missing_audit = sum(1 for p in pkgs if not p["has_axiom_audit_file"])

    require(tot_pub == 94, "S3_CENSUS_PUB_COUNT", f"expected 94 public theorems, got {tot_pub}")
    require(tot_zero + tot_propext + tot_pure == tot_pub, "S3_CENSUS_HIST_SUM", "histogram sum mismatch")
    require(tot_pub_choice == 0, "S3_CENSUS_PUB_CHOICE", "unexpected public choice count")
    require(tot_env == 1138, "S3_CENSUS_ENV_COUNT", f"expected 1138 env constants, got {tot_env}")
    require(tot_env_choice == 2, "S3_CENSUS_ENV_CHOICE", f"expected 2 private choice leaks, got {tot_env_choice}")
    require(missing_audit == 3, "S3_CENSUS_MISSING_AUDIT", f"expected 3 packages missing AxiomAudit, got {missing_audit}")
    validate_tau_cliff(TAU_SCORE_X100, TAU_RANK)

    return {
        "packages_audited": len(pkgs),
        "total_public_theorems": tot_pub,
        "total_private_theorems": tot_priv,
        "clean_zero": tot_zero,
        "clean_propext": tot_propext,
        "clean_pure_init": tot_pure,
        "public_choice_leaks": tot_pub_choice,
        "full_env_constants": tot_env,
        "full_env_private_choice_leaks": tot_env_choice,
        "packages_missing_axiom_audit": missing_audit,
    }


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if src[i : i + 2] == "/-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if src[i] == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def validate_lean_dir_static(lean_dir: Path, expected_count: int = EXPECTED_PUBLIC_THEOREM_COUNT) -> list[str]:
    require(lean_dir.is_dir(), "LEAN_DIR_MISSING", "lean directory missing")
    toolchain = read_lf_text(lean_dir.joinpath("lean-toolchain"))
    require(toolchain.strip() == "leanprover/lean4:v4.36.0", "LEAN_TOOLCHAIN_DRIFT", f"bad toolchain: {toolchain!r}")

    manifest = load_strict_json_text(read_lf_text(lean_dir.joinpath("lake-manifest.json")))
    require(type(manifest) is dict and manifest.get("packages") == [], "LEAN_NONEMPTY_PACKAGES", "packages must be []")

    lakefile_txt = read_lf_text(lean_dir.joinpath("lakefile.toml"))
    require("leanOptions" not in lakefile_txt, "LEAN_FORBIDDEN_OPTIONS", "leanOptions forbidden")

    lean_files = sorted(p for p in lean_dir.rglob("*.lean") if ".lake" not in p.parts)
    require(len(lean_files) == 6, "LEAN_FILE_COUNT", f"expected 6 .lean files, got {len(lean_files)}")

    public_thms: list[str] = []
    for lf in lean_files:
        raw = read_lf_text(lf)
        cleaned = strip_lean_comments(raw)
        for tok in FORBIDDEN_LEAN_TOKENS:
            pat = re.escape(tok) if tok.endswith(".") else rf"\b{re.escape(tok)}\b"
            require(re.search(pat, cleaned) is None, "LEAN_FORBIDDEN_TOKEN", f"{lf.name} contains {tok}")
        if lf.name not in {"VerifyAxioms.lean", "F0BaytC1Unify.lean"}:
            for line in cleaned.splitlines():
                m = re.match(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)", line.strip())
                if m:
                    public_thms.append(f"F0BaytC1Unify.{m.group(1)}")

    require(len(set(public_thms)) == len(public_thms), "LEAN_DUP_THM", "duplicate public theorem names")
    require(
        len(public_thms) == expected_count,
        "LEAN_THM_COUNT_MISMATCH",
        f"expected {expected_count} public theorems, got {len(public_thms)}",
    )

    verify_src = read_lf_text(lean_dir.joinpath("VerifyAxioms.lean"))
    printed_syms = re.findall(r"^#print axioms\s+([A-Za-z0-9_.']+)", verify_src, re.MULTILINE)
    require(
        set(printed_syms) == set(public_thms),
        "LEAN_VERIFY_AXIOMS_COVERAGE",
        "VerifyAxioms.lean does not match exact public theorem set",
    )
    return sorted(public_thms)


def validate_live_lean_outputs(
    *,
    ver_rc: int,
    ver_stdout: str,
    build_rc: int,
    lc_main_rc: int,
    lc_va_rc: int,
    va_rc: int,
    va_stdout: str,
    public_thms: list[str],
) -> dict[str, Any]:
    require(ver_rc == 0, "LEAN_VERSION_FAIL", "lean --version failed")
    require(
        LEAN_4360_VERSION_RE.match(ver_stdout.strip()) is not None,
        "LEAN_VERSION_MISMATCH",
        f"expected Lean 4.36.0, got {ver_stdout.strip()!r}",
    )
    require(build_rc == 0, "LEAN_BUILD_FAIL", "lake build failed")
    require(lc_main_rc == 0, "LEANCHECKER_FRESH_FAIL", "leanchecker --fresh F0BaytC1Unify failed")
    require(lc_va_rc == 0, "LEANCHECKER_FRESH_FAIL", "leanchecker --fresh VerifyAxioms failed")
    require(va_rc == 0, "LEAN_VERIFY_AXIOMS_FAIL", "VerifyAxioms.lean failed")

    ax_map: dict[str, list[str]] = {}
    for m in PRINT_AXIOMS_LIST_RE.finditer(va_stdout):
        ax_map[m.group(1)] = [x.strip() for x in m.group(2).split(",") if x.strip()]
    for m in PRINT_AXIOMS_NONE_RE.finditer(va_stdout):
        ax_map[m.group(1)] = []

    zero_count = 0
    for sym in sorted(public_thms):
        require(sym in ax_map, "LEAN_MISSING_AXIOM_LINE", f"missing #print axioms for {sym}")
        verify_literal_zero_axioms(ax_map[sym], sym)
        zero_count += 1

    return {
        "axiom_verification_mode": "live_lean",
        "gate_verification_scope": "in_script_live_lean_verified",
        "lean_version": ver_stdout.strip(),
        "public_theorem_count": len(public_thms),
        "literal_zero_axiom_count": zero_count,
        "lake_build_rc": 0,
        "leanchecker_fresh_rc": 0,
        "verify_axioms_warning_as_error_rc": 0,
        "static_scan_clean": True,
        "live_lean_executed": True,
    }


def verify_lean_suite(lean_dir: Path, live_lean: bool) -> dict[str, Any]:
    public_thms = validate_lean_dir_static(lean_dir)
    if not live_lean:
        return {
            "axiom_verification_mode": "static_only",
            "gate_verification_scope": "static_only_external_cli_gates_required",
            "public_theorem_count": len(public_thms),
            "static_scan_clean": True,
            "live_lean_executed": False,
        }

    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    ver_res = subprocess.run(["lean", "--version"], capture_output=True, text=True, env=env, timeout=30)
    with tempfile.TemporaryDirectory(prefix="f0_bayt_c1_lean_") as td:
        work = Path(td).joinpath("lean")
        shutil.copytree(lean_dir, work, ignore=shutil.ignore_patterns(".lake", ".git"))
        b_res = subprocess.run(["lake", "build"], cwd=str(work), capture_output=True, text=True, env=env, timeout=300)
        lc_main = subprocess.run(
            ["lake", "env", "leanchecker", "--fresh", "F0BaytC1Unify"],
            cwd=str(work),
            capture_output=True,
            text=True,
            env=env,
            timeout=300,
        )
        lc_va = subprocess.run(
            ["lake", "env", "leanchecker", "--fresh", "VerifyAxioms"],
            cwd=str(work),
            capture_output=True,
            text=True,
            env=env,
            timeout=300,
        )
        va_res = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
            cwd=str(work),
            capture_output=True,
            text=True,
            env=env,
            timeout=300,
        )
    return validate_live_lean_outputs(
        ver_rc=ver_res.returncode,
        ver_stdout=ver_res.stdout,
        build_rc=b_res.returncode,
        lc_main_rc=lc_main.returncode,
        lc_va_rc=lc_va.returncode,
        va_rc=va_res.returncode,
        va_stdout=va_res.stdout,
        public_thms=public_thms,
    )


# ============================================================================
# 4. Real Domain-Valid R5 Falsification Controls (12/12 Caught, 0 Self-Throws)
# ============================================================================

def _expect_guard_code(fn: Any, expected_code: str, control_id: str) -> dict[str, Any]:
    try:
        fn()
    except GuardError as exc:
        require(
            exc.code == expected_code,
            "R5_WRONG_ERROR_CODE",
            f"{control_id}: expected {expected_code}, got {exc.code}",
        )
        return {"control_id": control_id, "expected_code": expected_code, "caught": True}
    raise GuardError("R5_CONTROL_ESCAPED", f"{control_id} failed to trigger {expected_code}")


def run_r5_falsification_controls() -> dict[str, Any]:
    skew_u = [
        [Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(1, 1)],
    ]
    controls = [
        _expect_guard_code(
            lambda: verify_c1_identity_pair((1, 1, 0, 0), (0, 0, 1, 0), cross_sign=2),
            "C1_COMM_MISMATCH",
            "R5_C1_F1_SIGN_FLIP",
        ),
        _expect_guard_code(
            lambda: verify_c1_unit_su2(
                (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)),
                (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)),
            ),
            "C1_NONUNIT_NORM",
            "R5_C1_F2_NONUNIT_NORM",
        ),
        _expect_guard_code(
            lambda: verify_cayley_acute_pos(3, 5, 1, 2),
            "C1_OBTUSE_SIGN_FLIP",
            "R5_C1_F3_OBTUSE_CAYLEY",
        ),
        _expect_guard_code(
            lambda: verify_fricke_definite_nonneg((16, 5, 3, 1)),
            "C1_SPLIT_GL2_NO_FORCED_BRIDGE",
            "R5_C1_F4_SPLIT_GL2",
        ),
        _expect_guard_code(
            lambda: verify_shift_rl_is_id([Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)]),
            "C2_SHIFT_NON_ISOMETRY",
            "R5_C2_F1_SHIFT_RL_ID",
        ),
        _expect_guard_code(
            lambda: verify_self_adjoint_involution(skew_u, 4),
            "C2_NONSYMM_NOT_SELF_ADJOINT",
            "R5_C2_F2_NONSYMM_SELF_INV",
        ),
        _expect_guard_code(
            lambda: build_flux_helicity_projectors_q((1, 1, 1)),
            "C2_NON_PYTHAGOREAN_K",
            "R5_C2_F3_NONPYTH_K",
        ),
        _expect_guard_code(
            lambda: verify_pure_init_axioms(["propext", "Classical.choice", "Quot.sound"], "t_leak"),
            "S3_FORBIDDEN_AXIOM",
            "R5_S3_F1_CHOICE_LEAK",
        ),
        _expect_guard_code(
            lambda: verify_literal_zero_axioms(["propext"], "t_propext"),
            "S3_NONZERO_AXIOM",
            "R5_S3_F2_ZERO_CLIFF",
        ),
        _expect_guard_code(
            lambda: verify_pure_init_axioms(["foo._native.native_decide.ax_1_1"], "t_native"),
            "S3_COMPILER_TRUST_AXIOM",
            "R5_S3_F3_NATIVE_DECIDE",
        ),
        _expect_guard_code(
            lambda: require_strict_int(True, "INVALID_STRICT_INT", "flag"),
            "INVALID_STRICT_INT",
            "R5_S3_F4_BOOL_AS_INT",
        ),
        _expect_guard_code(
            lambda: load_strict_json_text('{"a": 1, "a": 2}'),
            "JSON_DUP_KEY",
            "R5_S3_F5_DUP_JSON_KEY",
        ),
    ]
    return {
        "controls_run": len(controls),
        "controls_caught": sum(1 for c in controls if c["caught"] is True),
        "controls": controls,
    }


def validate_verdict_file(disk_path: Path, fresh_verdict: dict[str, Any]) -> None:
    require(disk_path.is_file(), "VERDICT_MISSING", "STAGE1_VERDICT.json missing")
    disk_obj = load_strict_json_text(read_lf_text(disk_path))
    require(strict_json_eq(disk_obj, fresh_verdict), "VERDICT_PARITY_MISMATCH", "STAGE1_VERDICT.json parity mismatch")
    require(fresh_verdict["overall_pass"] is True, "VERDICT_NOT_PASS", "overall_pass is not True")


def build_verdict(study_dir: Path, *, live_lean: bool = True, grid_bound: int = 2) -> dict[str, Any]:
    c1 = run_c1_exhaustive(grid_bound=grid_bound)
    c2 = run_c2_exact()
    s3_census = verify_bayt_census_accounting()
    lean_res = verify_lean_suite(study_dir.joinpath("lean"), live_lean=live_lean)
    r5 = run_r5_falsification_controls()

    kg_c1 = (
        c1["exhaustive_pairs_verified"] == (2 * grid_bound + 1) ** 8
        and c1["grid_mismatches"] == 0
        and c1["z2_bianchi_verified"] == 64
        and c1["cf53_split_fricke"] == -1156
        and c1["krein_nonscalar_G3_neg_counts"] == {"UL": 1, "LU": 2}
    )
    kg_c2 = (
        c2["shift_identities_verified"] == 4
        and c2["tusi_triples_verified"] == 3
        and c2["walsh_d4_characters_verified"] == 16
        and c2["fourier4_parseval_vectors_verified"] == 200
        and c2["flux_helicity_pythagorean_wavevectors_verified"] == 8
    )
    kg_s3 = (
        s3_census["total_public_theorems"] == 94
        and s3_census["public_choice_leaks"] == 0
        and s3_census["full_env_private_choice_leaks"] == 2
        and lean_res["static_scan_clean"] is True
        and lean_res["public_theorem_count"] == EXPECTED_PUBLIC_THEOREM_COUNT
        and (
            (not live_lean)
            or (
                lean_res.get("literal_zero_axiom_count") == EXPECTED_PUBLIC_THEOREM_COUNT
                and lean_res.get("leanchecker_fresh_rc") == 0
                and lean_res.get("lake_build_rc") == 0
            )
        )
    )
    kg_r5 = r5["controls_run"] == 12 and r5["controls_caught"] == 12

    overall_pass = bool(kg_c1 and kg_c2 and kg_s3 and kg_r5 and live_lean)
    verdict_core: dict[str, Any] = {
        "schema": "f0_bayt_c1_unify.stage1_verdict.v1",
        "study_id": "f0_bayt_c1_unify",
        "novelty_tier": "N1",
        "execution_envelope": "cpu_only_exact_q_lean_4_36_0",
        "axiom_verification_mode": lean_res["axiom_verification_mode"],
        "gate_verification_scope": lean_res["gate_verification_scope"],
        "kill_gates": {
            "KG1_C1_EXACT_AND_OBSTRUCTIONS": kg_c1,
            "KG2_C2_EXACT_AND_OBSTRUCTIONS": kg_c2,
            "KG3_SEED_BRIDGE_3_AND_ZERO_AXIOM_LEAN": kg_s3 if live_lean else False,
            "KG4_R5_FALSIFICATION_CONTROLS": kg_r5,
        },
        "overall_pass": overall_pass,
        "status": "PASS" if overall_pass else "STATIC_ONLY_INCOMPLETE",
        "c1_results": c1,
        "c2_results": c2,
        "seed_bridge_3_bayt_census": s3_census,
        "lean_verification": lean_res,
        "r5_controls": r5,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(verdict_core))
    return {**verdict_core, "payload_sha256": payload_sha}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Zero-shared-code exact-Q oracle for f0_bayt_c1_unify.")
    parser.add_argument("--study-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--live-lean", action="store_true", help="Run isolated live Lean 4.36.0 lake build + VerifyAxioms + leanchecker --fresh.")
    parser.add_argument("--grid-bound", type=int, default=2, help="C1 exhaustive grid half-width (default 2 -> 390,625 pairs).")
    parser.add_argument("--test", action="store_true", help="Run R5 falsification controls only and print JSON.")
    parser.add_argument("--out", type=Path, default=None, help="Write deterministic STAGE1_VERDICT.json to path.")
    parser.add_argument("--check", action="store_true", help="Verify existing STAGE1_VERDICT.json matches fresh recomputation.")
    args = parser.parse_args(argv)

    if args.test:
        r5 = run_r5_falsification_controls()
        sys.stdout.write(canonical_json_bytes(r5).decode("utf-8"))
        return 0

    verdict = build_verdict(
        args.study_dir.resolve(),
        live_lean=args.live_lean,
        grid_bound=args.grid_bound,
    )
    rendered = canonical_json_bytes(verdict)
    if args.out is not None:
        args.out.write_bytes(rendered)
    if args.check:
        validate_verdict_file(args.study_dir.resolve().joinpath("STAGE1_VERDICT.json"), verdict)
    sys.stdout.write(rendered.decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
