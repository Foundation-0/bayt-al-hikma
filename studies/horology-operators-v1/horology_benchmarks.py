#!/usr/bin/env python3
"""
EXP-HOROLOGY-OPERATORS-V1: Falsifiable CPU Benchmarks H1-H4 (Zero GPU, $0.00 spend).

Strict separation from `horology_oracle.py`:
- H1 (Tourbillon cyclic SO(2)/SO(3) averaging & quantization bias + DC/resonance obstructions)
  and H3 (Airy symmetric vs asymmetric discrete impulse on continuous S^(d-1) spherical flow)
  perform deterministic stdlib `math` numerical simulations.
- H2 (Brocot Stern-Brocot bounded-denominator rational scaling + smoothness obstruction)
  and H4 (Harrison 2-term linear nullspace + quadratic MTE obstruction + 3-term Cramer
  + PC-WSC quadratic-curvature isomorphism + R5 controls) run in exact `fractions.Fraction`
  arithmetic (with float summaries emitted strictly alongside exact rational strings).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any


def _frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def _round_float(x: float, digits: int = 12) -> float:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite float encountered: {x}")
    v = round(x, digits)
    return 0.0 if v == 0.0 else v


# ---------------------------------------------------------------------------
# Bench H1: Breguet Tourbillon Cyclic Orbit Averaging vs Static & Had4
# ---------------------------------------------------------------------------

def _quantize_symmetric_4bit(val: float, max_abs: float = 1.25) -> float:
    """Deterministic 4-bit signed uniform quantizer (levels -7..+7, step Delta = max_abs/7)."""
    step = max_abs / 7.0
    q = math.floor(val / step + 0.5)
    if q < -7:
        q = -7
    elif q > 7:
        q = 7
    return q * step


def run_bench_h1() -> dict[str, Any]:
    orders = [1, 2, 4, 8, 16]
    # Multi-harmonic directional field: modes k in {1, 2, 3, 5, 6, 7}, DC c0 = 0
    harmonics = {
        1: (0.45, -0.30),
        2: (-0.35, 0.25),
        3: (0.28, 0.19),
        5: (-0.22, -0.14),
        6: (0.17, -0.21),
        7: (0.13, 0.16),
    }
    n_angles = 64
    base_thetas = [2.0 * math.pi * m / n_angles + 0.137 for m in range(n_angles)]

    def eval_field(theta: float, c0: float = 0.0) -> float:
        total = c0
        for k, (ak, bk) in harmonics.items():
            total += ak * math.cos(k * theta) + bk * math.sin(k * theta)
        return total

    harmonic_sweep: dict[str, Any] = {}
    for n_ord in orders:
        max_res = 0.0
        rms_acc = 0.0
        for th in base_thetas:
            avg = sum(eval_field(th + 2.0 * math.pi * j / n_ord) for j in range(n_ord)) / n_ord
            max_res = max(max_res, abs(avg))
            rms_acc += avg * avg
        harmonic_sweep[f"N{n_ord}"] = {
            "max_abs_residual": _round_float(max_res, 15),
            "rms_residual": _round_float(math.sqrt(rms_acc / n_angles), 15),
        }

    # Anisotropic 4-bit directional quantization + asymmetric sensor bias test
    # Vector x_m = R(theta_m) * (1.0, 0.25) quantized in rotated frame with directional bias
    n_vecs = 256
    dir_bias = (0.04, -0.03)
    quant_sweep: dict[str, Any] = {}

    def run_quant_frame(angles: list[float]) -> dict[str, float]:
        sum_err_x = 0.0
        sum_err_y = 0.0
        rms_vec_err = 0.0
        for m in range(n_vecs):
            th = 2.0 * math.pi * m / n_vecs + 0.193
            vx = math.cos(th) * 1.0 - math.sin(th) * 0.25
            vy = math.sin(th) * 1.0 + math.cos(th) * 0.25
            rec_x = 0.0
            rec_y = 0.0
            for phi in angles:
                c = math.cos(phi)
                s = math.sin(phi)
                # Rotate into tourbillon frame, apply biased 4-bit quantization, rotate back
                rx = c * vx - s * vy + dir_bias[0]
                ry = s * vx + c * vy + dir_bias[1]
                qx = _quantize_symmetric_4bit(rx)
                qy = _quantize_symmetric_4bit(ry)
                rec_x += c * qx + s * qy
                rec_y += -s * qx + c * qy
            rec_x /= len(angles)
            rec_y /= len(angles)
            ex = rec_x - vx
            ey = rec_y - vy
            sum_err_x += ex
            sum_err_y += ey
            rms_vec_err += ex * ex + ey * ey
        mean_bias_norm = math.hypot(sum_err_x / n_vecs, sum_err_y / n_vecs)
        rms_err = math.sqrt(rms_vec_err / n_vecs)
        return {
            "mean_directional_bias_norm": _round_float(mean_bias_norm, 12),
            "rms_quant_error": _round_float(rms_err, 12),
        }

    for n_ord in orders:
        angles = [2.0 * math.pi * j / n_ord for j in range(n_ord)]
        quant_sweep[f"N{n_ord}"] = run_quant_frame(angles)

    # Compare against static Had4-style axis-aligned sign/reflection frame (angles 0, pi)
    # and static 4-axis Had2x2 frame (0, pi/2, pi, 3pi/2)
    quant_sweep["Had_antipodal_2"] = run_quant_frame([0.0, math.pi])
    quant_sweep["Had_quadrature_4"] = run_quant_frame([0.0, 0.5 * math.pi, math.pi, 1.5 * math.pi])

    static_bias = quant_sweep["N1"]["mean_directional_bias_norm"]
    n8_bias = quant_sweep["N8"]["mean_directional_bias_norm"]
    bias_ratio_n8_vs_n1 = n8_bias / static_bias if static_bias > 0.0 else 1.0

    # Obstruction 1: DC k=0 mode c0 = 0.25
    c0_val = 0.25
    dc_obstruction: dict[str, Any] = {}
    min_dc_retention = 1.0
    for n_ord in orders:
        avgs = [
            sum(c0_val for _ in range(n_ord)) / n_ord
            for _ in base_thetas
        ]
        ratio = min(abs(a) / abs(c0_val) for a in avgs)
        min_dc_retention = min(min_dc_retention, ratio)
        dc_obstruction[f"N{n_ord}"] = {
            "dc_input": c0_val,
            "retained_abs": _round_float(abs(avgs[0]), 15),
            "retention_ratio": _round_float(ratio, 15),
        }

    # Obstruction 2: Exact Harmonic Resonance k = N (and rescue at N' = 2N)
    resonance_obstruction: dict[str, Any] = {}
    min_res_retention = 1.0
    max_double_order_res = 0.0
    for n_ord in [2, 4, 8]:
        k_res = n_ord
        amp = 0.5
        ratios = []
        rescues = []
        for th in base_thetas:
            raw = amp * math.cos(k_res * th)
            if abs(raw) > 0.1:
                avg_n = sum(amp * math.cos(k_res * (th + 2.0 * math.pi * j / n_ord)) for j in range(n_ord)) / n_ord
                ratios.append(abs(avg_n) / abs(raw))
            avg_2n = sum(amp * math.cos(k_res * (th + 2.0 * math.pi * j / (2 * n_ord))) for j in range(2 * n_ord)) / (2 * n_ord)
            rescues.append(abs(avg_2n))
        ret = min(ratios)
        resc = max(rescues)
        min_res_retention = min(min_res_retention, ret)
        max_double_order_res = max(max_double_order_res, resc)
        resonance_obstruction[f"k_eq_N{n_ord}"] = {
            "mode_k": k_res,
            "retention_ratio_at_N": _round_float(ret, 15),
            "max_abs_residual_at_2N": _round_float(resc, 15),
        }

    return {
        "benchmark": "H1_tourbillon_orbit_averaging_and_obstructions",
        "harmonic_sweep": harmonic_sweep,
        "quant_4bit_sweep": quant_sweep,
        "summary": {
            "max_nonresonant_residual_n8": harmonic_sweep["N8"]["max_abs_residual"],
            "bias_ratio_n8_vs_n1": _round_float(bias_ratio_n8_vs_n1, 12),
            "min_dc_retention_ratio": _round_float(min_dc_retention, 15),
            "min_resonance_retention_ratio": _round_float(min_res_retention, 15),
            "max_double_order_residual": _round_float(max_double_order_res, 15),
        },
        "dc_obstruction": dc_obstruction,
        "resonance_obstruction": resonance_obstruction,
    }


# ---------------------------------------------------------------------------
# Bench H2: Exact-Q Brocot Stern-Brocot Rational Scaling & Smoothness Wall
# ---------------------------------------------------------------------------

def _isqrt_rat(n: int, decimals: int = 50) -> Fraction:
    """Exact rational approximation to sqrt(n) accurate to 10^-decimals."""
    scale = 10 ** decimals
    root = math.isqrt(n * scale * scale)
    return Fraction(root, scale)


def _nth_root_rat(num: int, den: int, k: int, decimals: int = 50) -> Fraction:
    """Exact integer binary search for (num/den)^(1/k) accurate to 10^-decimals."""
    scale = 10 ** decimals
    target = (num * (scale ** k)) // den
    lo = 0
    hi = scale * max(2, num // max(den, 1) + 2)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= target:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, scale)


def brocot_best_approx(target: Fraction, q_max: int) -> tuple[Fraction, bool]:
    """
    Exact Stern-Brocot / continued-fraction unimodular mediant best rational
    approximation with denominator <= q_max. Also certifies unimodular det = 1
    at every bracket step.
    """
    if q_max < 1:
        raise ValueError("q_max must be >= 1")
    int_part = target.numerator // target.denominator
    rem = target - int_part
    if rem == 0:
        return Fraction(int_part, 1), True

    # Bracket [a/b, c/d] starting at [0/1, 1/1] with b*c - a*d = 1
    a, b, c, d = 0, 1, 1, 1
    unimodular_ok = (b * c - a * d == 1)
    while b + d <= q_max:
        # Compare rem against mediant (a+c)/(b+d) using exact integer cross-mul
        num_m = a + c
        den_m = b + d
        lhs = rem.numerator * den_m
        rhs = num_m * rem.denominator
        if lhs == rhs:
            a, b, c, d = num_m, den_m, num_m, den_m
            break
        elif lhs < rhs:
            # Step left: how many steps t satisfy rem < (a + t*c)/(b + t*d)?
            # Perform accelerated Stern-Brocot jump while preserving bc - ad = 1
            c, d = num_m, den_m
        else:
            a, b = num_m, den_m
        if b * c - a * d != 1:
            unimodular_ok = False

    cand_l = Fraction(int_part * b + a, b)
    cand_r = Fraction(int_part * d + c, d)
    best = cand_l if abs(target - cand_l) <= abs(target - cand_r) else cand_r
    return best, unimodular_ok


def dyadic_best_approx(target: Fraction, q_max: int) -> Fraction:
    den = 1
    while den * 2 <= q_max:
        den *= 2
    num = (target.numerator * den * 2 + target.denominator) // (2 * target.denominator)
    return Fraction(num, den)


def uniform_best_approx(target: Fraction, q_max: int) -> Fraction:
    num = (target.numerator * q_max * 2 + target.denominator) // (2 * target.denominator)
    return Fraction(num, q_max)


def smooth_two_stage_gear_approx(target: Fraction, q_max: int, wheel_cap: int = 64) -> Fraction:
    """Best rational p/q with q <= q_max such that q = q1 * q2 with 1 <= q1, q2 <= wheel_cap."""
    valid_qs: set[int] = set()
    for q1 in range(1, min(wheel_cap, q_max) + 1):
        max_q2 = min(wheel_cap, q_max // q1)
        for q2 in range(1, max_q2 + 1):
            valid_qs.add(q1 * q2)
    best_q = 1
    best_frac = Fraction((target.numerator * 2 + target.denominator) // (2 * target.denominator), 1)
    best_err = abs(target - best_frac)
    for q in sorted(valid_qs):
        p = (target.numerator * q * 2 + target.denominator) // (2 * target.denominator)
        cand = Fraction(p, q)
        err = abs(target - cand)
        if err < best_err or (err == best_err and q < best_q):
            best_err = err
            best_frac = cand
            best_q = q
    return best_frac


def run_bench_h2() -> dict[str, Any]:
    targets: dict[str, Fraction] = {
        "pi": Fraction(31415926535897932384626433832795028841971693993751, 10 ** 49),
        "sqrt2": _isqrt_rat(2, 50),
        "phi": (Fraction(1, 1) + _isqrt_rat(5, 50)) / 2,
        "inv_sqrt128": Fraction(1, 1) / _isqrt_rat(128, 50),
        "rope_base_10000_m2_64": Fraction(1, 1) / _nth_root_rat(10, 1, 8, 50),
        "cayley_tan_pi_8": _isqrt_rat(2, 50) - 1,
        "cayley_tan_pi_12": Fraction(2, 1) - _isqrt_rat(3, 50),
        "synodic_month": Fraction(29530588853, 10 ** 9),
    }
    q_budgets = [16, 64, 256, 1024]
    wheel_cap = 64

    rows: list[dict[str, Any]] = []
    dominance_wins = 0
    total_pairs = 0
    all_unimodular = True
    geomean_by_q: dict[str, dict[str, float]] = {}
    smoothness_inflated_cases: list[dict[str, Any]] = []

    for q_max in q_budgets:
        log_gain_dyadic = 0.0
        log_gain_uniform = 0.0
        for name, target in targets.items():
            total_pairs += 1
            b_rat, uni_ok = brocot_best_approx(target, q_max)
            ref_rat = target.limit_denominator(q_max)
            if b_rat != ref_rat:
                raise RuntimeError(f"Brocot mismatch on {name} Q={q_max}: {b_rat} != {ref_rat}")
            if not uni_ok:
                all_unimodular = False
            d_rat = dyadic_best_approx(target, q_max)
            u_rat = uniform_best_approx(target, q_max)
            s_rat = smooth_two_stage_gear_approx(target, q_max, wheel_cap=wheel_cap)

            e_b = abs(target - b_rat)
            e_d = abs(target - d_rat)
            e_u = abs(target - u_rat)
            e_s = abs(target - s_rat)

            if e_b <= e_d and e_b <= e_u:
                dominance_wins += 1

            gain_d = float(e_d / e_b) if e_b > 0 else 1e12
            gain_u = float(e_u / e_b) if e_b > 0 else 1e12
            smooth_inf = float(e_s / e_b) if e_b > 0 else 1.0
            log_gain_dyadic += math.log(max(gain_d, 1e-12))
            log_gain_uniform += math.log(max(gain_u, 1e-12))

            row = {
                "target": name,
                "q_max": q_max,
                "brocot_frac": _frac_str(b_rat),
                "dyadic_frac": _frac_str(d_rat),
                "uniform_frac": _frac_str(u_rat),
                "smooth64_frac": _frac_str(s_rat),
                "brocot_err_float": _round_float(float(e_b), 12),
                "dyadic_err_float": _round_float(float(e_d), 12),
                "uniform_err_float": _round_float(float(e_u), 12),
                "smooth64_err_float": _round_float(float(e_s), 12),
                "gain_vs_dyadic": _round_float(gain_d, 6),
                "gain_vs_uniform": _round_float(gain_u, 6),
                "smoothness_inflation_ratio": _round_float(smooth_inf, 6),
                "unimodular_ok": uni_ok,
            }
            rows.append(row)
            if smooth_inf > 1.0 + 1e-9:
                smoothness_inflated_cases.append({
                    "target": name,
                    "q_max": q_max,
                    "unconstrained_brocot": _frac_str(b_rat),
                    "smooth64_fallback": _frac_str(s_rat),
                    "inflation_ratio": _round_float(smooth_inf, 6),
                })

        geomean_by_q[f"Q{q_max}"] = {
            "geomean_gain_vs_dyadic": _round_float(math.exp(log_gain_dyadic / len(targets)), 6),
            "geomean_gain_vs_uniform": _round_float(math.exp(log_gain_uniform / len(targets)), 6),
        }

    # Rational Cayley SiliSphere orthogonal angle accuracy check (45 deg & 30 deg at Q_max=256)
    cayley_checks: list[dict[str, Any]] = []
    for name, theta_rad in [("cayley_tan_pi_8", math.pi / 4.0), ("cayley_tan_pi_12", math.pi / 6.0)]:
        target = targets[name]
        b_rat, _ = brocot_best_approx(target, 256)
        d_rat = dyadic_best_approx(target, 256)
        p, q = b_rat.numerator, b_rat.denominator
        cos_q = Fraction(q * q - p * p, q * q + p * p)
        sin_q = Fraction(2 * p * q, q * q + p * p)
        norm_err = cos_q * cos_q + sin_q * sin_q - Fraction(1, 1)
        ang_err_b = abs(2.0 * math.atan(float(b_rat)) - theta_rad)
        ang_err_d = abs(2.0 * math.atan(float(d_rat)) - theta_rad)
        cayley_checks.append({
            "target": name,
            "q_max": 256,
            "brocot_slope": _frac_str(b_rat),
            "cayley_cos_exact": _frac_str(cos_q),
            "cayley_sin_exact": _frac_str(sin_q),
            "unit_norm_sq_err_exact": _frac_str(norm_err),
            "angular_err_brocot_rad": _round_float(ang_err_b, 12),
            "angular_err_dyadic_rad": _round_float(ang_err_d, 12),
            "angular_gain_vs_dyadic": _round_float(ang_err_d / ang_err_b if ang_err_b > 0 else 1e12, 6),
        })

    all_cayley_norm_zero = all(c["unit_norm_sq_err_exact"] == "0/1" for c in cayley_checks)

    return {
        "benchmark": "H2_brocot_rational_scaling_and_smoothness_obstruction",
        "geomean_by_q": geomean_by_q,
        "cayley_silisphere_checks": cayley_checks,
        "smoothness_inflated_cases": smoothness_inflated_cases,
        "summary": {
            "total_pairs": total_pairs,
            "dominance_wins": dominance_wins,
            "dominance_fraction": _round_float(dominance_wins / total_pairs, 12),
            "all_unimodular_steps_ok": all_unimodular,
            "geomean_gain_dyadic_q256": geomean_by_q["Q256"]["geomean_gain_vs_dyadic"],
            "geomean_gain_uniform_q256": geomean_by_q["Q256"]["geomean_gain_vs_uniform"],
            "geomean_gain_dyadic_q1024": geomean_by_q["Q1024"]["geomean_gain_vs_dyadic"],
            "geomean_gain_uniform_q1024": geomean_by_q["Q1024"]["geomean_gain_vs_uniform"],
            "all_cayley_unit_norm_exact_zero": all_cayley_norm_zero,
            "smoothness_inflation_count": len(smoothness_inflated_cases),
        },
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Bench H3: Airy Symmetric vs Asymmetric Discrete Impulse on S^(d-1) Flow
# ---------------------------------------------------------------------------

def _apply_sphere_tangent_impulse(
    x: list[float],
    e1: list[float],
    e2: list[float],
    dv: float,
    osc_radius: float,
) -> tuple[list[float], float]:
    """
    Apply discrete impulse dv along e2 in the (e1, e2) great-circle oscillation plane
    of S^(d-1), preserving perpendicular spectator components w_perp identically and
    re-normalizing strictly onto the oscillation circle of radius `osc_radius` so
    ||x||_2 = 1 identically. Returns (x_new, exact_phase_shift).
    """
    u = sum(xi * a for xi, a in zip(x, e1, strict=True))
    v = sum(xi * b for xi, b in zip(x, e2, strict=True))
    phi_before = math.atan2(u, v)
    v_after = v + dv
    r_after = math.hypot(u, v_after)
    u_new = osc_radius * (u / r_after)
    v_new = osc_radius * (v_after / r_after)
    phi_after = math.atan2(u_new, v_new)
    dphi = phi_after - phi_before
    # Wrap dphi to (-pi, pi]
    while dphi > math.pi:
        dphi -= 2.0 * math.pi
    while dphi <= -math.pi:
        dphi += 2.0 * math.pi
    # Reconstruct x_new = x + (u_new - u)*e1 + (v_new - v)*e2 (w_perp untouched!)
    du = u_new - u
    dv_proj = v_new - v
    x_new = [xi + du * a + dv_proj * b for xi, a, b in zip(x, e1, e2, strict=True)]
    return x_new, dphi


def _rotate_in_plane(x: list[float], e1: list[float], e2: list[float], dtheta: float) -> list[float]:
    """Exact orthogonal SO(2) geodesic advance in the (e1, e2) plane on S^(d-1)."""
    u = sum(xi * a for xi, a in zip(x, e1, strict=True))
    v = sum(xi * b for xi, b in zip(x, e2, strict=True))
    c = math.cos(dtheta)
    s = math.sin(dtheta)
    # phi' = phi + dtheta with u = A sin(phi), v = A cos(phi)
    u_new = u * c + v * s
    v_new = -u * s + v * c
    du = u_new - u
    dv = v_new - v
    return [xi + du * a + dv * b for xi, a, b in zip(x, e1, e2, strict=True)]


def _simulate_airy_sphere(
    dim: int,
    eps: float,
    schedule: str,
    n_cycles: int = 20,
    trigger_mode: str = "position",
) -> dict[str, float]:
    e1 = [1.0 if i == 0 else 0.0 for i in range(dim)]
    e2 = [1.0 if i == 1 else 0.0 for i in range(dim)]
    if dim == 2:
        osc_radius = 1.0
        w_perp = [0.0] * dim
    else:
        osc_radius = math.sqrt(3.0) / 2.0
        spec_mag = 0.5 / math.sqrt(dim - 2)
        w_perp = [0.0, 0.0] + [spec_mag] * (dim - 2)

    # Start at phi = 0 (u = 0, v = osc_radius)
    x = [osc_radius * b + wp for b, wp in zip(e2, w_perp, strict=True)]
    delta_sym = 0.35  # Symmetric straddle angle (+/- 0.35 rad across u=0)
    asym_phase = math.pi / 4.0
    rand_phase = 0.6180339887498949  # Fixed deterministic matched-null off-equilibrium phase

    # Schedule of (phase_target, impulse_fraction) per cycle
    if schedule == "Symmetric_Equilibrium":
        events = [(-delta_sym, 0.5), (+delta_sym, 0.5)]
    elif schedule == "Asymmetric_Early":
        events = [(-asym_phase, 1.0)]
    elif schedule == "Asymmetric_Late":
        events = [(+asym_phase, 1.0)]
    elif schedule == "R5_Asymmetric_60_40":
        events = [(-delta_sym, 0.6), (+delta_sym, 0.4)]
    elif schedule == "R5_Matched_Random_Phase_Null":
        events = [(rand_phase, 1.0)]
    else:
        raise ValueError(f"Unknown schedule: {schedule}")

    total_phase_drift = 0.0
    max_norm_err = 0.0
    max_perp_err = 0.0

    for _ in range(n_cycles):
        cur_nominal_phi = 0.0
        for target_phi, frac in events:
            if trigger_mode == "position":
                # Escapement position trigger: geodesic advance strictly until actual phase reaches target_phi
                u_cur = sum(xi * a for xi, a in zip(x, e1, strict=True))
                v_cur = sum(xi * b for xi, b in zip(x, e2, strict=True))
                actual_phi = math.atan2(u_cur, v_cur)
                step = target_phi - actual_phi
            elif trigger_mode == "fixed_time":
                # Fixed-time trigger: advance by nominal elapsed time without position lock (exposes O(eps^2) coupling)
                step = target_phi - cur_nominal_phi
                cur_nominal_phi = target_phi
            else:
                raise ValueError(f"Unknown trigger_mode: {trigger_mode}")
            x = _rotate_in_plane(x, e1, e2, step)
            x, dphi = _apply_sphere_tangent_impulse(x, e1, e2, dv=frac * osc_radius * eps, osc_radius=osc_radius)
            total_phase_drift += dphi
            norm_err = abs(math.sqrt(sum(v * v for v in x)) - 1.0)
            max_norm_err = max(max_norm_err, norm_err)
            if dim > 2:
                perp_err = max(abs(x[i] - w_perp[i]) for i in range(2, dim))
                max_perp_err = max(max_perp_err, perp_err)
        # Complete cycle back to phi = 0
        if trigger_mode == "position":
            u_cur = sum(xi * a for xi, a in zip(x, e1, strict=True))
            v_cur = sum(xi * b for xi, b in zip(x, e2, strict=True))
            x = _rotate_in_plane(x, e1, e2, 2.0 * math.pi - math.atan2(u_cur, v_cur))
        else:
            x = _rotate_in_plane(x, e1, e2, 2.0 * math.pi - cur_nominal_phi)
        norm_err = abs(math.sqrt(sum(v * v for v in x)) - 1.0)
        max_norm_err = max(max_norm_err, norm_err)

    drift_per_cycle = total_phase_drift / n_cycles
    return {
        "total_phase_drift_rad": _round_float(total_phase_drift, 14),
        "drift_per_cycle_rad": _round_float(drift_per_cycle, 14),
        "abs_drift_per_cycle_rad": _round_float(abs(drift_per_cycle), 14),
        "max_sphere_norm_err": _round_float(max_norm_err, 15),
        "max_spectator_perp_err": _round_float(max_perp_err, 15),
    }


def run_bench_h3() -> dict[str, Any]:
    dims = [2, 8, 32]
    epsilons = [0.005, 0.01, 0.02, 0.05, 0.10]
    schedules = [
        "Symmetric_Equilibrium",
        "Asymmetric_Early",
        "Asymmetric_Late",
        "R5_Asymmetric_60_40",
        "R5_Matched_Random_Phase_Null",
    ]

    records: list[dict[str, Any]] = []
    max_sym_drift = 0.0
    max_norm_err = 0.0
    min_asym_to_sym_ratio = 1e18
    max_airy_rel_err_small = 0.0
    all_opposite_signs = True
    min_mismatch_abs_drift = 1e18
    min_mismatch_ratio = 1e18
    min_rand_null_abs_drift = 1e18

    for d in dims:
        for eps in epsilons:
            res_map = {sc: _simulate_airy_sphere(d, eps, sc, n_cycles=20) for sc in schedules}
            sym_d = res_map["Symmetric_Equilibrium"]["abs_drift_per_cycle_rad"]
            early_signed = res_map["Asymmetric_Early"]["drift_per_cycle_rad"]
            late_signed = res_map["Asymmetric_Late"]["drift_per_cycle_rad"]
            mis_d = res_map["R5_Asymmetric_60_40"]["abs_drift_per_cycle_rad"]
            rand_d = res_map["R5_Matched_Random_Phase_Null"]["abs_drift_per_cycle_rad"]

            max_sym_drift = max(max_sym_drift, sym_d)
            for sc in schedules:
                max_norm_err = max(max_norm_err, res_map[sc]["max_sphere_norm_err"])

            denom_sym = max(sym_d, 1e-16)
            ratio_e = abs(early_signed) / denom_sym
            ratio_l = abs(late_signed) / denom_sym
            min_asym_to_sym_ratio = min(min_asym_to_sym_ratio, ratio_e, ratio_l)

            if not (early_signed > 0.0 and late_signed < 0.0):
                all_opposite_signs = False

            # Analytical Airy linear prediction: dphi = -eps * sin(phi)
            airy_pred_early = eps * math.sin(math.pi / 4.0)
            airy_pred_late = -eps * math.sin(math.pi / 4.0)
            rel_e = abs(early_signed - airy_pred_early) / abs(airy_pred_early)
            rel_l = abs(late_signed - airy_pred_late) / abs(airy_pred_late)
            if eps <= 0.02:
                max_airy_rel_err_small = max(max_airy_rel_err_small, rel_e, rel_l)

            min_mismatch_abs_drift = min(min_mismatch_abs_drift, mis_d)
            min_mismatch_ratio = min(min_mismatch_ratio, mis_d / denom_sym)
            min_rand_null_abs_drift = min(min_rand_null_abs_drift, rand_d)

            records.append({
                "dim": d,
                "eps": eps,
                "symmetric_abs_drift": sym_d,
                "early_signed_drift": early_signed,
                "late_signed_drift": late_signed,
                "mismatch_60_40_abs_drift": mis_d,
                "random_null_abs_drift": rand_d,
                "airy_linear_rel_err": _round_float(max(rel_e, rel_l), 8),
                "max_norm_err": _round_float(max(res_map[sc]["max_sphere_norm_err"] for sc in schedules), 15),
            })

    # Diagnostic: fixed-time triggering (without position lock) exposes O(eps^2) phase coupling
    fixed_time_diag = {
        f"eps_{eps}": _simulate_airy_sphere(8, eps, "Symmetric_Equilibrium", n_cycles=20, trigger_mode="fixed_time")["abs_drift_per_cycle_rad"]
        for eps in [0.005, 0.01, 0.02, 0.05, 0.10]
    }

    return {
        "benchmark": "H3_airy_phase_symmetry_spherical_flow",
        "fixed_time_second_order_diagnostic": fixed_time_diag,
        "summary": {
            "max_symmetric_phase_drift": _round_float(max_sym_drift, 15),
            "min_asymmetric_to_symmetric_ratio": _round_float(min_asym_to_sym_ratio, 4),
            "max_sphere_norm_drift": _round_float(max_norm_err, 15),
            "all_early_late_opposite_signs": all_opposite_signs,
            "max_airy_linear_rel_err_small_eps": _round_float(max_airy_rel_err_small, 8),
            "min_mismatch_abs_drift": _round_float(min_mismatch_abs_drift, 12),
            "min_mismatch_drift_ratio": _round_float(min_mismatch_ratio, 4),
            "min_random_null_abs_drift": _round_float(min_rand_null_abs_drift, 12),
        },
        "records": records,
    }


# ---------------------------------------------------------------------------
# Bench H4: Exact-Q Harrison Gridiron, Quadratic MTE & PC-WSC Isomorphism
# ---------------------------------------------------------------------------

def run_bench_h4() -> dict[str, Any]:
    # Exact physical thermal coefficients (1/K and 1/K^2) in Q
    a1, b1 = Fraction(11, 10 ** 6), Fraction(5, 10 ** 9)   # Steel
    a2, b2 = Fraction(19, 10 ** 6), Fraction(4, 10 ** 9)   # Brass
    a3, b3 = Fraction(29, 10 ** 6), Fraction(12, 10 ** 9)  # Alloy-3 (non-collinear)
    temps = [-20, -10, 0, 10, 20, 30, 40]

    # Arm 1: Uncompensated steel (L1 = 1)
    steel_lin = a1
    steel_quad = b1
    steel_drifts = {T: steel_lin * T + steel_quad * T * T for T in temps}
    steel_max = max(abs(v) for v in steel_drifts.values())

    # Arm 2: Harrison 2-material linear nullspace (a1*L1 - a2*L2 = 0, L1 - L2 = 1)
    L1_h = a2 / (a2 - a1)  # 19/8
    L2_h = a1 / (a2 - a1)  # 11/8
    h_span = L1_h - L2_h
    h_lin = a1 * L1_h - a2 * L2_h
    h_quad = b1 * L1_h - b2 * L2_h
    h_drifts = {T: h_lin * T + h_quad * T * T for T in temps}
    h_max = max(abs(v) for v in h_drifts.values())

    # Arm 3: 3-material Cramer nullspace canceling BOTH linear and quadratic drift
    c1 = a2 * b3 - a3 * b2
    c2 = a3 * b1 - a1 * b3
    c3 = a1 * b2 - a2 * b1
    c_span_raw = c1 + c2 + c3
    L1_3 = c1 / c_span_raw
    L2_3 = c2 / c_span_raw
    L3_3 = c3 / c_span_raw
    t3_span = L1_3 + L2_3 + L3_3
    t3_lin = a1 * L1_3 + a2 * L2_3 + a3 * L3_3
    t3_quad = b1 * L1_3 + b2 * L2_3 + b3 * L3_3
    t3_drifts = {T: t3_lin * T + t3_quad * T * T for T in temps}
    t3_max = max(abs(v) for v in t3_drifts.values())

    # Arm 4 (R5 Control): 5% rod-length miscalibration on L2_h
    L2_mis = L2_h * Fraction(21, 20)
    mis_lin = a1 * L1_h - a2 * L2_mis
    mis_quad = b1 * L1_h - b2 * L2_mis
    mis_drifts = {T: mis_lin * T + mis_quad * T * T for T in temps}
    mis_max = max(abs(v) for v in mis_drifts.values())

    # Arm 5 (R5 Control): Collinear alpha_1 == alpha_2 obstruction
    # Require a*L1 - a*L2 = 0 AND L1 - L2 > 0 -> impossible (det = 0)
    collinear_a = a1
    collinear_det = collinear_a - collinear_a
    collinear_positive_span_feasible = (collinear_det != 0)

    # PC-WSC Quadratic-Curvature Isomorphism Witness (exact Q)
    # Safety gradient g = (11, 19), functional direction c = (1, 0),
    # positive-definite safety curvature Hessian H = diag(5, 4) (2D) vs 3D curvature-nulled H3
    g_vec = (Fraction(11, 1), Fraction(19, 1))
    dw_2d = (Fraction(19, 8), Fraction(-11, 8))  # Exact benign-nullspace g . dw = 0, c . dw > 0
    pcwsc_first_order_2d = g_vec[0] * dw_2d[0] + g_vec[1] * dw_2d[1]
    pcwsc_second_order_2d = Fraction(1, 2) * (Fraction(5, 1) * dw_2d[0] ** 2 + Fraction(4, 1) * dw_2d[1] ** 2)

    # 3D curvature-compensated safety nullspace with indefinite Hessian diag(5, 4, -12)
    # Wait: test exact linear + quadratic zeroing with indefinite Hessian / 3-direction basis:
    # Linear constraint g3 = (11, 19, 29), quadratic curvature vector q3 = (5, 4, 12) (e.g. diagonal curvature sensitivity)
    dw_3d = (L1_3, L2_3, L3_3)
    pcwsc_first_order_3d = Fraction(11, 1) * dw_3d[0] + Fraction(19, 1) * dw_3d[1] + Fraction(29, 1) * dw_3d[2]
    pcwsc_quad_sens_3d = Fraction(5, 1) * dw_3d[0] + Fraction(4, 1) * dw_3d[1] + Fraction(12, 1) * dw_3d[2]

    harrison_vs_steel_gain = float(steel_max / h_max)
    miscal_degradation = float(mis_max / h_max)

    return {
        "benchmark": "H4_harrison_gridiron_mte_and_pcwsc_isomorphism",
        "exact_q_arms": {
            "uncompensated_steel": {
                "linear_coeff": _frac_str(steel_lin),
                "quad_coeff": _frac_str(steel_quad),
                "max_abs_drift": _frac_str(steel_max),
                "max_abs_drift_float": _round_float(float(steel_max), 12),
            },
            "harrison_2term_gridiron": {
                "L1": _frac_str(L1_h),
                "L2": _frac_str(L2_h),
                "net_span": _frac_str(h_span),
                "linear_coeff": _frac_str(h_lin),
                "quad_coeff": _frac_str(h_quad),
                "max_abs_drift": _frac_str(h_max),
                "max_abs_drift_float": _round_float(float(h_max), 12),
                "drifts_by_T": {str(T): _frac_str(v) for T, v in h_drifts.items()},
            },
            "trimaterial_3term_nullspace": {
                "L1": _frac_str(L1_3),
                "L2": _frac_str(L2_3),
                "L3": _frac_str(L3_3),
                "net_span": _frac_str(t3_span),
                "linear_coeff": _frac_str(t3_lin),
                "quad_coeff": _frac_str(t3_quad),
                "max_abs_drift": _frac_str(t3_max),
                "drifts_by_T": {str(T): _frac_str(v) for T, v in t3_drifts.items()},
            },
            "r5_miscalibrated_5pct": {
                "L1": _frac_str(L1_h),
                "L2_perturbed": _frac_str(L2_mis),
                "linear_coeff": _frac_str(mis_lin),
                "max_abs_drift": _frac_str(mis_max),
                "max_abs_drift_float": _round_float(float(mis_max), 12),
            },
            "r5_collinear_alpha_obstruction": {
                "alpha_det": _frac_str(collinear_det),
                "positive_span_feasible": collinear_positive_span_feasible,
            },
            "pcwsc_quadratic_curvature_isomorphism": {
                "dw_2d": [_frac_str(dw_2d[0]), _frac_str(dw_2d[1])],
                "first_order_drift_2d": _frac_str(pcwsc_first_order_2d),
                "second_order_curvature_drift_2d": _frac_str(pcwsc_second_order_2d),
                "first_order_drift_3d": _frac_str(pcwsc_first_order_3d),
                "quad_sensitivity_3d": _frac_str(pcwsc_quad_sens_3d),
            },
        },
        "summary": {
            "harrison_net_span_exact": _frac_str(h_span),
            "harrison_linear_coeff_exact": _frac_str(h_lin),
            "harrison_quad_coeff_exact": _frac_str(h_quad),
            "harrison_quad_nonzero": h_quad > 0,
            "harrison_vs_steel_gain": _round_float(harrison_vs_steel_gain, 6),
            "trimaterial_net_span_exact": _frac_str(t3_span),
            "trimaterial_max_drift_exact": _frac_str(t3_max),
            "miscalibration_degradation_ratio": _round_float(miscal_degradation, 6),
            "collinear_positive_span_feasible": collinear_positive_span_feasible,
            "pcwsc_2d_first_order_exact": _frac_str(pcwsc_first_order_2d),
            "pcwsc_2d_second_order_positive": pcwsc_second_order_2d > 0,
            "pcwsc_3d_both_exact_zero": (pcwsc_first_order_3d == 0 and pcwsc_quad_sens_3d == 0),
        },
    }


def run_all_benchmarks() -> dict[str, Any]:
    h1 = run_bench_h1()
    h2 = run_bench_h2()
    h3 = run_bench_h3()
    h4 = run_bench_h4()
    payload: dict[str, Any] = {
        "schema": "horology_benchmarks.v1",
        "experiment_id": "EXP-HOROLOGY-OPERATORS-V1",
        "compute_mode": "CPU_ONLY",
        "cloud_spend_usd": 0,
        "H1": h1,
        "H2": h2,
        "H3": h3,
        "H4": h4,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return {
        "payload": payload,
        "canonical_json_bytes": len(canon),
        "payload_sha256": hashlib.sha256(canon).hexdigest(),
    }


def _atomic_write_text(path: Path, text: str) -> None:
    tmp = path.with_name(path.name + f".tmp.{os.getpid()}")
    fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    os.replace(tmp, path)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run EXP-HOROLOGY-OPERATORS-V1 H1-H4 benchmarks")
    parser.add_argument("--out", type=str, default="", help="Optional output JSON path")
    parser.add_argument("--json", action="store_true", help="Print JSON to stdout")
    args = parser.parse_args(argv)

    t0 = time.monotonic()
    result = run_all_benchmarks()
    elapsed = time.monotonic() - t0
    if elapsed > 60.0:
        raise RuntimeError(f"Benchmark exceeded 60s budget: {elapsed:.2f}s")

    text = json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.out:
        _atomic_write_text(Path(args.out), text)
    if args.json or not args.out:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
