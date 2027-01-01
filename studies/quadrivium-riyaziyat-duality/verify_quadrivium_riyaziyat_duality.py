#!/usr/bin/env python3
"""
Independent exact verifier for QuadriviumRiyaziyatDualityCore.lean.
Pure Python 3 standard library (`int`, `fractions.Fraction`). Zero floats, zero bare asserts.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
import sys


def factorize(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    x = abs(n)
    while d * d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def is_smooth(n: int, primes: set[int]) -> bool:
    if n == 0:
        return False
    x = abs(n)
    for p in primes:
        while x % p == 0:
            x //= p
    return x == 1


def verify_pillar_a() -> dict[str, object]:
    # 1. Norm multiplicativity on 100 pairs
    norm_ok = True
    for a1 in range(-4, 5):
        for a2 in range(-3, 4):
            b1, b2 = a1 + 2, 1 - a2
            re, im = a1 * b1 - a2 * b2, a1 * b2 + a2 * b1
            if re * re + im * im != (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2):
                norm_ok = False

    # 2. Finite smooth-hypotenuse restrictions up to p < 200
    triples_3smooth = 0
    triples_5smooth = []
    plimpton_total = 0
    plimpton_step1 = []
    for p in range(2, 200):
        for q in range(1, p):
            if math.gcd(p, q) != 1 or (p - q) % 2 == 0:
                continue
            a, b, c = p * p - q * q, 2 * p * q, p * p + q * q
            if is_smooth(c, {2, 3}):
                triples_3smooth += 1
            if is_smooth(c, {2, 3, 5}):
                triples_5smooth.append((a, b, c))
            if is_smooth(p, {2, 3, 5}) and is_smooth(q, {2, 3, 5}):
                plimpton_total += 1
                g = math.gcd(2 * p * q, p * p - q * q)
                nd, dd = (2 * p * q) // g, (p * p - q * q) // g
                if is_smooth(nd, {2, 3, 5}) and is_smooth(dd, {2, 3, 5}):
                    plimpton_step1.append((p, q, nd, dd))

    re_g, im_g = Fraction(3, 5), Fraction(4, 5)
    cr, ci = Fraction(1, 1), Fraction(0, 1)
    cyc = set()
    for _ in range(1, 10):
        cr, ci = cr * re_g - ci * im_g, cr * im_g + ci * re_g
        cyc.add((min(abs(cr.numerator), abs(ci.numerator)), max(abs(cr.numerator), abs(ci.numerator)), cr.denominator))
    all_cyclic = all((min(a, b), max(a, b), c) in cyc for (a, b, c) in triples_5smooth)

    # 3. All 4 step-1 Plimpton survivors hit 7 at step 2
    step2_all_div7 = True
    for p, q, nd, dd in plimpton_step1:
        p1, q1 = max(nd, dd), min(nd, dd)
        g2 = math.gcd(2 * p1 * q1, p1 * p1 - q1 * q1)
        b2 = (p1 * p1 - q1 * q1) // g2
        if b2 % 7 != 0:
            step2_all_div7 = False

    # 4. Exhaustive Mersenne prime circle-group extinction for l = 3, 7, 31
    mersenne = {}
    for r, ell in ((2, 3), (3, 7), (5, 31)):
        ok = True
        max_k = 0
        cnt = 0
        for p in range(1, ell):
            for q in range(1, ell):
                x, y = p, q
                hit = 0
                for k in range(1, r):
                    x, y = (x * x - y * y) % ell, (2 * x * y) % ell
                    if x == 0 and y != 0:
                        hit = k
                        break
                cnt += 1
                if hit == 0:
                    ok = False
                elif hit > max_k:
                    max_k = hit
        mersenne[str(ell)] = {"pairs": cnt, "all_hit": ok, "max_step": max_k}

    passed = (
        norm_ok
        and triples_3smooth == 0
        and len(triples_5smooth) == 6
        and all_cyclic
        and len(plimpton_step1) == 4
        and step2_all_div7
        and all(v["all_hit"] for v in mersenne.values())
    )
    return {
        "passed": passed,
        "norm_ok": norm_ok,
        "base2_12_triples": triples_3smooth,
        "base10_60_triples": len(triples_5smooth),
        "all_on_cyclic_gen": all_cyclic,
        "plimpton_pairs_lt200": plimpton_total,
        "plimpton_step1_survivors": len(plimpton_step1),
        "plimpton_step2_all_div7": step2_all_div7,
        "mersenne": mersenne,
    }


def verify_pillar_b() -> dict[str, object]:
    def det2M(a: int, b: int, c: int, lam: int) -> int:
        return (
            (-2 * lam) * (-(b + lam) * (b + lam))
            - a * (-c * (b + lam))
            + c * (a * (b + lam) - 2 * c)
        )

    def disc(A: int, B: int, C: int) -> int:
        return A * A * B * B - 4 * B * B * B - 4 * A * A * A * C - 27 * C * C + 18 * A * B * C

    mismatches = 0
    cubics = 0
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in (-3, -2, -1, 1, 2, 3):
                cubics += 1
                for lam in (-2, 0, 1, 3):
                    rf = lam**3 + 2 * b * lam**2 + (b * b + a * c) * lam + (a * b * c - c * c)
                    if det2M(a, b, c, lam) != 2 * rf:
                        mismatches += 1
                    # Parabola intersection check at x = 2
                    x = 2
                    y = x * x
                    q_val = (-lam) * x * x + a * x * y + y * y + c * x + (b + lam) * y
                    if q_val != x * (x**3 + a * x * x + b * x + c):
                        mismatches += 1
                if disc(2 * b, b * b + a * c, a * b * c - c * c) != c * c * disc(a, b, c):
                    mismatches += 1

    # Vieta resolvent factorization on 27 triples
    vieta_ok = True
    for r1 in (-2, 1, 3):
        for r2 in (-1, 2, 4):
            for r3 in (1, 3, 5):
                a = -(r1 + r2 + r3)
                b = r1 * r2 + r1 * r3 + r2 * r3
                c = -(r1 * r2 * r3)
                for lam in (-5, 0, 2):
                    rf = lam**3 + 2 * b * lam**2 + (b * b + a * c) * lam + (a * b * c - c * c)
                    fac = (lam - (r1 * r2 - b)) * (lam - (r1 * r3 - b)) * (lam - (r2 * r3 - b))
                    if rf != fac:
                        vieta_ok = False

    # Modern three-root quadrinomial x^3 + 11x = 6x^2 + 6
    a, b, c = -6, 11, -6
    pos_roots = [r for r in range(1, 10) if r**3 + a * r * r + b * r + c == 0]
    res_roots = [lam for lam in range(-20, 1) if lam**3 + 2 * b * lam**2 + (b * b + a * c) * lam + (a * b * c - c * c) == 0]
    quad_ok = (pos_roots == [1, 2, 3] and disc(a, b, c) == 4 and res_roots == [-9, -8, -5])

    passed = (mismatches == 0 and vieta_ok and quad_ok)
    return {
        "passed": passed,
        "cubics_tested": cubics,
        "mismatches": mismatches,
        "vieta_ok": vieta_ok,
        "quadrinomial_ok": quad_ok,
        "quadrinomial_pos_roots": pos_roots,
        "quadrinomial_resolvent_roots": res_roots,
    }


def verify_pillar_c() -> dict[str, object]:
    duality_ok = True
    m2_ok = True
    m3_ok = True
    m4_ok = True
    rich_m2_ok = True
    rich_m3_ok = True
    rich_m4_res_ok = True
    geom_ok = True

    for m in range(1, 7):
        for n in range(1, 25):
            L_th = sum(Fraction(k**m - (k - 1) ** m, n**m) * Fraction(k - 1, n) for k in range(1, n + 1))
            U_th = sum(Fraction(k**m - (k - 1) ** m, n**m) * Fraction(k, n) for k in range(1, n + 1))
            L_ha = Fraction(sum(k**m for k in range(0, n)), n ** (m + 1))
            U_ha = Fraction(sum(k**m for k in range(1, n + 1)), n ** (m + 1))
            if L_th + U_ha != 1 or U_th + L_ha != 1 or U_th - L_th != Fraction(1, n):
                duality_ok = False
            M = (L_th + U_th) / 2
            if m == 2 and M != Fraction(2, 3) - Fraction(1, 6 * n * n):
                m2_ok = False
            if m == 3 and M != Fraction(3, 4) - Fraction(1, 4 * n * n):
                m3_ok = False
            if m == 4 and M != Fraction(4, 5) - Fraction(1, 3 * n * n) + Fraction(1, 30 * n**4):
                m4_ok = False

    def mid_th(mv: int, nv: int) -> Fraction:
        L = sum(Fraction(k**mv - (k - 1) ** mv, nv**mv) * Fraction(k - 1, nv) for k in range(1, nv + 1))
        U = sum(Fraction(k**mv - (k - 1) ** mv, nv**mv) * Fraction(k, nv) for k in range(1, nv + 1))
        return (L + U) / 2

    for n in range(1, 15):
        if (4 * mid_th(2, 2 * n) - mid_th(2, n)) / 3 != Fraction(2, 3):
            rich_m2_ok = False
        if (4 * mid_th(3, 2 * n) - mid_th(3, n)) / 3 != Fraction(3, 4):
            rich_m3_ok = False
        r4 = (4 * mid_th(4, 2 * n) - mid_th(4, n)) / 3
        if r4 != Fraction(4, 5) - Fraction(1, 120 * n**4):
            rich_m4_res_ok = False

    for m in range(1, 6):
        for q in range(2, 8):
            for p in range(1, q):
                r = Fraction(p, q)
                U_f = (1 - r**m) / (1 - r ** (m + 1))
                L_f = r * U_f
                if not (L_f < Fraction(m, m + 1) < U_f):
                    geom_ok = False

    passed = all([duality_ok, m2_ok, m3_ok, m4_ok, rich_m2_ok, rich_m3_ok, rich_m4_res_ok, geom_ok])
    return {
        "passed": passed,
        "young_legendre_duality": duality_ok,
        "m2_midpoint_exact": m2_ok,
        "m3_midpoint_exact": m3_ok,
        "m4_bernoulli_B4_onset": m4_ok,
        "richardson_1step_m2": rich_m2_ok,
        "richardson_1step_m3": rich_m3_ok,
        "richardson_1step_m4_residual": rich_m4_res_ok,
        "geometric_squeeze": geom_ok,
    }


def main() -> int:
    pa = verify_pillar_a()
    pb = verify_pillar_b()
    pc = verify_pillar_c()
    all_ok = bool(pa["passed"] and pb["passed"] and pc["passed"])
    report = {
        "status": "PASS" if all_ok else "FAIL",
        "all_passed": all_ok,
        "pillar_a_circle_mersenne": pa,
        "pillar_b_khayyam_resolvent": pb,
        "pillar_c_thabit_haytham": pc,
    }
    print(json.dumps(report, sort_keys=True, indent=2))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
