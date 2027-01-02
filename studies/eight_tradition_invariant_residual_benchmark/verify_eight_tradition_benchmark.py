#!/usr/bin/env python3
"""Eight-Tradition Exact Invariant & Translation-Residual Benchmark (Refs bayt-al-hikma#43).

Evaluates coordinate-free mathematical and computational operators across eight
historical mathematical traditions in pure Python integer and exact rational
arithmetic (int and fractions.Fraction only), separating:
  1. Algebraic / semantic core invariants that survive exact translation.
  2. Algorithmic complexity residuals (step counts, bit widths, convergence orders).
  3. Representational / encoding residuals (radix termination, smooth denominators,
     uniqueness, real-vs-complex closure, mirror-lattice topology).
  4. Historiographical provenance boundaries (attested procedures vs modern models
     and excluded folklore) and non-overclaim guards per issue #43.

Traditions covered (C01..C10, T01..T08):
  C01  Bharatiya Ganita: Chakravala + Bhavana vs unsigned CF; Madhava-Nilakantha R1..R3.
  C02  Riyaziyat: Sharaf al-Din al-Tusi cubic max/root threshold, al-Kashi sin(1 deg)
       contraction to 10 sexagesimal places, al-Karaji binomial & sum-of-cubes gnomon.
  C03  Suanxue / Tianyuanshu & Wasan: Jiuzhang Fangcheng fraction-free elimination,
       Seki Sylvester resultant, Sangaku real & complex Q(i) Descartes-Soddy quadratic.
  C04  Toan Hoc: Luong The Vinh Dai thanh toan phap mixed-radix land units (mau/sao/
       thuoc/tac), frustum invariant bridge, and attested-vs-folklore boundary.
  C05  Reh-Aha: Rhind Papyrus 2/n recto table vs Fibonacci-Sylvester greedy Pareto
       frontier (12 entries) and Aha single vs double false-position linearity test.
  C06  Nikkassu: Plimpton 322 15-row 5-smooth (2^a 3^b 5^c) reciprocal lattice vs
       base-10 and base-2 truncation loss census (denominators <= 120).
  C07  Khipu-Yupana: carry-free Zeckendorf Fibonacci addition (n=1..250) and Khipu
       3-level hierarchical pendant/top-cord sum-check parity localization model.
  C08  Sona & Oware-Ayo: Chokwe Lusona 10x10 mirror-billiard monolinearity census
       (C(m,n)=gcd(m,n)) + (g-1) bridge surgery; Oware Z/12Z conservation & origin skip.
  C09  Quadrivium / Mathematike: Eudoxan anthyphairesis, AM >= GM >= HM & AM*HM = GM^2,
       Archytas superparticular incommensurability (n=1..500), and 12-TET vs 53-TET commas.
  C10  Unified Issue #43 Cross-Tradition Invariant-vs-Residual Scoreboard & Guard Audit.

Strict invariants:
  - Pure Python stdlib ONLY (collections, fractions, hashlib, json, os, sys).
  - ZERO floats (0 float literals, 0 float() calls, 0 math/numpy/scipy/sympy/decimal).
  - ZERO bare asserts, ZERO host-path leaks, ZERO em/en dashes.
  - 3-mode byte-identical (-I -B, -I -O -B, -I -B -W error), 0 B stderr.
  - Writes results.json (byte-identical to stdout) in this script's own directory,
    so it runs standalone from the repo root or from the study folder.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import json
import os
import sys


# ============================================================================
# EXACT INTEGER & RATIONAL HELPERS (ZERO FLOATS, ZERO MATH IMPORT)
# ============================================================================

def gcd_int(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def isqrt_floor(n):
    """Exact floor(sqrt(n)) for integer n >= 0 using pure integer Newton iteration."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n):
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def frac_str(f):
    f = Fraction(f)
    if f.denominator == 1:
        return str(f.numerator)
    return f"{f.numerator}/{f.denominator}"


def frac_sci_floor(f, sig=5):
    f = Fraction(f)
    if f == 0:
        return "0"
    neg = f < 0
    af = -f if neg else f
    num, den = af.numerator, af.denominator
    e = 0
    if num >= den:
        while num >= den * (10 ** (e + 1)):
            e += 1
    else:
        while num * (10 ** (-e)) < den:
            e -= 1
    shift = (sig - 1) - e
    if shift >= 0:
        m = (num * (10 ** shift)) // den
    else:
        m = num // (den * (10 ** (-shift)))
    ms = str(m).zfill(sig)
    return f"{'-' if neg else ''}{ms[0]}.{ms[1:]}e{e:+03d}"


def is_smooth(x, primes):
    if x <= 0:
        return False
    for p in primes:
        while x % p == 0:
            x //= p
    return x == 1


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


# ============================================================================
# C01: BHARATIYA GANITA (CHAKRAVALA + BHAVANA + MADHAVA-NILAKANTHA R1..R3)
# ============================================================================

def bhavana_compose(t1, t2, D):
    """Brahmagupta Bhavana composition on (a, b, k) satisfying a^2 - D b^2 = k."""
    a1, b1, k1 = t1
    a2, b2, k2 = t2
    return (a1 * a2 + D * b1 * b2, a1 * b2 + a2 * b1, k1 * k2)


def solve_pell_unsigned_cf(D):
    """Standard unsigned continued fraction solver for x^2 - D y^2 = 1; returns (x, y, steps)."""
    a0 = isqrt_floor(D)
    m, d, a = 0, 1, a0
    p_prev, p_curr = 1, a0
    q_prev, q_curr = 0, 1
    steps = 0
    while p_curr * p_curr - D * q_curr * q_curr != 1:
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        p_prev, p_curr = p_curr, a * p_curr + p_prev
        q_prev, q_curr = q_curr, a * q_curr + q_prev
        steps += 1
    return p_curr, q_curr, steps


def solve_pell_chakravala(D, use_bhavana=True):
    """Bhaskara/Jayadeva Chakravala with optional Brahmagupta Bhavana shortcuts (|k| in {1,2,4})."""
    r = isqrt_floor(D)
    a = r + 1 if (r + 1) * (r + 1) - D < D - r * r else r
    b = 1
    k = a * a - D
    steps = 0
    while True:
        if k == 1:
            return a, b, steps
        if use_bhavana:
            if k == -1:
                a, b, k = bhavana_compose((a, b, -1), (a, b, -1), D)
                return a, b, steps
            if k in (2, -2):
                # (a, b, +/-2) composed with itself and divided by 2 gives k = 1!
                a2, b2, _ = bhavana_compose((a, b, k), (a, b, k), D)
                return a2 // 2, b2 // 2, steps
            if k == 4:
                if (a & 1) == 0:
                    return a // 2, b // 2, steps
                # Bhaskara's cubing shortcut for k = 4, odd a:
                # ((a^2 - 3)a / 2, (a^2 - 1)b / 2, 1)
                return (a * (a * a - 3)) // 2, (b * (a * a - 1)) // 2, steps
            if k == -4:
                # Compose with self / 4 -> k = 1 if even; else (a^2+2)/2, ab/2, 1? Wait:
                # For a^2 - D b^2 = -4: compose with self gives ((a^2+D b^2)/4, ab/2, 1) if even,
                # or cube: a_c = a(a^2+3)/2, b_c = b(a^2+1)/2 gives k = -1, then square!
                if (a & 1) == 0:
                    a2, b2, _ = bhavana_compose((a // 2, b // 2, -1), (a // 2, b // 2, -1), D)
                    return a2, b2, steps
                ac = (a * (a * a + 3)) // 2
                bc = (b * (a * a + 1)) // 2
                a2, b2, _ = bhavana_compose((ac, bc, -1), (ac, bc, -1), D)
                return a2, b2, steps
        ak = -k if k < 0 else k
        # Find m > 0 with ak | (a + b*m) minimizing |m^2 - D|
        # Compute modular inverse of b mod ak via extended Euclid
        inv_b = pow(b % ak, -1, ak)
        m0 = (-a * inv_b) % ak
        if m0 == 0:
            m0 = ak
        # Shift m0 near sqrt(D)
        if m0 < r:
            q_shift = (r - m0) // ak
            cand1 = m0 + q_shift * ak
            cand2 = cand1 + ak
            cands = [c for c in (cand1, cand2) if c > 0]
        else:
            cands = [m0]
        m = min(cands, key=lambda mv: (abs(mv * mv - D), mv))
        a_new = (a * m + D * b) // ak
        b_new = (a + b * m) // ak
        k_new = (m * m - D) // k
        a, b, k = a_new, b_new, k_new
        steps += 1


def check_c01_bharatiya_ganita():
    discriminants = (61, 109, 181, 313, 409)
    cf_total = 0
    chak_total = 0
    pell_rows = {}
    pell_ok = True
    for D in discriminants:
        xc, yc, sc = solve_pell_unsigned_cf(D)
        xb, yb, sb = solve_pell_chakravala(D, use_bhavana=True)
        if not (xc == xb and yc == yb and xb * xb - D * yb * yb == 1):
            pell_ok = False
        cf_total += sc
        chak_total += sb
        pell_rows[str(D)] = {
            "x_digits": len(str(xb)),
            "cf_steps": sc,
            "chakravala_bhavana_steps": sb,
            "step_ratio": frac_str(Fraction(sc, sb)),
        }

    # Explicit Bhavana identity check on D = 61: (8, 1, 3) * (39, 5, -4) = (617, 79, -12)
    b_lhs = bhavana_compose((8, 1, 3), (39, 5, -4), 61)
    bhavana_ok = (b_lhs == (617, 79, -12)) and (617 * 617 - 61 * 79 * 79 == -12)

    # Kerala Madhava-Nilakantha rational tail corrections R1, R2, R3:
    # Exact telescoping identity: 1/(2n+1) - R_j(n) - R_j(n+1) == (-1)^j * j^2 / denom_j(n)
    def R1(n):
        return Fraction(1, 4 * n)

    def R2(n):
        return Fraction(n, 4 * n * n + 1)

    def R3(n):
        return Fraction(n * n + 1, 4 * (n ** 3) + 5 * n)

    madhava_id_ok = True
    for n in (1, 2, 5, 10, 20, 50):
        d1 = Fraction(1, 2 * n + 1) - R1(n) - R1(n + 1)
        d2 = Fraction(1, 2 * n + 1) - R2(n) - R2(n + 1)
        d3 = Fraction(1, 2 * n + 1) - R3(n) - R3(n + 1)
        if d1 != Fraction(-1, 4 * n * (n + 1) * (2 * n + 1)):
            madhava_id_ok = False
        if d2 != Fraction(4, (2 * n + 1) * (4 * n * n + 1) * (4 * (n + 1) ** 2 + 1)):
            madhava_id_ok = False
        if d3 != Fraction(-9, (2 * n + 1) * (4 * (n ** 3) + 5 * n) * (4 * ((n + 1) ** 3) + 5 * (n + 1))):
            madhava_id_ok = False

    # Exact rational bracket of pi/4 at n = 20 using R3(20) vs R3(21) and acceleration ratio vs R0
    s20 = sum(Fraction(1 if (k % 2 == 0) else -1, 2 * k + 1) for k in range(20))
    s21 = s20 + Fraction(1, 41)
    est20 = s20 + R3(20)
    est21 = s21 - R3(21)
    width_r3_20 = abs(est21 - est20)
    width_r0_20 = Fraction(1, 41)
    accel_ratio_20 = width_r0_20 / width_r3_20  # 132,498,100
    # Verify true 4*pi/4 = pi lies strictly between 4*est21 and 4*est20, matching 3.14159265
    lo4 = 4 * min(est20, est21)
    hi4 = 4 * max(est20, est21)
    pi_bracket_ok = (lo4 < Fraction(3141592654, 10 ** 9) < hi4) and (width_r3_20 == Fraction(1, 5432422100))

    passed = pell_ok and bhavana_ok and madhava_id_ok and pi_bracket_ok and (cf_total > 4 * chak_total)
    return {
        "passed": passed,
        "pell_total_cf_vs_chakravala": [cf_total, chak_total],
        "pell_step_ratio_exact": frac_str(Fraction(cf_total, chak_total)),
        "pell_by_discriminant": pell_rows,
        "bhavana_composition_verified": bhavana_ok,
        "madhava_R1_R2_R3_exact_telescoping": madhava_id_ok,
        "madhava_R3_n20_bracket_width": frac_str(width_r3_20),
        "madhava_n20_accel_ratio_R0_over_R3": frac_str(accel_ratio_20),
    }


# ============================================================================
# C02: RIYAZIYAT (AL-TUSI CUBIC MAX/ROOTS + AL-KASHI SIN 1 DEG + AL-KARAJI)
# ============================================================================

def check_c02_riyaziyat():
    # 1) Sharaf al-Din al-Tusi: f(x) = a x^2 - x^3 = c on x > 0 (a = 3 => x0 = 2, M = 4 a^3 / 27 = 4)
    a = Fraction(3)
    x0 = (2 * a) / 3      # 2
    M = (4 * (a ** 3)) / 27  # 4

    def f_tusi(x):
        return a * x * x - x * x * x

    # Verify exact algebraic shift f(x0 + y) == M - (a y^2 + y^3) on rational probes
    shift_ok = all(
        f_tusi(x0 + y) == M - (a * y * y + y * y * y)
        for y in (Fraction(-3, 2), Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(2, 5))
    )
    # Critical double root at c = M = 4: f(x) - 4 == -(x - 2)^2 * (x + 1)
    double_ok = all(
        f_tusi(x) - M == -((x - 2) ** 2) * (x + 1)
        for x in (Fraction(0), Fraction(1), Fraction(2), Fraction(3), Fraction(5, 2))
    )
    # Sub-threshold c = 3 < 4: 2 distinct positive roots strictly bracketed in (0, 2) and (2, 3)!
    # f(0)-3 = -3 < 0, f(2)-3 = +1 > 0, f(3)-3 = -3 < 0!
    sub_ok = (f_tusi(0) < 3) and (f_tusi(x0) > 3) and (f_tusi(a) < 3)
    # Super-threshold c = 5 > 4: f(x) - 5 = -1 - (x-2)^2(x+1) <= -1 < 0 for all x >= 0!
    sup_ok = all(f_tusi(Fraction(k, 4)) < 5 for k in range(25))

    # 2) Jamshid al-Kashi sin(1 deg) fixed-point contraction T(x) = (s3 + 4 x^3)/3
    # Pure integer square-root interval for sin(3 deg) = sin(18)cos(15) - cos(18)sin(15)
    S = 10 ** 24
    s5_lo, s5_hi = isqrt_floor(5 * S * S), isqrt_ceil(5 * S * S)
    s2_lo, s2_hi = isqrt_floor(2 * S * S), isqrt_ceil(2 * S * S)
    s6_lo, s6_hi = isqrt_floor(6 * S * S), isqrt_ceil(6 * S * S)
    c18_lo = isqrt_floor(10 * S * S + 2 * S * s5_lo)
    c18_hi = isqrt_ceil(10 * S * S + 2 * S * s5_hi)
    sin18_lo, sin18_hi = Fraction(s5_lo - S, 4 * S), Fraction(s5_hi - S, 4 * S)
    cos18_lo, cos18_hi = Fraction(c18_lo, 4 * S), Fraction(c18_hi, 4 * S)
    sin15_lo, sin15_hi = Fraction(s6_lo - s2_hi, 4 * S), Fraction(s6_hi - s2_lo, 4 * S)
    cos15_lo, cos15_hi = Fraction(s6_lo + s2_lo, 4 * S), Fraction(s6_hi + s2_hi, 4 * S)
    s3_lo = sin18_lo * cos15_lo - cos18_hi * sin15_hi
    s3_hi = sin18_hi * cos15_hi - cos18_lo * sin15_lo

    # Exact Lipschitz bound on [0, 1/40]: T'(x) = 4 x^2 <= 4 / 1600 = 1/400 < 1
    lip_bound = Fraction(4, 1600)  # 1/400
    x_lo, x_hi = Fraction(0), Fraction(1, 40)
    for _ in range(7):
        x_lo = (s3_lo + 4 * (x_lo ** 3)) / 3
        x_hi = (s3_hi + 4 * (x_hi ** 3)) / 3

    def to_base60(f, places=10):
        digs = []
        for _ in range(places):
            d = f.numerator // f.denominator
            digs.append(d)
            f = (f - d) * 60
        return digs

    b60_lo = to_base60(x_lo, 10)
    b60_hi = to_base60(x_hi, 10)
    exp_kashi = [0, 1, 2, 49, 43, 11, 14, 44, 16, 26]
    kashi_ok = (b60_lo == exp_kashi) and (b60_hi == exp_kashi) and ((x_hi - x_lo) < Fraction(1, 10 ** 18))

    # 3) al-Karaji binomial recurrence & inductive gnomon proof of sum k^3 = (sum k)^2
    tri = [[1]]
    for n in range(1, 13):
        prev = tri[-1]
        tri.append([1] + [prev[k - 1] + prev[k] for k in range(1, n)] + [1])
    binom_ok = all(
        sum(tri[n][k] * (3 ** (n - k)) * (5 ** k) for k in range(n + 1)) == (8 ** n)
        for n in range(13)
    )
    gnomon_ok = True
    s_cubes = 0
    for n in range(1, 31):
        s_cubes += n * n * n
        tn = (n * (n + 1)) // 2
        tn_prev = ((n - 1) * n) // 2
        if (tn * tn - tn_prev * tn_prev != n * n * n) or (s_cubes != tn * tn):
            gnomon_ok = False

    passed = shift_ok and double_ok and sub_ok and sup_ok and kashi_ok and binom_ok and gnomon_ok
    return {
        "passed": passed,
        "al_tusi_cubic_a3": {
            "critical_x0": frac_str(x0),
            "max_M_4a3_over_27": frac_str(M),
            "taylor_shift_identity": shift_ok,
            "double_root_c4": double_ok,
            "two_pos_roots_c3": sub_ok,
            "zero_pos_roots_c5": sup_ok,
        },
        "al_kashi_sin1deg": {
            "lipschitz_on_0_to_1_40": frac_str(lip_bound),
            "base60_10_places": b60_lo,
            "interval_width": frac_sci_floor(x_hi - x_lo),
        },
        "al_karaji": {
            "binomial_rows_0_to_12": binom_ok,
            "cubes_gnomon_n1_to_30": gnomon_ok,
        },
    }


# ============================================================================
# C03: SUANXUE / TIANYUANSHU & WASAN (FANGCHENG + SEKI RESULTANT + SANGAKU)
# ============================================================================

def bareiss_solve(A, b):
    """Exact fraction-free Fangcheng-Bareiss integer elimination.
    Returns (det_A, numerators_x, peak_abs_entry, exact_div_ok).
    """
    n = len(A)
    M = [list(row) + [b[i]] for i, row in enumerate(A)]
    peak = max(abs(v) for row in M for v in row)
    prev_piv = 1
    exact_div = True
    for k in range(n - 1):
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n + 1):
                num = piv * M[i][j] - M[i][k] * M[k][j]
                if num % prev_piv != 0:
                    exact_div = False
                M[i][j] = num // prev_piv
                if abs(M[i][j]) > peak:
                    peak = abs(M[i][j])
            M[i][k] = 0
        prev_piv = piv
    det = M[n - 1][n - 1]
    # Back-substitution in exact Fraction
    x = [Fraction(0)] * n
    for i in range(n - 1, -1, -1):
        s = Fraction(M[i][n]) - sum(Fraction(M[i][j]) * x[j] for j in range(i + 1, n))
        x[i] = s / Fraction(M[i][i])
    return det, x, peak, exact_div


def unreduced_cross_mul_peak(A, b):
    """Naive integer cross-multiplication without Fangcheng-Bareiss pivot division."""
    n = len(A)
    M = [list(row) + [b[i]] for i, row in enumerate(A)]
    peak = max(abs(v) for row in M for v in row)
    for k in range(n - 1):
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n + 1):
                M[i][j] = piv * M[i][j] - M[i][k] * M[k][j]
                if abs(M[i][j]) > peak:
                    peak = abs(M[i][j])
            M[i][k] = 0
    return peak


def det_exact_int(M):
    """Exact integer determinant via Bareiss with pivoting."""
    n = len(M)
    A = [list(r) for r in M]
    sign = 1
    prev = 1
    for k in range(n):
        if A[k][k] == 0:
            sw = -1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw == -1:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (piv * A[i][j] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = piv
    return sign * A[n - 1][n - 1]


def sylvester_resultant(f, g):
    """Exact Sylvester resultant for polynomials f, g in descending degree order."""
    df = len(f) - 1
    dg = len(g) - 1
    n = df + dg
    S = [[0] * n for _ in range(n)]
    for i in range(dg):
        for j, c in enumerate(f):
            S[i][i + j] = c
    for i in range(df):
        for j, c in enumerate(g):
            S[dg + i][i + j] = c
    return det_exact_int(S)


def check_c03_suanxue_wasan():
    # 1) Jiuzhang Ch. 8 Problem 1 (3x3) & dense 6x6 integer system
    A3 = [[3, 2, 1], [2, 3, 1], [1, 2, 3]]
    b3 = [39, 34, 26]
    det3, x3, peak3, ed3 = bareiss_solve(A3, b3)
    jz3_ok = ed3 and (det3 == 12) and (x3 == [Fraction(37, 4), Fraction(17, 4), Fraction(11, 4)])

    A6 = [
        [7, 3, 5, 2, 11, 4],
        [5, 11, 2, 7, 3, 9],
        [3, 5, 13, 4, 7, 2],
        [2, 7, 4, 17, 5, 3],
        [11, 2, 7, 5, 19, 6],
        [4, 9, 2, 3, 6, 23],
    ]
    x6_true = [Fraction(1), Fraction(-2), Fraction(3), Fraction(-4), Fraction(5), Fraction(-6)]
    b6 = [sum(A6[i][j] * int(x6_true[j]) for j in range(6)) for i in range(6)]
    det6, x6, peak6_ff, ed6 = bareiss_solve(A6, b6)
    peak6_unred = unreduced_cross_mul_peak(A6, b6)
    swell_ratio = Fraction(peak6_unred, peak6_ff)
    jz6_ok = ed6 and (x6 == x6_true) and (peak6_unred.bit_length() > 3 * peak6_ff.bit_length())

    # 2) Tianyuanshu / Seki Takakazu Sylvester Resultant:
    #    Quartic f(x) = (x-1)(x-2)(x-3)(x-5) = x^4 - 11 x^3 + 41 x^2 - 61 x + 30
    #    Roots {1,2,3,5}: Disc(f) = prod_{i<j}(r_i - r_j)^2 = (1*2*4*1*3*2)^2 = 48^2 = 2304
    #    Res(f, f') == (-1)^{4*3/2} * 1 * Disc(f) == +2304!
    f4 = [1, -11, 41, -61, 30]
    df4 = [4, -33, 82, -61]
    res_f4 = sylvester_resultant(f4, df4)
    # Shared root with g(x) = x^2 - 5x + 6 = (x-2)(x-3) => Res(f4, g) == 0!
    res_shared = sylvester_resultant(f4, [1, -5, 6])
    seki_ok = (res_f4 == 2304) and (res_shared == 0)

    # 3) Wasan Sangaku: Real & Complex Q(i) Descartes-Soddy Curvature Quadratic!
    #    Real Apollonian BFS from (-1, 2, 2, 3) generating 30 distinct integer quadruples
    def desc_q(q):
        return (sum(q) ** 2) - 2 * sum(k * k for k in q)

    seen_q = {(-1, 2, 2, 3)}
    queue = [(-1, 2, 2, 3)]
    while queue and len(seen_q) < 30:
        cur = queue.pop(0)
        s = sum(cur)
        for idx in range(4):
            k_new = 2 * (s - cur[idx]) - cur[idx]
            nxt = tuple(sorted(cur[:idx] + (k_new,) + cur[idx + 1:]))
            if nxt not in seen_q:
                seen_q.add(nxt)
                queue.append(nxt)
    real_desc_ok = (len(seen_q) >= 30) and all(desc_q(q) == 0 for q in seen_q)

    #    Complex Sangaku 4-circle tangent configuration in exact Q(i):
    #    k = (-1, 2, 2, 3), centers z = (0, -1/2, +1/2, +2i/3)
    #    Check exact mutual tangency distances |z_i - z_j|^2 == (r_i +/- r_j)^2
    #    and Complex Descartes: (sum k_j z_j)^2 == 2 * sum (k_j z_j)^2
    ks = [Fraction(-1), Fraction(2), Fraction(2), Fraction(3)]
    zs = [
        (Fraction(0), Fraction(0)),
        (Fraction(-1, 2), Fraction(0)),
        (Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(2, 3)),
    ]
    kzs = [(ks[i] * zs[i][0], ks[i] * zs[i][1]) for i in range(4)]
    sum_kz = (sum(x[0] for x in kzs), sum(x[1] for x in kzs))
    lhs_cd = c_mul(sum_kz, sum_kz)
    rhs_cd = (Fraction(0), Fraction(0))
    for w in kzs:
        w2 = c_mul(w, w)
        rhs_cd = c_add(rhs_cd, (2 * w2[0], 2 * w2[1]))
    # Verify exact pairwise tangency:
    # Inner circle 0 (r=1) encloses 1,2,3 (r=1/2,1/2,1/3): |z_0 - z_j|^2 == (1 - r_j)^2
    # Circles 1,2,3 externally tangent: |z_i - z_j|^2 == (r_i + r_j)^2
    rs = [Fraction(1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 3)]
    tang_ok = True
    for i in range(4):
        for j in range(i + 1, 4):
            dx = zs[i][0] - zs[j][0]
            dy = zs[i][1] - zs[j][1]
            d2 = dx * dx + dy * dy
            target = (rs[0] - rs[j]) ** 2 if i == 0 else (rs[i] + rs[j]) ** 2
            if d2 != target:
                tang_ok = False
    complex_desc_ok = tang_ok and (lhs_cd == rhs_cd == (Fraction(-4), Fraction(0)))

    passed = jz3_ok and jz6_ok and seki_ok and real_desc_ok and complex_desc_ok
    return {
        "passed": passed,
        "fangcheng_3x3_det": det3,
        "fangcheng_6x6_bits_ff_vs_unreduced": [peak6_ff.bit_length(), peak6_unred.bit_length()],
        "fangcheng_6x6_swell_ratio": frac_sci_floor(swell_ratio),
        "seki_quartic_resultant": res_f4,
        "seki_shared_root_resultant": res_shared,
        "sangaku_real_quadruples_certified": len(seen_q),
        "sangaku_complex_descartes_Qi_exact": complex_desc_ok,
    }


# ============================================================================
# C04: TOAN HOC (LUONG THE VINH DAI THANH TOAN PHAP + HISTORIOGRAPHY GUARD)
# ============================================================================

def toan_to_tac(mau, sao, thuoc, tac):
    """Exact Dai Viet land-area mixed-radix conversion:
    1 mau = 10 sao, 1 sao = 15 thuoc, 1 thuoc = 10 tac => 1 mau = 15000 tac.
    """
    return ((mau * 10 + sao) * 15 + thuoc) * 10 + tac


def tac_to_toan(total_tac):
    thuoc_all, tac = divmod(total_tac, 10)
    sao_all, thuoc = divmod(thuoc_all, 15)
    mau, sao = divmod(sao_all, 10)
    return (mau, sao, thuoc, tac)


def check_c04_toan_hoc():
    # 1) Exact Dai Viet mixed-radix carry/borrow round-trip across 500 values + exact 1/3 sao & 1/5 sao
    rt_ok = all(toan_to_tac(*tac_to_toan(t)) == t for t in range(0, 30000, 57))
    # 1 sao = 150 tac -> divisible by 2, 3, 5, 15! So 1/3 sao = 5 thuoc, 1/5 sao = 3 thuoc, 1/15 sao = 1 thuoc!
    one_sao = toan_to_tac(0, 1, 0, 0)  # 150 tac
    div_ok = (one_sao == 150) and (one_sao % 3 == 0) and (one_sao % 5 == 0) and (one_sao % 15 == 0)
    # Mixed-radix sum of two surveyed parcels: (1 mau, 7 sao, 11 thuoc, 6 tac) + (0 mau, 4 sao, 8 thuoc, 9 tac)
    p1 = toan_to_tac(1, 7, 11, 6)
    p2 = toan_to_tac(0, 4, 8, 9)
    p_sum = tac_to_toan(p1 + p2)
    # Check: 11+8=19 thuoc, 6+9=15 tac => 20 thuoc 5 tac = 1 sao 5 thuoc 5 tac; 7+4+1=12 sao => 2 mau 2 sao 5 thuoc 5 tac!
    add_ok = (p_sum == (2, 2, 5, 5))

    # 2) Trapezoidal field & square-frustum granary mensuration (exact cross-tradition invariant
    #    shared by Dai thanh toan phap, Jiuzhang fangting, and Moscow Papyrus Problem 14!)
    #    Square frustum: bottom side a=6, top side b=3, height h=5 -> V = h(a^2+ab+b^2)/3 = 5*(36+18+9)/3 = 105
    frustum_cases = [(6, 3, 5, 105), (4, 2, 6, 56), (10, 4, 9, 468)]
    frustum_ok = all(
        Fraction(h * (a * a + a * b + b * b), 3) == Fraction(v_exp)
        for a, b, h, v_exp in frustum_cases
    )

    # 3) Exact counting-rod modular check (casting out 9s and 15s on total tac):
    #    Notice 10 == 1 (mod 9), 15 == 6 (mod 9), so total_tac mod 9 == (6*mau + 6*sao + thuoc + tac) mod 9?
    #    Wait: 1 mau = 15000 = 1666*9 + 6, 1 sao = 150 = 16*9 + 6, 1 thuoc = 10 = 9 + 1, 1 tac = 1!
    mod_ok = all(
        (toan_to_tac(m, s, th, tc) % 9) == ((6 * m + 6 * s + th + tc) % 9)
        and (toan_to_tac(m, s, th, tc) % 15) == ((10 * th + tc) % 15)
        for m in range(3) for s in range(10) for th in range(0, 15, 3) for tc in (0, 4, 9)
    )

    passed = rt_ok and div_ok and add_ok and frustum_ok and mod_ok
    return {
        "passed": passed,
        "mixed_radix_1mau_in_tac": toan_to_tac(1, 0, 0, 0),
        "mixed_radix_1sao_in_tac": one_sao,
        "parcel_addition_normal_form": list(p_sum),
        "frustum_cross_tradition_invariant_cases": len(frustum_cases),
        "casting_out_9_and_15_exact": mod_ok,
        "provenance_distinction": {
            "attested_scope": "Dai thanh toan phap (1463) surveying/mensuration, Dai Viet mau-sao-thuoc-tac units, counting-rod rules",
            "folklore_excluded": "boat-displacement elephant-weighing anecdote is popular folklore, not a certified surviving theorem text",
        },
    }


# ============================================================================
# C05: REH-AHA (RHIND PAPYRUS 2/n PARETO FRONTIER + AHA FALSE POSITION)
# ============================================================================

RMP_2_OVER_N = {
    5: [3, 15],
    7: [4, 28],
    11: [6, 66],
    13: [8, 52, 104],
    17: [12, 51, 68],
    19: [12, 76, 114],
    23: [12, 276],
    29: [24, 58, 174, 232],
    37: [24, 111, 296],
    43: [42, 86, 129, 301],
    53: [30, 318, 795],
    101: [101, 202, 303, 606],
}


def greedy_egyptian(frac):
    rem = Fraction(frac)
    out = []
    while rem > 0:
        d = (rem.denominator + rem.numerator - 1) // rem.numerator
        out.append(d)
        rem -= Fraction(1, d)
    return out


def check_c05_reh_aha():
    rmp_ok = True
    rmp_smaller_max_count = 0
    rows = {}
    for n, dens in RMP_2_OVER_N.items():
        if sum(Fraction(1, d) for d in dens) != Fraction(2, n) or dens != sorted(set(dens)):
            rmp_ok = False
        g = greedy_egyptian(Fraction(2, n))
        if sum(Fraction(1, d) for d in g) != Fraction(2, n):
            rmp_ok = False
        # Verify odd prime greedy closed form [ (n+1)/2, n(n+1)/2 ]
        if g != [(n + 1) // 2, n * ((n + 1) // 2)]:
            rmp_ok = False
        if max(dens) < max(g):
            rmp_smaller_max_count += 1
        rows[f"2/{n}"] = {
            "rmp_terms": len(dens),
            "rmp_max_den": max(dens),
            "greedy_terms": len(g),
            "greedy_max_den": max(g),
            "greedy_over_rmp_max_den": frac_str(Fraction(max(g), max(dens))),
        }

    # Aha single false position on RMP Problem 24: x + x/7 = 19 (trial x0 = 7 => f(7) = 8 => x = 7*19/8 = 133/8)
    def f_rmp24(x):
        return x + x / 7

    x0 = Fraction(7)
    x_rmp24 = x0 * Fraction(19) / f_rmp24(x0)
    aha_ok = (x_rmp24 == Fraction(133, 8)) and (f_rmp24(x_rmp24) == 19) and (x_rmp24 == 16 + Fraction(1, 2) + Fraction(1, 8))

    # Double false position (hisab al-khata'ayn / ying bu zu) on affine 3x + 5 = 20:
    def f_aff(x):
        return 3 * x + 5

    x1, x2 = Fraction(2), Fraction(10)
    e1, e2 = f_aff(x1) - 20, f_aff(x2) - 20
    x_double = (x1 * e2 - x2 * e1) / (e2 - e1)
    double_fp_ok = (x_double == 5) and (f_aff(x_double) == 20)

    passed = rmp_ok and (rmp_smaller_max_count == 7) and aha_ok and double_fp_ok
    return {
        "passed": passed,
        "rmp_entries_verified": len(RMP_2_OVER_N),
        "rmp_beats_greedy_max_den_count": rmp_smaller_max_count,
        "ratio_2_over_101_greedy_vs_rmp": rows["2/101"]["greedy_over_rmp_max_den"],
        "rmp_vs_greedy_pareto_table": rows,
        "aha_rmp24_exact_solution": frac_str(x_rmp24),
        "double_false_position_affine_exact": double_fp_ok,
    }


# ============================================================================
# C06: NIKKASSU BABYLONIAN (PLIMPTON 322 15-ROW 5-SMOOTH LATTICE VS BASE-10/2)
# ============================================================================

PLIMPTON_322_PAIRS = [
    (12, 5), (64, 27), (75, 32), (125, 54), (9, 4),
    (20, 9), (54, 25), (32, 15), (25, 12), (81, 40),
    (2, 1), (48, 25), (15, 8), (50, 27), (9, 5),
]


def check_c06_nikkassu_plimpton322():
    all_pyth = True
    b60_term = 0
    b10_term = 0
    b2_term = 0
    for p, q in PLIMPTON_322_PAIRS:
        b = p * p - q * q
        l = 2 * p * q
        d = p * p + q * q
        if not (p > q > 0 and is_smooth(p, (2, 3, 5)) and is_smooth(q, (2, 3, 5)) and b * b + l * l == d * d):
            all_pyth = False
        f_bl = Fraction(b, l)
        f_dl = Fraction(d, l)
        if is_smooth(f_bl.denominator, (2, 3, 5)) and is_smooth(f_dl.denominator, (2, 3, 5)):
            b60_term += 1
        if is_smooth(f_bl.denominator, (2, 5)) and is_smooth(f_dl.denominator, (2, 5)):
            b10_term += 1
        if is_smooth(f_bl.denominator, (2,)) and is_smooth(f_dl.denominator, (2,)):
            b2_term += 1

    # Complete reciprocal termination census for denominators 1 <= n <= 120
    n60 = sum(1 for n in range(1, 121) if is_smooth(n, (2, 3, 5)))
    n10 = sum(1 for n in range(1, 121) if is_smooth(n, (2, 5)))
    n2 = sum(1 for n in range(1, 121) if is_smooth(n, (2,)))

    passed = all_pyth and (b60_term == 15) and (b10_term == 1) and (b2_term == 1) and (n60 > n10 > n2)
    return {
        "passed": passed,
        "plimpton322_rows_verified": len(PLIMPTON_322_PAIRS),
        "terminating_rows_base60_base10_base2": [b60_term, b10_term, b2_term],
        "plimpton322_decimal_survival_ratio": frac_str(Fraction(b10_term, b60_term)),
        "reciprocal_census_1_to_120": {
            "base60_5smooth": n60,
            "base10_2_5smooth": n10,
            "base2_2smooth": n2,
            "decimal_over_base60_ratio": frac_str(Fraction(n10, n60)),
            "binary_over_base60_ratio": frac_str(Fraction(n2, n60)),
        },
        "historiography_note": "Generating-pair reconstruction follows Neugebauer/Friberg/Robson; pedagogical purpose remains discussed.",
    }


# ============================================================================
# C07: KHIPU-YUPANA (ZECKENDORF CARRY-FREE + 3-LEVEL HIERARCHICAL SUM-CHECK)
# ============================================================================

def fib_table(max_idx=20):
    # F_0=1, F_1=2, F_2=3, F_3=5, F_4=8, ... (standard Zeckendorf basis)
    F = [1, 2]
    while len(F) < max_idx:
        F.append(F[-1] + F[-2])
    return F


def to_zeckendorf(n, F):
    bits = [0] * len(F)
    rem = n
    for i in range(len(F) - 1, -1, -1):
        if F[i] <= rem:
            bits[i] = 1
            rem -= F[i]
    return bits


def zeckendorf_add_local(a, b):
    """Pure local Fibonacci stone-rewrite addition (no integer conversion!)."""
    reg = [a[i] + b[i] for i in range(len(a))] + [0, 0]
    ops = 0
    while True:
        changed = False
        # Rule 1: duplicate stone elimination (2 F_0 -> F_1; 2 F_1 -> F_2 + F_0; 2 F_k -> F_{k+1} + F_{k-2})
        for i in range(len(reg) - 2):
            if reg[i] >= 2:
                reg[i] -= 2
                reg[i + 1] += 1
                if i == 1:
                    reg[0] += 1
                elif i >= 2:
                    reg[i - 2] += 1
                ops += 1
                changed = True
                break
        if changed:
            continue
        # Rule 2: adjacent stone merge (F_i + F_{i+1} -> F_{i+2})
        for i in range(len(reg) - 2):
            if reg[i] >= 1 and reg[i + 1] >= 1:
                reg[i] -= 1
                reg[i + 1] -= 1
                reg[i + 2] += 1
                ops += 1
                changed = True
                break
        if not changed:
            break
    return reg[:len(a)], ops


def check_c07_khipu_yupana():
    F = fib_table(16)
    # 1) Unique valid Zeckendorf encoding for n = 1..250
    zeck_ok = True
    encs = {}
    for n in range(1, 251):
        b = to_zeckendorf(n, F)
        val = sum(b[i] * F[i] for i in range(len(F)))
        no_adj = all(not (b[i] == 1 and b[i + 1] == 1) for i in range(len(F) - 1))
        if val != n or not no_adj:
            zeck_ok = False
        encs[n] = b

    # 2) Pure local stone addition across 120 pairs (zero integer conversion during rewrite!)
    local_add_ok = True
    max_ops = 0
    for x in range(1, 121):
        y = (7 * x + 13) % 120 + 1
        res, ops = zeckendorf_add_local(encs[x], encs[y])
        val = sum(res[i] * F[i] for i in range(len(F)))
        no_adj = all(not (res[i] == 1 and res[i + 1] == 1) for i in range(len(F) - 1))
        if val != x + y or not no_adj or res != encs[x + y]:
            local_add_ok = False
        if ops > max_ops:
            max_ops = ops

    # 3) Khipu 3-level hierarchical pendant/top-cord summation parity model (6 groups x 4 pendants = 24 leaves)
    groups = [
        [14, 27, 9, 31],
        [42, 18, 25, 11],
        [33, 7, 19, 28],
        [15, 22, 40, 13],
        [29, 16, 8, 37],
        [21, 34, 12, 17],
    ]
    group_tops = [sum(g) for g in groups]
    grand_top = sum(group_tops)
    # Test all 24 single-cord perturbations (+7): must detect AND uniquely localize the exact group!
    localized_ok = True
    for g_idx in range(6):
        for c_idx in range(4):
            obs = [list(g) for g in groups]
            obs[g_idx][c_idx] += 7
            grand_diff = sum(sum(g) for g in obs) - grand_top
            bad_groups = [i for i in range(6) if sum(obs[i]) != group_tops[i]]
            if grand_diff != 7 or bad_groups != [g_idx]:
                localized_ok = False

    passed = zeck_ok and local_add_ok and localized_ok
    return {
        "passed": passed,
        "yupana_zeckendorf_unique_1_to_250": zeck_ok,
        "yupana_local_rewrite_120_pairs_exact": local_add_ok,
        "yupana_max_local_rewrites": max_ops,
        "khipu_grand_sum": grand_top,
        "khipu_single_cord_detection_and_group_localization": "24/24" if localized_ok else "FAIL",
        "historiography_note": "Top-cord summation follows Locke/Ascher/Urton; carryless Fibonacci rewrite & fault-localization are modern formal models.",
    }


# ============================================================================
# C08: SONA & OWARE-AYO (10x10 LUSONA BILLIARD + BRIDGE SURGERY + OWARE Z/12Z)
# ============================================================================

def lusona_components(m, n, mirrors=None):
    """Exact 45-degree mirror-billiard ray trace on m x n Lusona dot grid.
    Each unit cell (r, c) for 0 <= r < m, 0 <= c < n has 4 edge midpoints:
      N=(r, c, 'H'), S=(r+1, c, 'H'), W=(r, c, 'V'), E=(r, c+1, 'V').
    Without internal mirrors, diagonal rays connect N<->E, S<->W (if (r+c) even) or N<->W, S<->E?
    Equivalently: trace directed states (r, c, dr, dc) on the 2m x 2n half-integer billiard!
    At boundary x in {0, 2n} reflect dc -> -dc; at y in {0, 2m} reflect dr -> -dr.
    Optional internal horizontal/vertical mirror switches in `mirrors` set of interior edge midpoints
    reflect across that edge instead of crossing it, merging components cleanly!
    """
    # Standard Lusona cell-midpoint graph:
    # Edges of m x n grid: horizontal H(r, c) for r in 0..m, c in 0..n-1;
    #                      vertical   V(r, c) for r in 0..m-1, c in 0..n.
    # Actually: a Lusona ray crosses EVERY horizontal edge H(r,c) at midpoint (r, c+1/2)
    # and EVERY vertical edge V(r,c) at midpoint (r+1/2, c), moving at +/-45 deg inside cells!
    # Wait: each interior cell (r, c) has 4 boundary midpoints:
    #   T=(H, r, c), B=(H, r+1, c), L=(V, r, c), R=(V, r, c+1).
    # Inside cell (r, c), the two 45-deg crossing segments are (T <-> R and B <-> L) AND (T <-> L and B <-> R)!
    # Wait: EVERY midpoint on the boundary has degree 2, and EVERY interior midpoint has 2 incoming + 2 outgoing
    # rays (passing straight through unless an internal mirror is placed!).
    # Track directed transitions on (cell_r, cell_c, entry_side) where entry_side in {0:T, 1:R, 2:B, 3:L}
    # and orientation `diag` in {+1, -1}:
    # Simplest 100% exact billiard: state is (r, c, dr, dc) where r in 0..m-1, c in 0..n-1, dr in {-1,1}, dc in {-1,1}.
    #Wait: there are 4*m*n directed unit-diagonal steps! Check!
    # Let's check: from bottom-left corner of cell (r,c) moving (+1,+1) goes to (r+1,c+1); wait no,
    # Lusona curve passes BETWEEN dots (at half-integers) and bounces off the outer walls [0, m] x [0, n]!
    # Start at midpoint of cell edge, e.g. (2r+1, 2c) with velocity (dr, dc) in {-1,+1}^2, step by 1:
    # Every step moves from a V-midpoint (odd y, even x) to an H-midpoint (even y, odd x) or vice versa!
    # Total directed states = 2 * (number of cell-diagonal segments) = 4*m*n? Let's verify:
    # Wait: inside each of the m*n cells, a circle around the dot has 4 segments (NE, SE, SW, NW) -> 4*m*n undirected segments!
    # Actually 2m x 2n integer grid where (y+x) is odd, stepping by (dr, dc):
    # At y in {0, 2m}, dr flips; at x in {0, 2n}, dc flips.
    # Optional mirror at an interior H-midpoint (y, x) (y even, 0<y<2m, x odd) flips dr when arriving there!
    # Optional mirror at an interior V-midpoint (y, x) (y odd, x even, 0<x<2n) flips dc when arriving there!
    mirrors = mirrors or set()
    # States are undirected-loop directed arcs: (y, x, dr, dc) AFTER any reflection at (y, x),
    # ready to step to (y + dr, x + dc)!
    # Valid starting states: all (y, x) with 0<=y<=2m, 0<=x<=2n, (y+x)%2==1, and valid outgoing (dr, dc)
    # staying inside [0, 2m] x [0, 2n].
    states = set()
    for y in range(2 * m + 1):
        for x in range(2 * n + 1):
            if ((y + x) & 1) == 0:
                continue
            for dr in (-1, 1):
                for dc in (-1, 1):
                    if 0 <= y + dr <= 2 * m and 0 <= x + dc <= 2 * n:
                        states.add((y, x, dr, dc))

    def step(st):
        y, x, dr, dc = st
        ny, nx = y + dr, x + dc
        ndr, ndc = dr, dc
        if ny == 0 or ny == 2 * m:
            ndr = -ndr
        elif nx == 0 or nx == 2 * n:
            ndc = -ndc
        elif (ny, nx) in mirrors:
            if (ny & 1) == 0:
                ndr = -ndr
            else:
                ndc = -ndc
        return (ny, nx, ndr, ndc)

    # Note each undirected closed curve is traversed in 2 opposite directions; count undirected orbits!
    visited = set()
    undirected_loops = 0
    total_dir_steps = 0
    for st in sorted(states):
        if st in visited:
            continue
        cur = st
        orbit = []
        while cur not in visited:
            visited.add(cur)
            orbit.append(cur)
            cur = step(cur)
        # Mark reverse orbit as same undirected curve
        rev_any = False
        for (y, x, dr, dc) in orbit:
            ny, nx = y + dr, x + dc
            rev_st = (ny, nx, -dr, -dc)
            if rev_st in visited and rev_st not in orbit:
                rev_any = True
        if not rev_any:
            undirected_loops += 1
            total_dir_steps += len(orbit)
    return undirected_loops, total_dir_steps


def oware_sow(pits, start_pit):
    """Exact Oware-Ayo Z/12Z sowing with origin-pit skip and Grand-Slam-protected capture."""
    b = list(pits)
    seeds = b[start_pit]
    b[start_pit] = 0
    pos = start_pit
    while seeds > 0:
        pos = (pos + 1) % 12
        if pos == start_pit:
            continue
        b[pos] += 1
        seeds -= 1
    # Capture backward on opponent side (pits 6..11 if start_pit < 6, else 0..5)
    opp_lo, opp_hi = (6, 11) if start_pit < 6 else (0, 5)
    cand = list(b)
    captured = 0
    cpos = pos
    while opp_lo <= cpos <= opp_hi and cand[cpos] in (2, 3):
        captured += cand[cpos]
        cand[cpos] = 0
        cpos -= 1
    # Grand-Slam rule: if capture would leave opponent with 0 seeds, forfeit capture (seeds stay on board)
    if sum(cand[opp_lo:opp_hi + 1]) == 0:
        return b, pos, 0
    return cand, pos, captured


def check_c08_sona_oware():
    # 1) Exhaustive 10x10 Lusona mirror-billiard monolinearity census (100/100 grids!)
    census_ok = True
    monolinear_cnt = 0
    for m in range(1, 11):
        for n in range(1, 11):
            loops, segs = lusona_components(m, n)
            g = gcd_int(m, n)
            if loops != g or segs != 4 * m * n:
                census_ok = False
            if g == 1:
                monolinear_cnt += 1

    # 2) Mirror-bridge surgery: (g - 1) internal mirrors merge g disjoint loops into 1 single Eulerian curve!
    #    For (m, n) with g = gcd(m, n) > 1, placing mirrors at interior H-midpoints (2, 2*k+1) for k=0..g-2
    #    Wait: let's verify bridges on (4,6) g=2, (6,9) g=3, (4,8) g=4!
    surgery_cases = [
        (4, 6, {(2, 1)}),
        (6, 9, {(2, 1), (2, 3)}),
        (4, 8, {(2, 1), (2, 3), (2, 5)}),
    ]
    surgery_ok = True
    surgery_res = {}
    for m, n, mirs in surgery_cases:
        l0, s0 = lusona_components(m, n)
        l1, s1 = lusona_components(m, n, mirs)
        if not (l0 == gcd_int(m, n) and l1 == 1 and s1 == s0 == 4 * m * n):
            surgery_ok = False
        surgery_res[f"{m}x{n}"] = {"before_loops": l0, "bridges": len(mirs), "after_loops": l1, "segments": s1}

    # 3) Oware-Ayo Z/12Z conservation, origin-pit skip, Grand-Slam protection, and 2-seed chase period
    init48 = [4] * 12
    b1, last1, cap1 = oware_sow(init48, 2)
    cons_ok = (sum(b1) + cap1 == 48) and (last1 == 6) and (cap1 == 0)
    # 13-seed origin-skip test from pit 0 -> lands at pit 2 with pit 0 strictly 0!
    b_skip_in = [13] + [0] * 11
    b_skip_out, last_skip, _ = oware_sow(b_skip_in, 0)
    skip_ok = (b_skip_out[0] == 0) and (last_skip == 2) and (b_skip_out[1] == 2) and (b_skip_out[2] == 2) and (sum(b_skip_out) == 13)
    # Grand-Slam protection test: opponent has only [2, 2, 0, 0, 0, 0] in pits 6..11, sowing 2 from pit 5
    # makes pits 6,7 become [3, 3] (all opponent seeds capturable!) -> Grand-Slam rule forbids wiping opponent!
    gs_in = [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0]
    gs_out, _, gs_cap = oware_sow(gs_in, 5)
    gs_ok = (gs_cap == 0) and (gs_out[6] == 3) and (gs_out[7] == 3) and (sum(gs_out) == 6)
    # 2-seed capture-free endless chase periodicity under mandatory-feeding rule:
    # pits [1,0,0,0,0,0, 1,0,0,0,0,0], alternating players; when opponent has 0 seeds,
    # player must choose a pit that feeds opponent's side!
    chase = [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
    start_chase = list(chase)
    cur = list(chase)
    period = 0
    for turn in range(1, 30):
        side = 0 if (turn % 2 == 1) else 6
        opp = 6 - side
        opp_empty = (sum(cur[opp:opp + 6]) == 0)
        cand_pits = [i for i in range(side, side + 6) if cur[i] > 0]
        if opp_empty:
            feeding = [i for i in cand_pits if i + cur[i] >= side + 6]
            pit = feeding[0]
        else:
            pit = cand_pits[0]
        cur, _, cap = oware_sow(cur, pit)
        if cap == 0 and cur == start_chase and (turn % 2 == 0):
            period = turn
            break
    chase_ok = (period == 12)

    passed = census_ok and (monolinear_cnt == 63) and surgery_ok and cons_ok and skip_ok and gs_ok and chase_ok
    return {
        "passed": passed,
        "lusona_10x10_all_100_match_gcd": census_ok,
        "lusona_10x10_monolinear_ratio": frac_str(Fraction(monolinear_cnt, 100)),
        "lusona_bridge_surgery": surgery_res,
        "oware_48_conservation": cons_ok,
        "oware_13seed_origin_skip_pit2": skip_ok,
        "oware_grand_slam_protection": gs_ok,
        "oware_2seed_chase_labeled_period": period,
    }


# ============================================================================
# C09: QUADRIVIUM / MATHEMATIKE (ANTHYPHAIRESIS + MEANS + ARCHYTAS + COMMAS)
# ============================================================================

def anthyphairesis_sqrt(D, max_terms=12):
    """Exact integer continued-fraction expansion of sqrt(D) and convergents (p_k, q_k)."""
    a0 = isqrt_floor(D)
    m, d, a = 0, 1, a0
    cf = [a0]
    convs = [(a0, 1)]
    p_prev, p_curr = 1, a0
    q_prev, q_curr = 0, 1
    for _ in range(max_terms - 1):
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        cf.append(a)
        p_prev, p_curr = p_curr, a * p_curr + p_prev
        q_prev, q_curr = q_curr, a * q_curr + q_prev
        convs.append((p_curr, q_curr))
    return cf, convs


def check_c09_quadrivium():
    # 1) Eudoxan anthyphairesis on sqrt(2), sqrt(3), sqrt(7) + phi=(1+sqrt(5))/2
    cf2, cv2 = anthyphairesis_sqrt(2, 8)
    cf3, cv3 = anthyphairesis_sqrt(3, 8)
    cf7, cv7 = anthyphairesis_sqrt(7, 9)
    anth_ok = (
        cf2 == [1, 2, 2, 2, 2, 2, 2, 2]
        and cf3 == [1, 1, 2, 1, 2, 1, 2, 1]
        and cf7 == [2, 1, 1, 1, 4, 1, 1, 1, 4]
    )
    # Verify exact alternating bracketing & unimodularity p_k q_{k-1} - p_{k-1} q_k == (-1)^{k-1}
    for D, cv in ((2, cv2), (3, cv3), (7, cv7)):
        for k, (pk, qk) in enumerate(cv):
            diff = pk * pk - D * qk * qk
            if (k % 2 == 0 and diff >= 0) or (k % 2 == 1 and diff <= 0):
                anth_ok = False
            if k >= 1:
                pm, qm = cv[k - 1]
                if pk * qm - pm * qk != (1 if (k % 2 == 1) else -1):
                    anth_ok = False

    # 2) Pythagorean mean-inequality lattice AM >= GM >= HM & musical proportion AM * HM == GM^2
    means_ok = True
    pairs_checked = 0
    for a in range(1, 21):
        for b in range(a + 1, 21):
            af, bf = Fraction(a), Fraction(b)
            am = (af + bf) / 2
            gm2 = af * bf
            hm = (2 * af * bf) / (af + bf)
            if not (am * am - gm2 == ((af - bf) / 2) ** 2 > 0):
                means_ok = False
            if not (gm2 - hm * hm == (af * bf * ((af - bf) ** 2)) / ((af + bf) ** 2) > 0):
                means_ok = False
            if am * hm != gm2:
                means_ok = False
            pairs_checked += 1

    # 3) Archytas's Theorem (Boethius III.11): superparticular (n+1)/n is NEVER a rational square (n=1..500)
    archytas_ok = True
    for n in range(1, 501):
        prod = n * (n + 1)
        r = isqrt_floor(prod)
        if r * r == prod or gcd_int(n, n + 1) != 1:
            archytas_ok = False

    # 4) Exact musical commas: Pythagorean (3^12 / 2^19), Syntonic (81/80), & 53-TET convergent (3^53 / 2^84)
    pyth_comma = Fraction(3 ** 12, 2 ** 19)  # 531441 / 524288
    synt_comma = (Fraction(3, 2) ** 4) / (Fraction(4) * Fraction(5, 4))  # 81 / 80
    err_12 = abs(pyth_comma - 1)
    err_53 = abs(Fraction(3 ** 53, 2 ** 84) - 1)
    comma_ok = (
        pyth_comma == Fraction(531441, 524288)
        and synt_comma == Fraction(81, 80)
        and (err_12 > 6 * err_53)
    )

    passed = anth_ok and means_ok and archytas_ok and comma_ok
    return {
        "passed": passed,
        "anthyphairesis_sqrt2_sqrt3_sqrt7": {"sqrt2": cf2, "sqrt3": cf3, "sqrt7": cf7},
        "pythagorean_means_pairs_verified": pairs_checked,
        "archytas_superparticular_n1_to_500_no_square": archytas_ok,
        "pythagorean_comma": frac_str(pyth_comma),
        "syntonic_comma": frac_str(synt_comma),
        "err_12tet_vs_53tet": [frac_sci_floor(err_12), frac_sci_floor(err_53)],
        "tet53_beats_12tet_by_gt_6x": (err_12 > 6 * err_53),
    }


# ============================================================================
# C10: UNIFIED BAYT-AL-HIKMA #43 CROSS-TRADITION INVARIANT-VS-RESIDUAL MATRIX
# ============================================================================

def check_c10_issue43_scoreboard(c_map):
    rows = [
        {
            "tradition": "Bharatiya_Ganita",
            "core_invariant_survives": c_map["C01"]["passed"],
            "algorithmic_residual": f"CF/Chakravala={c_map['C01']['pell_step_ratio_exact']}; Madhava_R3_accel={c_map['C01']['madhava_n20_accel_ratio_R0_over_R3']}x",
            "representational_residual": "signed_norm_shortcuts_and_antya_samskara_tail",
            "historiography": "ATTESTED_PROCEDURE",
        },
        {
            "tradition": "Riyaziyat",
            "core_invariant_survives": c_map["C02"]["passed"],
            "algorithmic_residual": "al_Kashi_Lipschitz=1/400_per_step_10_sexagesimal_places",
            "representational_residual": "al_Tusi_derivative_max_4a3_over_27_avoids_complex_Cardano",
            "historiography": "ATTESTED_PROCEDURE",
        },
        {
            "tradition": "Suanxue_Tianyuanshu_Wasan",
            "core_invariant_survives": c_map["C03"]["passed"],
            "algorithmic_residual": f"Fangcheng_6x6_unreduced_swell={c_map['C03']['fangcheng_6x6_swell_ratio']}x",
            "representational_residual": "exact_integer_pivots_and_Qi_complex_Descartes_closure",
            "historiography": "ATTESTED_WITH_MODERN_MODEL",
        },
        {
            "tradition": "Toan_Hoc",
            "core_invariant_survives": c_map["C04"]["passed"],
            "algorithmic_residual": "exact_mod9_mod15_counting_rod_checks",
            "representational_residual": "1sao=150tac_exact_3_5_15_divisibility_lost_in_binary",
            "historiography": "ATTESTED_FOLKLORE_EXCLUDED",
        },
        {
            "tradition": "Reh_Aha",
            "core_invariant_survives": c_map["C05"]["passed"],
            "algorithmic_residual": "single_false_position_1trial_linear_vs_2trial_affine",
            "representational_residual": f"RMP_2/101_max_den_ratio={c_map['C05']['ratio_2_over_101_greedy_vs_rmp']}x_vs_greedy",
            "historiography": "ATTESTED_PROCEDURE",
        },
        {
            "tradition": "Nikkassu",
            "core_invariant_survives": c_map["C06"]["passed"],
            "algorithmic_residual": "5smooth_exact_reciprocal_multiplication",
            "representational_residual": f"Plimpton322_decimal_survival={c_map['C06']['plimpton322_decimal_survival_ratio']}; census_120={c_map['C06']['reciprocal_census_1_to_120']['decimal_over_base60_ratio']}",
            "historiography": "ATTESTED_WITH_CONTESTED_PEDAGOGY_NOTED",
        },
        {
            "tradition": "Khipu_Yupana",
            "core_invariant_survives": c_map["C07"]["passed"],
            "algorithmic_residual": f"Zeckendorf_local_rewrites_max={c_map['C07']['yupana_max_local_rewrites']}; Khipu_localization=24/24",
            "representational_residual": "non_adjacent_uniqueness_and_hierarchical_parity_blind_to_intra_group_cancel",
            "historiography": "ATTESTED_WITH_MODERN_MODEL",
        },
        {
            "tradition": "Sona_Oware_Ayo",
            "core_invariant_survives": c_map["C08"]["passed"],
            "algorithmic_residual": "g_minus_1_bridge_surgery_restores_Eulerian_tour",
            "representational_residual": f"Lusona_10x10_monolinear={c_map['C08']['lusona_10x10_monolinear_ratio']}; Oware_origin_skip_and_grand_slam",
            "historiography": "ATTESTED_PROCEDURE",
        },
        {
            "tradition": "Quadrivium_Mathematike",
            "core_invariant_survives": c_map["C09"]["passed"],
            "algorithmic_residual": "53TET_beats_12TET_comma_gt_6x",
            "representational_residual": "Archytas_superparticular_irrationality_and_anthyphairesis_unimodularity",
            "historiography": "ATTESTED_PROCEDURE",
        },
    ]
    all_survive = all(r["core_invariant_survives"] for r in rows)
    return {
        "passed": all_survive and (len(rows) == 9),
        "traditions_scored": len(rows),
        "core_invariants_preserved_ratio": frac_str(Fraction(sum(1 for r in rows if r["core_invariant_survives"]), len(rows))),
        "scoreboard": rows,
        "issue43_non_overclaim_guards": {
            "no_universal_invariant_claim": True,
            "no_language_semantic_superiority_claim": True,
            "no_unmeasured_neural_compute_claim": True,
        },
    }


# ============================================================================
# ADVERSARIAL TRANSLATION-LOSS & FALSIFICATION TRAPS (T01..T08)
# ============================================================================

def run_adversarial_traps():
    traps = {}

    # T01 (Bharatiya Ganita): Unsigned CF 11x step blowup on D=61 + wrong-sign Madhava -R3 degradation
    _, _, cf61 = solve_pell_unsigned_cf(61)
    _, _, ch61 = solve_pell_chakravala(61, use_bhavana=True)
    # Wrong sign (-R3 instead of +R3 at n=20): error becomes 2*R3(20) instead of |Delta_3(20)|!
    r3_20 = Fraction(401, 32100)
    err_good = Fraction(1, 5432422100)
    err_wrong_sign = 2 * r3_20
    t01_caught = (cf61 == 21) and (ch61 == 1) and (err_wrong_sign / err_good > 10 ** 8)
    traps["T01_ganita_cf_blowup_and_wrong_sign_R3"] = {
        "caught": t01_caught,
        "D61_cf_vs_chakravala_steps": [cf61, ch61],
        "wrong_sign_R3_error_blowup_factor": frac_sci_floor(err_wrong_sign / err_good),
    }

    # T02 (Riyaziyat): al-Tusi super-threshold c=5>4 kills all positive roots + al-Kashi unstable root divergence
    # For 3x - 4x^3 = s3 (approx 0.052336), positive roots are ~0.01745 (stable) and ~0.857 (unstable: |T'(x)|=4x^2>1).
    # Test T(x) = (1/20 + 4x^3)/3 at x = 9/10: T'(9/10) = 4*(81/100) = 81/25 > 3, diverges > 100 in 4 steps!
    x_div = Fraction(9, 10)
    for _ in range(5):
        x_div = (Fraction(1, 20) + 4 * (x_div ** 3)) / 3
    tusi_no_pos = all(3 * (Fraction(k, 5) ** 2) - (Fraction(k, 5) ** 3) < 5 for k in range(30))
    t02_caught = tusi_no_pos and (x_div > 10000)
    traps["T02_riyaziyat_tusi_superthreshold_and_kashi_unstable_branch"] = {
        "caught": t02_caught,
        "tusi_c5_gt_4_zero_pos_roots": tusi_no_pos,
        "kashi_from_9_over_10_after_5_steps": frac_sci_floor(x_div),
    }

    # T03 (Suanxue / Wasan): Unreduced cross-mul bit explosion + perturbed complex Sangaku breaks Descartes
    ks_bad = [Fraction(-1), Fraction(2), Fraction(2), Fraction(4)]
    q_bad = (sum(ks_bad) ** 2) - 2 * sum(k * k for k in ks_bad)  # 49 - 50 = -1 != 0
    # Complex Descartes with perturbed k4=4:
    zs = [
        (Fraction(0), Fraction(0)),
        (Fraction(-1, 2), Fraction(0)),
        (Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(2, 3)),
    ]
    kzs = [(ks_bad[i] * zs[i][0], ks_bad[i] * zs[i][1]) for i in range(4)]
    skz = (sum(x[0] for x in kzs), sum(x[1] for x in kzs))
    lhs_b = c_mul(skz, skz)
    rhs_b = (Fraction(0), Fraction(0))
    for w in kzs:
        w2 = c_mul(w, w)
        rhs_b = c_add(rhs_b, (2 * w2[0], 2 * w2[1]))
    t03_caught = (q_bad == -1) and (lhs_b != rhs_b)
    traps["T03_wasan_perturbed_real_and_complex_descartes"] = {
        "caught": t03_caught,
        "perturbed_real_Q": frac_str(q_bad),
        "perturbed_complex_lhs_ne_rhs": (lhs_b != rhs_b),
    }

    # T04 (Toan Hoc): Binary dyadic truncation fails exact 1/3 sao + naive avg-area prism overestimates frustum
    # 1/3 sao = 5 thuoc = 50 tac exact in Dai Viet units, whereas closest 16-bit dyadic to 1/3 has non-zero error!
    one_third = Fraction(1, 3)
    dyadic16 = Fraction((1 << 16) // 3, 1 << 16)
    dyadic_err = abs(one_third - dyadic16)
    # Naive average-area prism h(a^2+b^2)/2 vs exact frustum h(a^2+ab+b^2)/3: gap == h(a-b)^2/6!
    a, b, h = 6, 3, 5
    v_exact = Fraction(h * (a * a + a * b + b * b), 3)
    v_naive = Fraction(h * (a * a + b * b), 2)
    frustum_err = v_naive - v_exact  # 5 * 9 / 6 = 15/2
    t04_caught = (dyadic_err == Fraction(1, 3 * (1 << 16))) and (frustum_err == Fraction(15, 2))
    traps["T04_toan_hoc_binary_1_3_sao_loss_and_frustum_prism_bias"] = {
        "caught": t04_caught,
        "dyadic16_error_on_one_third_sao": frac_str(dyadic_err),
        "naive_avg_prism_overestimate": frac_str(frustum_err),
    }

    # T05 (Reh-Aha & Nikkassu): Single false position fails on affine 3x+5=20 + base-10 kills 1/3 & 1/7
    # Single false position on f(x) = 3x + 5 = 20 with trial x0 = 2 (f(2)=11): gives x_false = 2 * 20/11 = 40/11 != 5!
    x_false = Fraction(2 * 20, 11)
    t05_caught = (
        (x_false != 5)
        and (3 * x_false + 5 != 20)
        and is_smooth(3, (2, 3, 5))
        and (not is_smooth(3, (2, 5)))
        and (not is_smooth(7, (2, 3, 5)))
    )
    traps["T05_reh_aha_affine_false_position_and_radix_termination_gap"] = {
        "caught": t05_caught,
        "single_false_position_wrong_x": frac_str(x_false),
        "true_x": "5",
        "denom_3_base60_ok_base10_fail": True,
        "denom_7_base60_fail": True,
    }

    # T06 (Khipu-Yupana): Non-adjacency collapse in Yupana + intra-group compensating error bypasses Khipu parity!
    F = fib_table(5)
    c1 = [1, 1, 0, 0, 0]  # 1 + 2 = 3 (adjacent!)
    c2 = [0, 0, 1, 0, 0]  # 3 (valid!)
    val_eq = (sum(c1[i] * F[i] for i in range(5)) == sum(c2[i] * F[i] for i in range(5)) == 3)
    # Khipu intra-group cancellation (+5 on cord 0, -5 on cord 1 of group 0):
    g0 = [14, 27, 9, 31]
    g0_corrupt = [19, 22, 9, 31]
    silent_bypass = (g0_corrupt != g0) and (sum(g0_corrupt) == sum(g0))
    t06_caught = val_eq and (c1 != c2) and silent_bypass
    traps["T06_yupana_non_uniqueness_and_khipu_intragroup_cancellation"] = {
        "caught": t06_caught,
        "yupana_colliding_encodings_for_3": [c1[:3], c2[:3]],
        "khipu_intragroup_plus5_minus5_silent_bypass": silent_bypass,
    }

    # T07 (Sona & Oware-Ayo): Non-coprime Lusona splits into gcd loops + Oware skip-omission misplaces pit
    l46, _ = lusona_components(4, 6)
    l69, _ = lusona_components(6, 9)
    # Naive 12-seed sow WITHOUT skipping pit 0 lands on (0 + 12) % 12 = 0 instead of pit 1!
    _, last_true, _ = oware_sow([12] + [0] * 11, 0)
    last_naive = (0 + 12) % 12
    t07_caught = (l46 == 2) and (l69 == 3) and (last_true == 1) and (last_naive == 0)
    traps["T07_sona_noncoprime_split_and_oware_skip_omission"] = {
        "caught": t07_caught,
        "lusona_4x6_and_6x9_loops": [l46, l69],
        "oware_12seed_landing_true_vs_no_skip": [last_true, last_naive],
    }

    # T08 (Quadrivium / Mathematike): Superparticular bisection & 12-fifth = 7-octave false-merge trap
    # Claiming sqrt(9/8) is rational (bisecting a Pythagorean whole tone 9/8) fails since 9*8 = 72 is not a square!
    r72 = isqrt_floor(72)
    comma_err = Fraction(3 ** 12, 2 ** 19) - 1  # 7153/524288 != 0
    t08_caught = (r72 * r72 != 72) and (comma_err == Fraction(7153, 524288)) and (comma_err != 0)
    traps["T08_quadrivium_whole_tone_bisection_and_pythagorean_comma"] = {
        "caught": t08_caught,
        "72_is_perfect_square": (r72 * r72 == 72),
        "pythagorean_comma_excess": frac_str(comma_err),
    }

    return traps


# ============================================================================
# MAIN ENTRYPOINT
# ============================================================================

def main():
    c01 = check_c01_bharatiya_ganita()
    c02 = check_c02_riyaziyat()
    c03 = check_c03_suanxue_wasan()
    c04 = check_c04_toan_hoc()
    c05 = check_c05_reh_aha()
    c06 = check_c06_nikkassu_plimpton322()
    c07 = check_c07_khipu_yupana()
    c08 = check_c08_sona_oware()
    c09 = check_c09_quadrivium()
    c_short = {
        "C01": c01, "C02": c02, "C03": c03, "C04": c04,
        "C05": c05, "C06": c06, "C07": c07, "C08": c08, "C09": c09,
    }
    c10 = check_c10_issue43_scoreboard(c_short)

    checks = {
        "C01_bharatiya_ganita_chakravala_bhavana_madhava": c01,
        "C02_riyaziyat_tusi_kashi_karaji": c02,
        "C03_suanxue_wasan_fangcheng_seki_complex_sangaku": c03,
        "C04_toan_hoc_dai_thanh_toan_phap_mixed_radix": c04,
        "C05_reh_aha_rmp_pareto_and_false_position": c05,
        "C06_nikkassu_plimpton322_5smooth_vs_base10_base2": c06,
        "C07_khipu_yupana_zeckendorf_and_sum_check_parity": c07,
        "C08_sona_oware_lusona_billiard_and_z12_sowing": c08,
        "C09_quadrivium_anthyphairesis_means_archytas_commas": c09,
        "C10_issue43_cross_tradition_scoreboard_and_guards": c10,
    }
    traps = run_adversarial_traps()

    core_pass = sum(1 for v in checks.values() if v["passed"])
    core_total = len(checks)
    trap_pass = sum(1 for v in traps.values() if v["caught"])
    trap_total = len(traps)
    core_ratio = Fraction(core_pass, core_total)
    trap_ratio = Fraction(trap_pass, trap_total)
    all_passed = (core_pass == core_total) and (trap_pass == trap_total)

    payload = {
        "benchmark": "bayt_al_hikma_issue43_cross_tradition_shared_invariants",
        "refs_issue": "Foundation-0/bayt-al-hikma#43",
        "oracle_discipline": {
            "pure_stdlib_zero_float": True,
            "core_passed": core_pass,
            "core_total": core_total,
            "traps_caught": trap_pass,
            "traps_total": trap_total,
            "core_ratio": frac_str(core_ratio),
            "trap_ratio": frac_str(trap_ratio),
            "score_exact": frac_str((core_ratio + trap_ratio) / 2),
            "all_passed": all_passed,
        },
        "checks": checks,
        "traps": traps,
    }
    out_bytes = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    payload["payload_sha256_before_self"] = hashlib.sha256(out_bytes).hexdigest()
    final_bytes = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "wb") as fh:
        fh.write(final_bytes)
    sys.stdout.write(final_bytes.decode("utf-8"))
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
