#!/usr/bin/env python3
"""Independent exact Python verifier for Suanxue, Wasan, and Sangaku algebraic
invariants (Seki 1683 dihedral coset parity, Jiuzhang zhichu double-exponential
pivot-power law, Qin Jiushao valuation-maximal Garner reduction, Apollonian and
Soddy Lorentz quadrics, Carnot triangulation coboundary, and Mobius K_4 Ising
Lee-Yang rational shift).

Constraints enforced:
  - Pure Python stdlib only (`int`, `Fraction`, `math`, `random`, `json`).
  - Zero floats, zero bare `assert` statements (explicit `require()` helper).
  - Byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
import random
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# Pillar A: Seki Takakazu (1683) Dihedral Coset Obstruction
# =============================================================================

def inv_count(p: tuple[int, ...]) -> int:
    n = len(p)
    cnt = 0
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                cnt += 1
    return cnt


def verify_pillar_a_seki_dihedral() -> dict[str, object]:
    parity_rows = {}
    for n in range(3, 21):
        rot = tuple((i + 1) % n for i in range(n))
        refl = (0,) + tuple(n - i for i in range(1, n))
        # Check dihedral relation tau o sigma o tau = sigma^{-1}
        for i in range(n):
            require(refl[rot[refl[i]]] == (i - 1) % n, f"dihedral relation failed at n={n}, i={i}")
        ir = inv_count(rot)
        it = inv_count(refl)
        require(ir == n - 1, f"inv(rot) != n-1 at n={n}")
        require(2 * it == (n - 1) * (n - 2), f"2*inv(refl) != (n-1)(n-2) at n={n}")
        inside_an = (ir % 2 == 0 and it % 2 == 0)
        require(inside_an == (n % 4 == 1), f"D_n <= A_n iff n==1 mod 4 failed at n={n}")
        if n <= 12:
            parity_rows[str(n)] = {"inv_rot_mod2": ir % 2, "inv_refl_mod2": it % 2, "D_n_le_A_n": inside_an}

    # Exact n = 4 transversal check (all 24 permutations of S_4)
    leaders4 = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2)]
    refl4 = (0, 3, 2, 1)
    orb4 = set()
    for rho in leaders4:
        for t in (0, 1):
            for s in range(4):
                perm = tuple(rho[refl4[(i + s) % 4] if t else (i + s) % 4] for i in range(4))
                orb4.add(perm)
    require(len(orb4) == 24, "n=4 transversal did not cover all 24 permutations of S_4")

    # Exact Seki 1683 n = 5 double-cover defect & matrix witnesses
    seki1683 = [
        (0, 1, 2, 3, 4), (0, 2, 1, 4, 3), (0, 3, 4, 1, 2), (0, 4, 3, 2, 1),
        (0, 1, 3, 4, 2), (0, 3, 1, 2, 4), (0, 4, 2, 1, 3), (0, 2, 4, 3, 1),
        (0, 1, 4, 2, 3), (0, 4, 1, 3, 2), (0, 2, 3, 1, 4), (0, 3, 2, 4, 1),
    ]
    refl5 = (0, 4, 3, 2, 1)
    for p in seki1683:
        require(inv_count(p) % 2 == 0, f"1683 shuffle {p} unexpectedly odd")
    cosets = set()
    for p in seki1683:
        orb = frozenset(
            tuple(p[refl5[(i + s) % 5] if t else (i + s) % 5] for i in range(5))
            for t in (0, 1)
            for s in range(5)
        )
        cosets.add(orb)
    require(len(cosets) == 6, f"expected 6 distinct cosets in 1683 table, got {len(cosets)}")

    def seki_oblique_sum(mat: list[list[int]], verbal_flip: bool) -> int:
        total = 0
        for rho in seki1683:
            sgn_rho = 1 if inv_count(rho) % 2 == 0 else -1
            for t in (0, 1):
                sgn_t = -1 if (verbal_flip and t == 1) else 1
                for s in range(5):
                    prod = 1
                    for j in range(5):
                        idx = (j + s) % 5
                        r = rho[refl5[idx] if t == 1 else idx]
                        prod *= mat[r][j]
                    total += sgn_rho * sgn_t * prod
        return total

    M5 = [
        [-1, -2, 2, -2, -1],
        [1, 2, -2, 1, -1],
        [1, -1, 0, -2, 2],
        [0, 0, 2, 1, 2],
        [-1, 2, -2, 1, 0],
    ]
    S5 = [
        [1, -1, -1, -2, 2],
        [1, -1, -1, -2, 2],
        [-1, -2, -1, 0, 1],
        [-1, 2, 1, -1, -2],
        [-2, 0, -2, -2, 2],
    ]
    require(bareiss_det(M5) == -42, "det(M5) != -42")
    require(bareiss_det(S5) == 0, "det(S5) != 0")
    require(seki_oblique_sum(M5, False) == -12 and seki_oblique_sum(M5, True) == 0, "M5 1683 witness mismatch")
    require(seki_oblique_sum(S5, False) == 8 and seki_oblique_sum(S5, True) == 0, "S5 1683 witness mismatch")

    return {
        "universal_range_checked": "n=3..20",
        "parity_table_n3_to_12": parity_rows,
        "n4_transversal_size": 24,
        "n5_1683_distinct_cosets": 6,
        "n5_M5_det_vs_1683": {"det": -42, "prop1": -12, "verbal": 0},
        "n5_S5_det_vs_1683": {"det": 0, "prop1": 8, "verbal": 0},
    }


# =============================================================================
# Pillar B: Jiuzhang Zhichu Pivot-Power Law + Qin Valuation-Maximal Garner
# =============================================================================

def bareiss_det(M: list[list[int]]) -> int:
    n = len(M)
    A = [row[:] for row in M]
    prev = 1
    for k in range(n - 1):
        pk = A[k][k]
        if pk == 0:
            # Find swap row
            sw = -1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    sw = r
                    break
            if sw == -1:
                return 0
            A[k], A[sw] = A[sw], A[k]
            pk = A[k][k]
            # Track sign via row negation on row sw
            A[sw] = [-x for x in A[sw]]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pk * A[i][j] - A[i][k] * A[k][j]
                require(num % prev == 0, "non-exact Bareiss division")
                A[i][j] = num // prev
        prev = pk
    return A[n - 1][n - 1]


def verify_zhichu_pivot_law_on_matrix(M: list[list[int]]) -> dict[str, object]:
    n = len(M)
    Z = [row[:] for row in M]
    B = [row[:] for row in M]
    pivots: list[int] = []
    prev = 1
    for k in range(n - 1):
        pk = B[k][k]
        require(pk != 0, "zero pivot in test matrix")
        pivots.append(pk)
        pz = Z[k][k]
        Fk = 1
        for j in range(k - 1):
            Fk *= pivots[j] ** (1 << (k - 2 - j))
        require(pz == Fk * pk, f"pivot scaling failed at k={k}")
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                Z[i][j] = pz * Z[i][j] - Z[i][k] * Z[k][j]
                num = pk * B[i][j] - B[i][k] * B[k][j]
                require(num % prev == 0, "Bareiss division failed")
                B[i][j] = num // prev
        prev = pk
        d = k + 1
        Fd = 1
        for j in range(d - 1):
            Fd *= pivots[j] ** (1 << (d - 2 - j))
        for i in range(d, n):
            for j in range(d, n):
                require(Z[i][j] == Fd * B[i][j], f"submatrix scaling failed at depth {d}")
    F_final = 1
    for j in range(n - 2):
        F_final *= pivots[j] ** (1 << (n - 3 - j))
    return {
        "n": n,
        "pivots": pivots,
        "bareiss_det": B[n - 1][n - 1],
        "bareiss_bits": abs(B[n - 1][n - 1]).bit_length(),
        "zhichu_last": Z[n - 1][n - 1],
        "zhichu_bits": abs(Z[n - 1][n - 1]).bit_length(),
        "spurious_factor": F_final,
    }


def factorize_int(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            res[d] = res.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        res[x] = res.get(x, 0) + 1
    return res


def qin_valuation_digits(moduli: list[int]) -> list[int]:
    facs = [factorize_int(m) for m in moduli]
    all_primes = sorted({p for f in facs for p in f})
    digits = [1] * len(moduli)
    for p in all_primes:
        best_e = 0
        best_i = 0
        for i, f in enumerate(facs):
            e = f.get(p, 0)
            if e > best_e:
                best_e = e
                best_i = i
        digits[best_i] *= p ** best_e
    return digits


def garner_reconstruct(moduli: list[int], residues: list[int]) -> int:
    x = residues[0] % moduli[0]
    prod = moduli[0]
    for m, r in zip(moduli[1:], residues[1:]):
        inv = pow(prod, -1, m)
        v = ((r - x) * inv) % m
        x += prod * v
        prod *= m
    return x


def verify_pillar_b_zhichu_and_qin(rng: random.Random) -> dict[str, object]:
    M4 = [
        [12, 5, 3, 1],
        [7, 15, 4, 2],
        [3, 8, 11, 6],
        [1, 4, 9, 14],
    ]
    M6 = [
        [8, 3, 1, 4, 2, 5],
        [2, 9, 4, 1, 3, 2],
        [1, 2, 11, 5, 1, 3],
        [4, 1, 2, 10, 4, 1],
        [3, 2, 1, 3, 12, 4],
        [1, 4, 3, 2, 1, 9],
    ]
    r4 = verify_zhichu_pivot_law_on_matrix(M4)
    r6 = verify_zhichu_pivot_law_on_matrix(M6)
    require(r4["bareiss_det"] == 11788 and r4["spurious_factor"] == 20880, "M4 mismatch")
    require(r6["bareiss_det"] == 411640 and r6["bareiss_bits"] == 19 and r6["zhichu_bits"] == 98, "M6 mismatch")

    for _ in range(25):
        R = [[rng.randint(-5, 5) for _ in range(6)] for _ in range(6)]
        for i in range(6):
            R[i][i] = rng.randint(15, 30)
        verify_zhichu_pivot_law_on_matrix(R)

    # Qin valuation-maximal digits + Garner check
    pool = [256, 192, 240, 251, 257]
    digits = qin_valuation_digits(pool)
    require(digits == [256, 3, 5, 251, 257], f"valuation digits mismatch: {digits}")
    L = math.lcm(*pool)
    prod_d = math.prod(digits)
    require(prod_d == L == 247706880, "product of valuation digits != lcm")
    for d, m in zip(digits, pool):
        require(m % d == 0, "valuation digit does not divide original modulus")
    for i in range(len(digits)):
        for j in range(i + 1, len(digits)):
            require(math.gcd(digits[i], digits[j]) == 1, "valuation digits not pairwise coprime")

    target = 123456789
    res_orig = [target % m for m in pool]
    # Compatibility pre-check
    for i in range(len(pool)):
        for j in range(i + 1, len(pool)):
            g = math.gcd(pool[i], pool[j])
            require((res_orig[i] - res_orig[j]) % g == 0, "compatible residues failed gcd check")
    rec = garner_reconstruct(digits, [r % d for r, d in zip(res_orig, digits)])
    require(rec == target, f"Garner reconstruction mismatch: {rec} vs {target}")

    # Incompatible witness (7 mod 8, 1 mod 12)
    require((7 - 1) % math.gcd(8, 12) != 0, "incompatibility witness failed")
    spurious = garner_reconstruct([8, 3], [7 % 8, 1 % 3])
    require(spurious == 7 and spurious % 12 != 1, "spurious Garner witness mismatch")

    return {
        "M4": {"det": r4["bareiss_det"], "F3": r4["spurious_factor"], "bits_bareiss_vs_zhichu": [r4["bareiss_bits"], r4["zhichu_bits"]]},
        "M6": {"det": r6["bareiss_det"], "F5": r6["spurious_factor"], "bits_bareiss_vs_zhichu": [r6["bareiss_bits"], r6["zhichu_bits"]]},
        "random_6x6_verified": 25,
        "qin_pool": pool,
        "qin_valuation_digits": digits,
        "qin_lcm": L,
        "qin_garner_recovered": rec,
        "incompat_spurious_garner": spurious,
    }


# =============================================================================
# Pillar C: Sangaku Lorentz Quadrics + Carnot Coboundary + Mobius K_4 Lee-Yang
# =============================================================================

def Q3(b: tuple[int, int, int, int]) -> int:
    s = sum(b)
    return s * s - 2 * sum(x * x for x in b)


def Q4(b: tuple[int, int, int, int, int]) -> int:
    s = sum(b)
    return s * s - 3 * sum(x * x for x in b)


def eta_dot(v: tuple[int, int, int, int], w: tuple[int, int, int, int]) -> int:
    return v[0] * w[3] + v[3] * w[0] - 2 * (v[1] * w[1] + v[2] * w[2])


def mat_mul4(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def mat_sub4(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [[A[i][j] - B[i][j] for j in range(4)] for i in range(4)]


def mat_add4(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [[A[i][j] + B[i][j] for j in range(4)] for i in range(4)]


def verify_pillar_c_sangaku_lorentz_carnot_k4(rng: random.Random) -> dict[str, object]:
    # 1. 2D Descartes O(3,1) & 3D Soddy O(4,1) Vieta reflection invariance
    for _ in range(50):
        b4 = tuple(rng.randint(-20, 20) for _ in range(4))
        q_orig = Q3(b4)
        for k in range(4):
            s_other = sum(b4) - b4[k]
            b_new = list(b4)
            b_new[k] = 2 * s_other - b4[k]
            require(Q3(tuple(b_new)) == q_orig, "2D Q3 invariance failed")
        b5 = tuple(rng.randint(-20, 20) for _ in range(5))
        q4_orig = Q4(b5)
        for k in range(5):
            s_other = sum(b5) - b5[k]
            b_new5 = list(b5)
            b_new5[k] = s_other - b5[k]
            require(Q4(tuple(b_new5)) == q4_orig, "3D Q4 invariance failed")

    # 2. 4D Mobius bend-lattice root packing & unit-inversion witness
    root_vecs = [(-1, 0, 0, 1), (2, 1, 0, 0), (2, -1, 0, 0), (3, 0, 2, 1)]
    for i in range(4):
        require(eta_dot(root_vecs[i], root_vecs[i]) == -2, "root self-dot != -2")
        for j in range(i + 1, 4):
            require(eta_dot(root_vecs[i], root_vecs[j]) == 2, "root cross-dot != 2")
    soddy_in = tuple(-root_vecs[0][c] + 2 * sum(root_vecs[k][c] for k in (1, 2, 3)) for c in range(4))
    require(soddy_in == (15, 0, 4, 1) and eta_dot(soddy_in, soddy_in) == -2, "inner Soddy bend-vector mismatch")

    # 3. Mod-4 Apollonian orbit wall (BFS depth 6 from (-1, 2, 2, 3))
    start = (-1, 2, 2, 3)
    require(Q3(start) == 0 and Q3((0, 0, 1, 1)) == 0, "null quadric check failed")
    visited = {start}
    frontier = [start]
    for _depth in range(6):
        nxt = []
        for cur in frontier:
            for k in range(4):
                nb = list(cur)
                nb[k] = 2 * (sum(cur) - cur[k]) - cur[k]
                nt = tuple(nb)
                if nt not in visited and max(abs(x) for x in nt) <= 5000:
                    visited.add(nt)
                    nxt.append(nt)
        frontier = nxt
    for tup in visited:
        require(Q3(tup) == 0, "orbit left Q3=0")
        for x in tup:
            require((x % 4) in (2, 3), f"mod-4 wall violated on {tup}")

    # 4. Parabolic & hyperbolic matrix words
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    Z4 = [[0] * 4 for _ in range(4)]
    S = [
        [[-1 if j == k else 2 for j in range(4)] if i == k else [1 if i == j else 0 for j in range(4)] for i in range(4)]
        for k in range(4)
    ]
    P = mat_mul4(S[0], S[1])
    PmI = mat_sub4(P, I4)
    PmI2 = mat_mul4(PmI, PmI)
    PmI3 = mat_mul4(PmI2, PmI)
    require(PmI2 != Z4 and PmI3 == Z4, "parabolic Jordan-3 check failed")
    W = mat_mul4(mat_mul4(S[0], S[1]), mat_mul4(S[0], S[2]))
    WmI = mat_sub4(W, I4)
    W2 = mat_mul4(W, W)
    quadW = mat_add4(mat_sub4(W2, [[34 * x for x in row] for row in W]), I4)
    require(mat_mul4(WmI, quadW) == Z4, "hyperbolic minimal polynomial failed")

    # 5. Exact integer Brahmagupta cyclic quad Carnot & Japanese theorem check
    R = 4225
    pts = [(4225, 0), (1183, 4056), (-4225, 0), (-2975, -3000)]
    for x, y in pts:
        require(x * x + y * y == R * R, "vertex not on circle R=4225")

    def exact_dist(p: tuple[int, int], q: tuple[int, int]) -> int:
        d2 = (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
        s = math.isqrt(d2)
        require(s * s == d2, "non-integer chord")
        return s

    def tri_r(a: tuple[int, int], b: tuple[int, int], c: tuple[int, int]) -> Fraction:
        area2 = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        return Fraction(area2, exact_dist(a, b) + exact_dist(b, c) + exact_dist(c, a))

    def carnot_d(p: tuple[int, int], q: tuple[int, int]) -> Fraction:
        return Fraction(p[0] * q[1] - p[1] * q[0], exact_dist(p, q))

    r012 = tri_r(pts[0], pts[1], pts[2])
    r023 = tri_r(pts[0], pts[2], pts[3])
    r013 = tri_r(pts[0], pts[1], pts[3])
    r123 = tri_r(pts[1], pts[2], pts[3])
    bdry = sum(carnot_d(pts[i], pts[(i + 1) % 4]) for i in range(4))
    require(r012 == 1690 and r023 == 1300 and r013 == 1820 and r123 == 1170, "inradii mismatch")
    require(r012 + r023 == r013 + r123 == bdry - 2 * R == 2990, "Japanese Carnot coboundary mismatch")

    # 6. Universal Mobius K_4 Lee-Yang exact collapse & discriminant across rational u in [0, 1)
    k4_checked = 0
    for q_den in range(2, 13):
        for p_num in range(0, q_den):
            u = Fraction(p_num, q_den)
            A = 2 + 8 * u ** 3 + 6 * u ** 4
            B = 12 - 12 * u ** 4
            C = 2 - 8 * u ** 3 + 6 * u ** 4
            D = B * B - 4 * A * C
            require(C == 2 * (1 - u) ** 2 * (1 + 2 * u + 3 * u ** 2), "K4 C(u) factorization mismatch")
            require(D == 128 * (1 - u * u) ** 2 * (1 + 2 * u * u), "K4 Delta(u) factorization mismatch")
            require(A > 0 and B > 0 and C > 0 and D > 0, "K4 positivity failed")
            # Spot-check Mobius identity at w = 3/5
            w = Fraction(3, 5)
            lhs = (1 + w) ** 4 + 4 * u ** 3 * (1 + w) ** 3 * (1 - w) + 6 * u ** 4 * (1 + w) ** 2 * (1 - w) ** 2 + 4 * u ** 3 * (1 + w) * (1 - w) ** 3 + (1 - w) ** 4
            rhs = A + B * w ** 2 + C * w ** 4
            require(lhs == rhs, "K4 Mobius even collapse mismatch")
            k4_checked += 1

    u_half = Fraction(1, 2)
    A_h = 2 + 8 * u_half ** 3 + 6 * u_half ** 4
    B_h = 12 - 12 * u_half ** 4
    C_h = 2 - 8 * u_half ** 3 + 6 * u_half ** 4
    D_h = B_h * B_h - 4 * A_h * C_h
    require(A_h == Fraction(27, 8) and B_h == Fraction(45, 4) and C_h == Fraction(11, 8) and D_h == 108, "K4 u=1/2 witness mismatch")

    return {
        "apollonian_depth6_mod4_orbit_count": len(visited),
        "parabolic_jordan3_and_hyperbolic_minpoly": True,
        "brahmagupta_R": R,
        "brahmagupta_inradii_triang_sum": 2990,
        "mobius_k4_rational_couplings_verified": k4_checked,
        "mobius_k4_u_half": {"A": "27/8", "B": "45/4", "C": "11/8", "Delta": 108},
    }


def main() -> int:
    rng = random.Random(20270498)
    summary = {
        "status": "PASS",
        "pillar_A_seki_dihedral": verify_pillar_a_seki_dihedral(),
        "pillar_B_zhichu_bareiss_qin": verify_pillar_b_zhichu_and_qin(rng),
        "pillar_C_sangaku_lorentz_carnot_k4": verify_pillar_c_sangaku_lorentz_carnot_k4(rng),
    }
    print(json.dumps(summary, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
