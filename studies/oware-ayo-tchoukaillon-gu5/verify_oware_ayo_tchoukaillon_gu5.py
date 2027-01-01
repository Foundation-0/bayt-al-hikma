#!/usr/bin/env python3
"""Independent exact integer verifier for:
  1. Akan Oware and Yoruba Ayo Sowing & Capture Automaton:
     - Non-abelian 6-pit and 12-pit skip-origin sowing commutators & seed conservation;
     - Akan Kroo two-lap Grand Slam seed threshold (22 - pit for pit = 0..5),
       Grand Slam capture-forfeiture opponent-survival law, and near-slam 10-seed capture;
     - Complete 12-pit retrograde endgame databases and independent Zermelo-Bellman
       optimality certificates for S = 1 (12 = 5W / 7L / 0D + pit-5 mandatory-feeding
       inversion), S = 2 (78 = 24W / 41L / 13D with 11 1-vs-1 chase states + 2 2-vs-0
       bridge states forming a unique 12-cycle attractor + 1 transient entry), and
       S = 3 (364 = 121W / 179L / 64D), plus negative certificate-mutation traps.
  2. Collision with Complete-Bipartite K_{2,K} Binary Bicycle Space & C_12 Sandpile:
     - Direct F_2 boundary/coboundary Gaussian-elimination verification on K_{2,K}
       for K = 1..8 confirming C(K_{2,K}) <= C*(K_{2,K}), C C^T = 0 over F_2, and
       dim_{F_2}(C(K_{2,K}) cap C*(K_{2,K})) = K - 1 (LCD iff K = 1; dim = 5 at K = 6);
     - Even-ring stride-2 parity trap across K = 1..12 and Akan skip-origin primality
       puncture Z / 12Z -> Z / 11Z (10 / 10 nontrivial strides Hamiltonian at K = 6 vs
       4 / 11 on full-ring Ayo mod 12 and 6 / 8 at K = 5 mod 9);
     - Exact rational Bareiss determinant det L'(C_{2K}) = 2K and explicit 11 x 11
       unimodular integer Smith Normal Form P * L'(C_12) * Q = diag(1^10, 12).
  3. Tchoukaillon / Mancala Solitaire, Broline-Loeb Sieve, & Romein-Bal Bijections:
     - Direct Tchoukaillon inverse-sowing simulation W(n) and forward n-move solitaire
       harvesting verification across n = 0..250;
     - Exact match between simulated pit-reach thresholds and the Broline-Loeb ceiling
       sieve across m = 1..27 (b(27) = 240), evenness 2 | b(m) for m = 2..250, and
       b(200) = 12732 rational pi bracket 200^2 / b(200) = 10000 / 3183 in
       (3141 / 1000, 3142 / 1000);
     - Exhaustive two-sided Romein-Bal stars-and-bars rank/unrank bijection checks across
       S = 1..5 on 12 pits (12, 78, 364, 1365, 4368 = 6,187 configurations) and exact
       S = 48 Awari binomial slices C(59, 11) and C(60, 12).

Pure Python stdlib, exact int and Fraction arithmetic only (zero floats), zero bare asserts,
deterministic byte-identical JSON output across -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
import math


CHECKS_RUN = 0


def require(cond: bool, msg: str) -> None:
    global CHECKS_RUN
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")
    CHECKS_RUN += 1


# =============================================================================
# Helpers: Exact F_2 Linear Algebra & Exact Rational Determinant
# =============================================================================

def f2_rank(rows: list[int]) -> int:
    basis: list[int] = []
    for r in rows:
        x = r
        for b in basis:
            lb = b.bit_length() - 1
            if (x >> lb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def det_exact_int(mat: list[list[int]]) -> int:
    n = len(mat)
    a = [[Fraction(v, 1) for v in row] for row in mat]
    sign = 1
    det = Fraction(1, 1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    res = det * sign
    require(res.denominator == 1, "determinant of integer matrix must be integer")
    return int(res.numerator)


def mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m = len(a)
    k = len(b)
    n = len(b[0])
    return [[sum(a[i][t] * b[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


# =============================================================================
# Pillar 1: Akan Oware & Yoruba Ayo Sowing, Kroo Structure, & S=1,2,3 Endgames
# =============================================================================

def sow_ring_capture_free(board: tuple[int, ...], pit: int) -> tuple[int, ...]:
    n = len(board)
    res = list(board)
    seeds = res[pit]
    res[pit] = 0
    pos = pit
    while seeds > 0:
        pos = (pos + 1) % n
        if pos == pit:
            continue
        res[pos] += 1
        seeds -= 1
    return tuple(res)


def oware_raw_sow12(board: tuple[int, ...], pit: int) -> tuple[tuple[int, ...], int]:
    b = list(board)
    seeds = b[pit]
    b[pit] = 0
    pos = pit
    while seeds > 0:
        pos = (pos + 1) % 12
        if pos == pit:
            continue
        b[pos] += 1
        seeds -= 1
    return tuple(b), pos


def oware_sow(board: tuple[int, ...], pit: int, player: int = 0) -> tuple[tuple[int, ...], int]:
    seeds = board[pit]
    require(seeds > 0, f"oware_sow requires non-empty pit {pit}")
    b_raw_tup, last_pos = oware_raw_sow12(board, pit)
    b_raw = list(b_raw_tup)
    opp_lo, opp_hi = (6, 12) if player == 0 else (0, 6)
    b_cap = b_raw[:]
    cap = 0
    cur = last_pos
    while opp_lo <= cur < opp_hi and b_cap[cur] in (2, 3):
        cap += b_cap[cur]
        b_cap[cur] = 0
        cur = (cur - 1) % 12
    # Akan Grand Slam capture forfeiture
    if cap > 0 and sum(b_cap[opp_lo:opp_hi]) == 0:
        cap = 0
        b_cap = b_raw[:]
    nb = tuple(b_cap)
    require(sum(nb) + cap == sum(board), "oware_sow conservation violated")
    if cap > 0:
        require(sum(nb[opp_lo:opp_hi]) > 0, "Grand Slam survival violated")
    return nb, cap


def oware_legal_moves(board: tuple[int, ...], player: int = 0) -> list[tuple[int, tuple[int, ...], int]]:
    lo, hi = (0, 6) if player == 0 else (6, 12)
    opp_lo, opp_hi = (6, 12) if player == 0 else (0, 6)
    moves: list[tuple[int, tuple[int, ...], int]] = []
    for p in range(lo, hi):
        if board[p] > 0:
            nb, cap = oware_sow(board, p, player)
            moves.append((p, nb, cap))
    if sum(board[opp_lo:opp_hi]) == 0:
        feeding = [m for m in moves if sum(m[1][opp_lo:opp_hi]) > 0]
        return feeding
    return moves


def flip_board(board: tuple[int, ...]) -> tuple[int, ...]:
    return board[6:] + board[:6]


def gen_compositions(total: int, pits: int) -> list[tuple[int, ...]]:
    if pits == 1:
        return [(total,)]
    out: list[tuple[int, ...]] = []
    for v in range(total + 1):
        for rest in gen_compositions(total - v, pits - 1):
            out.append((v,) + rest)
    return out


def verify_zermelo_bellman_cert(
    states: list[tuple[int, ...]],
    val: dict[tuple[int, ...], int],
    rk: dict[tuple[int, ...], int],
) -> bool:
    for b in states:
        tw = (sum(b[:6]) > 0) and (
            len(oware_legal_moves(b, 0)) == 0
            or any(cap > 0 for _, _, cap in oware_legal_moves(b, 0))
        )
        tl = sum(b[:6]) == 0
        if tw and tl:
            return False
        mvs = oware_legal_moves(b, 0) if not tl else []
        succs = [flip_board(nb) for _, nb, cap in mvs if cap == 0]
        o = val[b]
        r = rk[b]
        if tw and o != 1:
            return False
        if tl and o != -1:
            return False
        if not tw and not tl and len(succs) == 0:
            return False
        if o == 1:
            if not tw:
                if not any(val[s] == -1 and rk[s] < r for s in succs):
                    return False
        elif o == -1:
            if not tl:
                if not all(val[s] == 1 and rk[s] < r for s in succs):
                    return False
        elif o == 0:
            if tw or tl:
                return False
            if not all(val[s] != -1 for s in succs):
                return False
            if not any(val[s] == 0 for s in succs):
                return False
        else:
            return False
    return True


def verify_pillar1_oware() -> dict[str, object]:
    # 1A. Non-abelian sowing commutators (6-pit and 12-pit)
    s0_6 = (1, 1, 0, 0, 0, 0)
    t01_6 = sow_ring_capture_free(sow_ring_capture_free(s0_6, 0), 1)
    t10_6 = sow_ring_capture_free(sow_ring_capture_free(s0_6, 1), 0)
    require(t01_6 == (0, 0, 1, 1, 0, 0), f"unexpected t01_6: {t01_6}")
    require(t10_6 == (0, 1, 1, 0, 0, 0), f"unexpected t10_6: {t10_6}")
    require(t01_6 != t10_6, "6-pit sowing commutator must be non-trivial")

    s0_12 = (1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    nb01_12 = oware_sow(oware_sow(s0_12, 0, 0)[0], 1, 0)[0]
    nb10_12 = oware_sow(oware_sow(s0_12, 1, 0)[0], 0, 0)[0]
    require(nb01_12 != nb10_12, "12-pit sowing commutator must be non-trivial")

    # 1B. Akan Kroo 22 - pit threshold, Grand Slam forfeiture, & near-slam 10-seed capture
    kroo_thresholds: list[int] = []
    for pit in range(6):
        found = None
        for s in range(1, 41):
            b = [0] * 12
            b[pit] = s
            b[11] = 1
            raw_b, last_pos = oware_raw_sow12(tuple(b), pit)
            if last_pos == 11 and all(raw_b[j] in (2, 3) for j in range(6, 12)):
                found = s
                break
        require(found == 22 - pit, f"Kroo threshold mismatch at pit {pit}: {found}")
        kroo_thresholds.append(int(found))

        # Grand Slam forfeiture at s = 22 - pit against oppLast = 1
        b_gs = [0] * 12
        b_gs[pit] = 22 - pit
        b_gs[11] = 1
        nb_gs, cap_gs = oware_sow(tuple(b_gs), pit, 0)
        require(cap_gs == 0 and list(nb_gs[6:]) == [2, 2, 2, 2, 2, 3], "Grand Slam forfeiture failed")

        # Near-slam legal 10-seed capture at s = 21 - pit against oppLast = 3
        b_ns = [0] * 12
        b_ns[pit] = 21 - pit
        b_ns[11] = 3
        nb_ns, cap_ns = oware_sow(tuple(b_ns), pit, 0)
        require(cap_ns == 10 and list(nb_ns[6:]) == [0, 0, 0, 0, 0, 4], "near-slam 10-capture failed")

    # 1C. Player-1 flip-conjugation symmetry across S = 1, 2, 3
    for total_s in (1, 2, 3):
        for st in gen_compositions(total_s, 12):
            for pit1 in range(6, 12):
                if st[pit1] > 0:
                    nb_direct, cap_direct = oware_sow(st, pit1, 1)
                    nb_conj, cap_conj = oware_sow(flip_board(st), pit1 - 6, 0)
                    require(
                        nb_direct == flip_board(nb_conj) and cap_direct == cap_conj,
                        "flip-conjugation symmetry mismatch",
                    )

    # 1D. Complete retrograde solve & Zermelo-Bellman certificate check for S = 1, 2, 3
    expected_partitions = {
        1: (12, 5, 7, 0),
        2: (78, 24, 41, 13),
        3: (364, 121, 179, 64),
    }
    endgame_summary: dict[str, object] = {}
    for total_s in (1, 2, 3):
        states = gen_compositions(total_s, 12)
        exp_tot, exp_w, exp_l, exp_d = expected_partitions[total_s]
        require(len(states) == exp_tot, f"state count mismatch for S={total_s}")

        val: dict[tuple[int, ...], int] = {}
        rk: dict[tuple[int, ...], int] = {}
        succ_map: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
        for b in states:
            if sum(b[:6]) == 0:
                val[b] = -1
                rk[b] = 0
                continue
            mvs = oware_legal_moves(b, 0)
            if not mvs or any(cap > 0 for _, _, cap in mvs):
                val[b] = 1
                rk[b] = 0
            else:
                succ_map[b] = [flip_board(nb) for _, nb, _ in mvs]

        passes = 0
        changed = True
        while changed:
            changed = False
            passes += 1
            for b, edges in succ_map.items():
                if b in val:
                    continue
                loss_ranks = [rk[nxt] for nxt in edges if val.get(nxt) == -1]
                if loss_ranks:
                    val[b] = 1
                    rk[b] = min(loss_ranks) + 1
                    changed = True
                elif all(val.get(nxt) == 1 for nxt in edges):
                    val[b] = -1
                    rk[b] = max(rk[nxt] for nxt in edges) + 1
                    changed = True
        for b in states:
            if b not in val:
                val[b] = 0
                rk[b] = 0

        require(verify_zermelo_bellman_cert(states, val, rk), f"Zermelo-Bellman cert failed at S={total_s}")

        # Negative mutation trap: flipping outcome of first state or corrupting a rank must fail
        bad_val = dict(val)
        first_state = states[0]
        bad_val[first_state] = 1 if val[first_state] != 1 else -1
        require(
            not verify_zermelo_bellman_cert(states, bad_val, rk),
            f"mutation trap failed to catch corrupted outcome at S={total_s}",
        )
        nonterm_wins = [b for b in states if val[b] == 1 and rk[b] > 0]
        if nonterm_wins:
            bad_rk = dict(rk)
            bad_rk[nonterm_wins[0]] = 0
            require(
                not verify_zermelo_bellman_cert(states, val, bad_rk),
                f"mutation trap failed to catch zeroed rank at S={total_s}",
            )

        counts = Counter(val.values())
        require(
            (counts[1], counts[-1], counts[0]) == (exp_w, exp_l, exp_d),
            f"partition mismatch at S={total_s}: {counts}",
        )

        if total_s == 1:
            # Pit-5 mandatory feeding inversion
            for p in range(5):
                b1 = tuple(1 if idx == p else 0 for idx in range(12))
                require(val[b1] == 1 and len(oware_legal_moves(b1, 0)) == 0, "S=1 pit 0..4 win failed")
            b_pit5 = tuple(1 if idx == 5 else 0 for idx in range(12))
            require(val[b_pit5] == -1 and len(oware_legal_moves(b_pit5, 0)) == 1, "S=1 pit 5 loss failed")

        extra: dict[str, int] = {}
        if total_s == 2:
            draws_s2 = [b for b in states if val[b] == 0]
            split_11 = [b for b in draws_s2 if sum(b[:6]) == 1 and sum(b[6:]) == 1]
            bridge_2 = [b for b in draws_s2 if sum(b[:6]) == 2 and sum(b[6:]) == 0]
            require(len(split_11) == 11 and len(bridge_2) == 2, "S=2 11+2 draw split failed")
            b05 = tuple(1 if idx in (0, 5) else 0 for idx in range(12))
            b15 = tuple(1 if idx in (1, 5) else 0 for idx in range(12))
            b06 = tuple(1 if idx in (0, 6) else 0 for idx in range(12))
            b07 = tuple(1 if idx in (0, 7) else 0 for idx in range(12))
            require(set(bridge_2) == {b05, b15}, "S=2 bridge states must be (0,5) and (1,5)")

            for db in draws_s2:
                d_succs = [
                    flip_board(nb)
                    for _, nb, cap in oware_legal_moves(db, 0)
                    if cap == 0 and val[flip_board(nb)] == 0
                ]
                require(len(d_succs) == 1, "S=2 draw state must have unique draw-preserving move")

            cur = b06
            orbit: list[tuple[int, ...]] = []
            for _ in range(12):
                orbit.append(cur)
                nxt_list = [
                    flip_board(nb)
                    for _, nb, cap in oware_legal_moves(cur, 0)
                    if cap == 0 and val[flip_board(nb)] == 0
                ]
                cur = nxt_list[0]
            require(cur == b06 and len(set(orbit)) == 12, "S=2 unique 12-cycle failed")
            require(b05 in orbit and b15 not in orbit, "S=2 bridge cycle membership failed")
            t15 = [
                flip_board(nb)
                for _, nb, cap in oware_legal_moves(b15, 0)
                if cap == 0 and val[flip_board(nb)] == 0
            ]
            require(t15 == [b07] and b07 in orbit, "S=2 transient (1,5) -> (0,7) failed")
            extra = {
                "anti_starvation_2v0_bridges": 2,
                "split_1v1_chase_states": 11,
                "transient_entries": 1,
                "unique_attractor_cycle_len": 12,
            }

        endgame_summary[f"S={total_s}"] = {
            "infinite_loop_draw": counts[0],
            "max_retrograde_rank": max(rk.values()),
            "p0_loss": counts[-1],
            "p0_win": counts[1],
            "solver_passes": passes,
            "total_states": len(states),
            **extra,
        }

    return {
        "kroo_min_seeds_pits_0_to_5": kroo_thresholds,
        "non_abelian_6pit_01": list(t01_6),
        "non_abelian_6pit_10": list(t10_6),
        "oware_endgames": endgame_summary,
    }


# =============================================================================
# Pillar 2: GU-5 K_{2,K} Bicycle Space, Skip-Origin Prime 11 & C_12 Sandpile SNF
# =============================================================================

def verify_pillar2_gu5_collision() -> dict[str, object]:
    # 2A. Direct F_2 linear-algebra check of dim(C(K_{2,K}) cap C*(K_{2,K})) = K - 1 for K = 1..8
    bicycle_dims: dict[str, int] = {}
    for k_val in range(1, 9):
        num_edges = 2 * k_val
        # Vertices: 0 = u0, 1 = u1, 2..k_val+1 = v_0..v_{K-1}
        # Edge j (0 <= j < K): (u0, v_j); Edge K + j: (u1, v_j)
        cut_generators: list[int] = []
        # u0 cut: top edges 0..K-1
        cut_generators.append((1 << k_val) - 1)
        # u1 cut: bottom edges K..2K-1
        cut_generators.append(((1 << k_val) - 1) << k_val)
        # right vertex v_j cut: edge j and edge K + j
        for j in range(k_val):
            cut_generators.append((1 << j) | (1 << (k_val + j)))

        cut_rank = f2_rank(cut_generators)
        require(cut_rank == k_val + 1, f"cut rank of K_{{2,{k_val}}} must be {k_val + 1}")
        cycle_nullity = num_edges - cut_rank
        require(cycle_nullity == k_val - 1, f"cycle rank of K_{{2,{k_val}}} must be {k_val - 1}")

        # Fundamental 4-cycles: (u0,v_0)-(u1,v_0)-(u1,v_j)-(u0,v_j) for j = 1..K-1
        cycle_basis: list[int] = []
        for j in range(1, k_val):
            cyc = (1 << 0) | (1 << j) | (1 << k_val) | (1 << (k_val + j))
            # Check orthogonality to all cut generators (confirming cyc in C(K_{2,K}))
            for cg in cut_generators:
                require(((cyc & cg).bit_count() & 1) == 0, "cycle must be F_2-orthogonal to cuts")
            # Check cyc = cut(v_0) xor cut(v_j) (confirming C(K_{2,K}) <= C*(K_{2,K}))
            require(
                cyc == (cut_generators[2] ^ cut_generators[2 + j]),
                "every fundamental cycle of K_{2,K} must lie in cut space",
            )
            cycle_basis.append(cyc)

        require(f2_rank(cycle_basis) == k_val - 1, "fundamental 4-cycles must be independent")
        # Verify cycle-Gram matrix C C^T == 0 over F_2
        for c1 in cycle_basis:
            for c2 in cycle_basis:
                require(((c1 & c2).bit_count() & 1) == 0, "cycle-Gram C C^T must vanish on K_{2,K}")

        # Dimension of C cap C*: rank(C) + rank(C*) - rank(C + C*)
        sum_rank = f2_rank(cut_generators + cycle_basis)
        bicycle_dim = cycle_nullity + cut_rank - sum_rank
        require(bicycle_dim == k_val - 1, f"bicycle dim mismatch at K={k_val}")
        bicycle_dims[f"K={k_val}"] = bicycle_dim

    # 2B. Even-ring stride-2 trap & skip-origin primality puncture across K = 3..7
    for k_val in range(1, 13):
        pos = 0
        for _ in range(4 * k_val):
            require(pos != 1, f"stride 2 visited pit 1 on 2*{k_val} ring")
            pos = (pos + 2) % (2 * k_val)

    stride_table: dict[str, object] = {}
    expected_stride = {
        3: (2, 4, True, 2),
        4: (4, 6, True, 3),
        5: (4, 6, False, 4),
        6: (4, 10, True, 5),
        7: (6, 12, True, 6),
    }
    for k_val in (3, 4, 5, 6, 7):
        m_ayo = 2 * k_val
        m_oware = 2 * k_val - 1
        ayo_h = sum(1 for s in range(1, m_ayo) if math.gcd(s, m_ayo) == 1)
        oware_h = sum(1 for s in range(1, m_oware) if math.gcd(s, m_oware) == 1)
        all_h = oware_h == (m_oware - 1)
        b_dim = bicycle_dims[f"K={k_val}"]
        require(
            (ayo_h, oware_h, all_h, b_dim) == expected_stride[k_val],
            f"stride collision mismatch at K={k_val}",
        )
        stride_table[f"K={k_val}"] = {
            "ayo_hamiltonian_strides": ayo_h,
            "ayo_modulus": m_ayo,
            "gu5_k2k_bicycle_dim": b_dim,
            "oware_all_nontrivial_hamiltonian": all_h,
            "oware_hamiltonian_strides": oware_h,
            "oware_modulus": m_oware,
        }

    # Explicit orbit size census on mod 12, mod 11, and mod 9
    mod12_orbits = [len({(t * s) % 12 for t in range(12)}) for s in range(1, 12)]
    mod11_orbits = [len({(t * s) % 11 for t in range(11)}) for s in range(1, 11)]
    mod9_orbits = [len({(t * s) % 9 for t in range(9)}) for s in range(1, 9)]
    require(mod12_orbits == [12, 6, 4, 3, 12, 2, 12, 3, 4, 6, 12], "mod 12 orbit sizes mismatch")
    require(mod11_orbits == [11] * 10, "mod 11 prime puncture must give ten 11-cycles")
    require(mod9_orbits == [9, 9, 3, 9, 9, 3, 9, 9], "mod 9 orbit sizes mismatch")

    # 2C. Kirchhoff reduced Laplacian det L'(C_{2K}) = 2K and 11x11 Smith Normal Form of L'(C_12)
    for k_val in (3, 4, 5, 6, 7):
        m = 2 * k_val - 1
        lap = [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(m)] for i in range(m)]
        require(det_exact_int(lap) == 2 * k_val, f"det L'(C_{2 * k_val}) mismatch")

    m11 = 11
    l_c12 = [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(m11)] for i in range(m11)]
    q_mat = [[(j + 1) if t == 10 else (-(j - t) if t < j else 0) for t in range(m11)] for j in range(m11)]
    q_inv = [l_c12[t][:] if t < 10 else [1 if j == 0 else 0 for j in range(m11)] for t in range(m11)]
    p_mat = [[1 if i == j else ((11 - j) if (i == 10 and j < 10) else 0) for j in range(m11)] for i in range(m11)]
    p_inv = [[1 if i == j else (-(11 - j) if (i == 10 and j < 10) else 0) for j in range(m11)] for i in range(m11)]
    ident11 = [[1 if i == j else 0 for j in range(m11)] for i in range(m11)]
    diag_snf = [[(1 if i < 10 else 12) if i == j else 0 for j in range(m11)] for i in range(m11)]

    require(mat_mul_int(p_mat, p_inv) == ident11 and mat_mul_int(p_inv, p_mat) == ident11, "P unimodularity failed")
    require(mat_mul_int(q_mat, q_inv) == ident11 and mat_mul_int(q_inv, q_mat) == ident11, "Q unimodularity failed")
    require(det_exact_int(p_mat) == 1 and det_exact_int(q_mat) == 1, "det(P)=det(Q)=1 failed")
    snf_prod = mat_mul_int(p_mat, mat_mul_int(l_c12, q_mat))
    require(snf_prod == diag_snf, "Smith Normal Form P * L'(C_12) * Q == diag(1^10, 12) failed")

    # Negative perturbation trap on L'(C_12)
    l_bad = [row[:] for row in l_c12]
    l_bad[0][0] = 3
    require(mat_mul_int(p_mat, mat_mul_int(l_bad, q_mat)) != diag_snf, "SNF mutation trap failed")

    return {
        "c12_sandpile_snf_diagonal": [1] * 10 + [12],
        "gu5_k2k_bicycle_dims_k1_to_k8": bicycle_dims,
        "mod11_nontrivial_orbit_lengths": mod11_orbits,
        "mod12_nontrivial_orbit_lengths": mod12_orbits,
        "stride_collision_k3_to_k7": stride_table,
    }


# =============================================================================
# Pillar 3: Tchoukaillon Solitaire, Broline-Loeb Sieve & Romein-Bal Bijections
# =============================================================================

def tchoukaillon_step(board: list[int]) -> list[int]:
    w = board[:]
    k = 1
    while k - 1 < len(w) and w[k - 1] > 0:
        k += 1
    if k - 1 == len(w):
        w.append(k)
    else:
        w[k - 1] = k
    for j in range(k - 1):
        w[j] -= 1
    return w


def tchoukaillon_harvest(board: list[int]) -> list[int] | None:
    for idx, val in enumerate(board):
        k = idx + 1
        if val == k:
            out = board[:]
            for j in range(idx):
                out[j] += 1
            if idx == len(out) - 1:
                out.pop()
            else:
                out[idx] = 0
            return out
    return None


def broline_loeb_sieve(m: int) -> int:
    if m <= 1:
        return m
    v = m
    for k in range(m - 1, 1, -1):
        v = ((v + k - 1) // k) * k
    return v


def romein_bal_rank(vec: tuple[int, ...]) -> int:
    rem_s = sum(vec)
    rk = 0
    n = len(vec)
    for idx in range(n - 1):
        rem_pits = n - 1 - idx
        for v in range(vec[idx]):
            rk += math.comb((rem_s - v) + rem_pits - 1, rem_pits - 1)
        rem_s -= vec[idx]
    return rk


def romein_bal_unrank(pits: int, total_s: int, rk: int) -> tuple[int, ...]:
    out: list[int] = []
    rem_s = total_s
    cur_rk = rk
    for idx in range(pits - 1):
        rem_pits = pits - 1 - idx
        chosen = rem_s
        for v in range(rem_s + 1):
            blk = math.comb((rem_s - v) + rem_pits - 1, rem_pits - 1)
            if cur_rk < blk:
                chosen = v
                break
            cur_rk -= blk
        out.append(chosen)
        rem_s -= chosen
    out.append(rem_s)
    return tuple(out)


def verify_pillar3_tchoukaillon_romein_bal() -> dict[str, object]:
    # 3A. Tchoukaillon inverse-sowing conservation, harvest duality & n-move solvability (n = 0..250)
    boards: list[list[int]] = [[]]
    first_reach: dict[int, int] = {}
    for n in range(1, 251):
        wn = tchoukaillon_step(boards[-1])
        require(sum(wn) == n, f"Tchoukaillon sum mismatch at n={n}")
        require(wn[-1] > 0 and all(wn[i] <= i + 1 for i in range(len(wn))), "Tchoukaillon bound violated")
        harvested = tchoukaillon_harvest(wn)
        require(harvested == boards[-1], f"Tchoukaillon harvest inverse failed at n={n}")
        boards.append(wn)
        pit_len = len(wn)
        if pit_len not in first_reach:
            first_reach[pit_len] = n

    # Verify full n-step clear to [] for representative boards including n = 0, 1, 27, 100, 240, 250
    for n_test in (0, 1, 2, 10, 27, 100, 240, 250):
        cur: list[int] | None = boards[n_test][:]
        for _ in range(n_test):
            require(cur is not None and len(cur) > 0, "premature empty board during solitaire clear")
            cur = tchoukaillon_harvest(cur)
        require(cur == [], f"n-step solitaire clear failed at n={n_test}")

    # 3B. Broline-Loeb sieve equivalence across m = 1..27, universal parity, and m = 200 pi bracket
    require(max(first_reach.keys()) == 27, f"expected max reached pit 27 at n<=250, got {max(first_reach.keys())}")
    for m in range(1, 28):
        require(m in first_reach, f"missing pit threshold m={m}")
        b_m = broline_loeb_sieve(m)
        require(first_reach[m] == b_m, f"sieve mismatch at m={m}: sim={first_reach[m]} vs sieve={b_m}")

    for m in range(2, 251):
        b_m = broline_loeb_sieve(m)
        require(b_m % 2 == 0 and b_m >= m, f"parity or lower bound failed at m={m}")

    b_1_to_15 = [broline_loeb_sieve(m) for m in range(1, 16)]
    require(
        b_1_to_15 == [1, 2, 4, 6, 10, 12, 18, 22, 30, 34, 42, 48, 58, 60, 78],
        f"unexpected b(1..15): {b_1_to_15}",
    )
    require(broline_loeb_sieve(27) == 240, "b(27) must equal 240")

    b200 = broline_loeb_sieve(200)
    require(b200 == 12732, f"b(200) must equal 12732, got {b200}")
    pi_ratio = Fraction(200 * 200, b200)
    require(pi_ratio == Fraction(10000, 3183), f"reduced ratio mismatch: {pi_ratio}")
    require(Fraction(310, 100) < pi_ratio < Fraction(320, 100), "coarse pi bracket failed")
    require(Fraction(3141, 1000) < pi_ratio < Fraction(3142, 1000), "tight pi bracket failed")

    # 3C. Romein-Bal two-sided stars-and-bars bijection across S = 1..5 on 12 pits (6,187 states)
    rb_counts: dict[str, int] = {}
    expected_rb = {1: 12, 2: 78, 3: 364, 4: 1365, 5: 4368}
    for total_s in range(1, 6):
        comps = gen_compositions(total_s, 12)
        tot = math.comb(total_s + 11, 11)
        require(tot == expected_rb[total_s] and len(comps) == tot, f"stars-and-bars count mismatch S={total_s}")
        for idx, vec in enumerate(comps):
            rk = romein_bal_rank(vec)
            require(rk == idx, f"lexicographic rank mismatch at S={total_s}, idx={idx}")
            unrk = romein_bal_unrank(12, total_s, rk)
            require(unrk == vec, f"unrank(rank(vec)) != vec at S={total_s}, idx={idx}")
        rb_counts[f"S={total_s}"] = tot

    s48_slice = math.comb(59, 11)
    s48_cum = math.comb(60, 12)
    require(s48_slice == 279871768995, f"C(59,11) mismatch: {s48_slice}")
    require(s48_cum == 1399358844975, f"C(60,12) mismatch: {s48_cum}")

    return {
        "awari_S48_cumulative_le_48": s48_cum,
        "awari_S48_exact_slice": s48_slice,
        "broline_loeb_b1_to_b15": b_1_to_15,
        "broline_loeb_b200": b200,
        "broline_loeb_b27": 240,
        "broline_loeb_m200_pi_fraction": f"{pi_ratio.numerator}/{pi_ratio.denominator}",
        "romein_bal_12pit_bijections": rb_counts,
        "tchoukaillon_sim_matched_m_max": 27,
    }


def main() -> None:
    p1 = verify_pillar1_oware()
    p2 = verify_pillar2_gu5_collision()
    p3 = verify_pillar3_tchoukaillon_romein_bal()
    report = {
        "checks_run": CHECKS_RUN,
        "pillar1_oware_ayo": p1,
        "pillar2_gu5_collision": p2,
        "pillar3_tchoukaillon_romein_bal": p3,
        "status": "PASS",
        "study": "oware-ayo-tchoukaillon-gu5",
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
