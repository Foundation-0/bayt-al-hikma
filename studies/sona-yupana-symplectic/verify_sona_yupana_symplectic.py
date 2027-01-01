#!/usr/bin/env python3
"""Independent exact integer verifier for:
  1. Chokwe Sona F2-Symplectic Bicycle Rank Theorem (universal alternating F2
     Darboux even-rank & bordering laws, exhaustive 5,264 mirror configurations
     on 2x2 / 2x3 / 2x4 / 3x3 grids, full 3x4 nu=6 rank-6 witness + 300 random
     subsets, and bare-grid dim B = gcd(m, n) - 1 sweep).
  2. Andean Yupana Universal Radix-b Unsigned 2-Step Carry-Free Closure
     Dichotomy (closure for b >= 3 and D >= b + 1, exact b + 2 failure count at
     D = b, binary b = 2 impossibility for D = 1..128, multi-digit positional
     exactness and locality radius <= 1, Guaman Poma {1, 2, 3, 5} completeness,
     and binary 3:2 CSA / Avizienis signed-digit contrast).

Pure Python stdlib, exact int arithmetic only (zero floats), zero bare asserts,
deterministic byte-identical JSON output across -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import json
import math
import random
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# F2 Linear Algebra Helpers (bitmask rows, exact int)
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


def f2_dot(u: int, v: int) -> int:
    return (u & v).bit_count() & 1


def f2_mat_vec(rows: list[int], v: int) -> int:
    out = 0
    for i, r in enumerate(rows):
        if f2_dot(r, v):
            out |= 1 << i
    return out


def f2_mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m = len(A)
    k = len(B)
    n = len(B[0])
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            acc = 0
            for t in range(k):
                acc ^= (A[i][t] & B[t][j])
            out[i][j] = acc
    return out


def f2_darboux_pairs(n: int, rows: list[int]) -> tuple[list[tuple[int, int]], list[int]]:
    """Constructive Darboux symplectic pairs + radical basis for alternating n x n matrix."""
    # Start with standard basis of F_2^n as bitmasks
    cur_basis = [1 << i for i in range(n)]
    pairs: list[tuple[int, int]] = []
    while True:
        found = None
        for i in range(len(cur_basis)):
            ui = cur_basis[i]
            gui = f2_mat_vec(rows, ui)
            require(f2_dot(ui, gui) == 0, "alternating quadratic form nonzero")
            for j in range(i + 1, len(cur_basis)):
                uj = cur_basis[j]
                if f2_dot(uj, gui) == 1:
                    found = (i, j)
                    break
            if found is not None:
                break
        if found is None:
            break
        i, j = found
        p = cur_basis[i]
        q = cur_basis[j]
        pairs.append((p, q))
        gp = f2_mat_vec(rows, p)
        gq = f2_mat_vec(rows, q)
        nxt_basis: list[int] = []
        for idx, u in enumerate(cur_basis):
            if idx == i or idx == j:
                continue
            a = f2_dot(u, gq)
            b = f2_dot(u, gp)
            u_proj = u ^ (p if a else 0) ^ (q if b else 0)
            require(f2_dot(u_proj, gp) == 0 and f2_dot(u_proj, gq) == 0, "Darboux projection failed")
            nxt_basis.append(u_proj)
        cur_basis = nxt_basis
    return pairs, cur_basis


# =============================================================================
# Suite 1: Universal Alternating F2 Darboux Even-Rank & Bordering Exhaustion
# =============================================================================

def verify_suite1_f2_alternating_darboux() -> dict[str, object]:
    counts_by_n: dict[str, dict[str, int]] = {}
    mats_n4: list[list[int]] = []

    for n in range(1, 6):
        upper_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        total = 1 << len(upper_pairs)
        invertible = 0
        rank_hist: dict[int, int] = {}
        for mask in range(total):
            rows = [0] * n
            for bit, (i, j) in enumerate(upper_pairs):
                if (mask >> bit) & 1:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            if n == 4:
                mats_n4.append(rows)
            rk = f2_rank(rows)
            require((rk & 1) == 0, f"odd rank {rk} for alternating n={n} mask={mask}")
            pairs, rad = f2_darboux_pairs(n, rows)
            require(2 * len(pairs) == rk, f"Darboux pair count mismatch at n={n}")
            require(2 * len(pairs) + len(rad) == n, f"Darboux dimension mismatch at n={n}")
            # Verify symplectic pairing identities
            for a, (pa, qa) in enumerate(pairs):
                gpa = f2_mat_vec(rows, pa)
                gqa = f2_mat_vec(rows, qa)
                for b, (pb, qb) in enumerate(pairs):
                    require(f2_dot(pb, gpa) == 0, "P-P nonzero")
                    require(f2_dot(qb, gqa) == 0, "Q-Q nonzero")
                    require(f2_dot(pa, f2_mat_vec(rows, qb)) == (1 if a == b else 0), "P-Q delta failed")
            for rv in rad:
                require(f2_mat_vec(rows, rv) == 0, "radical vector not in kernel")
            if rk == n:
                invertible += 1
            rank_hist[rk] = rank_hist.get(rk, 0) + 1
        if n % 2 == 1:
            require(invertible == 0, f"odd n={n} had invertible alternating matrix")
        counts_by_n[str(n)] = {
            "total_alternating": total,
            "invertible_count": invertible,
            "max_rank": max(rank_hist.keys()),
        }

    # Verify bordering step law on ALL 64 x 16 = 1024 extensions from n=4 to n=5
    border_checked = 0
    step_zero = 0
    step_two = 0
    for A in mats_n4:
        rkA = f2_rank(A)
        for v in range(16):
            # v in im(A) iff rank(A + [v]) == rank(A) (since A is symmetric, im(A) = row(A))
            in_im = (f2_rank(A + [v]) == rkA)
            G = [0] * 5
            G[0] = v << 1
            for i in range(4):
                G[i + 1] = ((v >> i) & 1) | (A[i] << 1)
            rkG = f2_rank(G)
            if in_im:
                require(rkG == rkA, "bordering v in im(A) did not preserve rank")
                step_zero += 1
            else:
                require(rkG == rkA + 2, "bordering v not in im(A) did not add 2 to rank")
                step_two += 1
            border_checked += 1

    require(border_checked == 1024, "border check count != 1024")
    require(counts_by_n["4"]["invertible_count"] == 28, "n=4 invertible alternating count != 28")
    return {
        "alternating_exhaust_n1_to_n5": counts_by_n,
        "bordering_n4_to_n5_checked": border_checked,
        "bordering_rank_plus_0": step_zero,
        "bordering_rank_plus_2": step_two,
    }


# =============================================================================
# Suite 2 & 3: Chokwe Sona Exhaustive 5,264 Grids + 3x4 + Bare Grids
# =============================================================================

def build_grid_edges(m: int, n: int) -> list[tuple[int, int, str, int, int]]:
    edges: list[tuple[int, int, str, int, int]] = []
    for r in range(m):
        for c in range(n - 1):
            edges.append((r * n + c, r * n + (c + 1), "H", r, c))
    for r in range(m - 1):
        for c in range(n):
            edges.append((r * n + c, (r + 1) * n + c, "V", r, c))
    return edges


def raytrace_plait_loops(m: int, n: int, edges: list[tuple[int, int, str, int, int]], mask: int) -> int:
    """Direct geometric 45-degree billiard ray-tracer on [0, 2m] x [0, 2n]."""
    v_walls: set[tuple[int, int]] = set()
    h_walls: set[tuple[int, int]] = set()
    for idx, (_u, _v, orient, r, c) in enumerate(edges):
        if not ((mask >> idx) & 1):
            if orient == "H":
                v_walls.add((2 * r + 1, 2 * c + 2))
            else:
                h_walls.add((2 * r + 2, 2 * c + 1))

    states: list[tuple[int, int, int, int]] = []
    for r in range(m):
        for c in range(n):
            cx, cy = 2 * r + 1, 2 * c + 1
            for dy in (-1, 1):
                states.append((cx - 1, cy, 1, dy))
                states.append((cx + 1, cy, -1, dy))
            for dx in (-1, 1):
                states.append((cx, cy - 1, dx, 1))
                states.append((cx, cy + 1, dx, -1))

    seen: set[tuple[int, int, int, int]] = set()
    directed_loops = 0
    for st in states:
        if st in seen:
            continue
        cur = st
        while cur not in seen:
            seen.add(cur)
            x, y, dx, dy = cur
            nx, ny = x + dx, y + dy
            ndx, ndy = dx, dy
            if nx == 0 or nx == 2 * m or (nx, ny) in h_walls:
                ndx = -ndx
            if ny == 0 or ny == 2 * n or (nx, ny) in v_walls:
                ndy = -ndy
            cur = (nx, ny, ndx, ndy)
        directed_loops += 1
    require((directed_loops & 1) == 0, "odd directed loop count")
    return directed_loops // 2


def oriented_corner_plait_and_potentials(
    m: int, n: int, edges: list[tuple[int, int, str, int, int]], mask: int, check_potentials: bool
) -> int:
    """Checkerboard-oriented 4mn permutation in corner coordinates (r, c, dr, dc)
    matching our Lean formalization, with optional verification of exact p(v) + q(g) decomposition."""
    h_trans = [[False] * (n - 1) for _ in range(m)]
    v_trans = [[False] * n for _ in range(m - 1)]
    for idx, (_u, _v, orient, r, c) in enumerate(edges):
        if (mask >> idx) & 1:
            if orient == "H":
                h_trans[r][c] = True
            else:
                v_trans[r][c] = True

    def corner_to_side(r: int, c: int, dr: int, dc: int) -> int:
        if (r + c) % 2 == 0:
            if dr == 0 and dc == 1:
                return 0
            if dr == 1 and dc == 1:
                return 1
            if dr == 1 and dc == 0:
                return 2
            return 3
        else:
            if dr == 0 and dc == 0:
                return 0
            if dr == 0 and dc == 1:
                return 1
            if dr == 1 and dc == 1:
                return 2
            return 3

    def step_side(r: int, c: int, s: int) -> tuple[int, int, int]:
        sout = (s + 1) % 4 if ((r + c) % 2 == 0) else (s + 3) % 4
        if sout == 0:
            return (r - 1, c, 2) if (r > 0 and v_trans[r - 1][c]) else (r, c, 0)
        if sout == 1:
            return (r, c + 1, 3) if (c + 1 < n and h_trans[r][c]) else (r, c, 1)
        if sout == 2:
            return (r + 1, c, 0) if (r + 1 < m and v_trans[r][c]) else (r, c, 2)
        return (r, c - 1, 1) if (c > 0 and h_trans[r][c - 1]) else (r, c, 3)

    cyc_id: dict[tuple[int, int, int], int] = {}
    num_cycs = 0
    for r in range(m):
        for c in range(n):
            for s in range(4):
                st = (r, c, s)
                if st in cyc_id:
                    continue
                cur = st
                while cur not in cyc_id:
                    cyc_id[cur] = num_cycs
                    cur = step_side(*cur)
                num_cycs += 1

    if check_potentials:
        for alpha in range(num_cycs):
            def fc(r: int, c: int, dr: int, dc: int) -> int:
                return 1 if cyc_id[(r, c, corner_to_side(r, c, dr, dc))] == alpha else 0

            q = [[0] * (n + 1) for _ in range(m + 1)]
            for r in range(m):
                for c in range(1, n + 1):
                    q[r + 1][c] = q[r][c] ^ fc(r, c - 1, 0, 1) ^ fc(r, c - 1, 1, 1)
            for c in range(n + 1):
                require(q[0][c] == 0 and q[m][c] == 0, "horizontal boundary potential nonzero")
            for r in range(m + 1):
                require(q[r][0] == 0 and q[r][n] == 0, "vertical boundary potential nonzero")
            p = [[fc(r, c, 0, 0) ^ q[r][c] for c in range(n)] for r in range(m)]
            for r in range(m):
                for c in range(n):
                    for dr in (0, 1):
                        for dc in (0, 1):
                            require(fc(r, c, dr, dc) == (p[r][c] ^ q[r + dr][c + dc]),
                                    "potential decomposition p+q failed")
    return num_cycs


def cycle_gram_invariants(
    V: int, edges: list[tuple[int, int, str, int, int]], mask: int
) -> tuple[int, int, int, int]:
    """Return (k(T), nu(T), dim_bicycle(T), rank_F2(C_T C_T^T)) independently from graph homology."""
    active = [(edges[i][0], edges[i][1]) for i in range(len(edges)) if (mask >> i) & 1]
    E_cnt = len(active)
    adj: list[list[tuple[int, int]]] = [[] for _ in range(V)]
    for pos, (u, v) in enumerate(active):
        adj[u].append((v, pos))
        adj[v].append((u, pos))

    seen = [False] * V
    parent = [-1] * V
    parent_edge = [-1] * V
    depth = [0] * V
    tree_edges: set[int] = set()
    k = 0
    for s in range(V):
        if seen[s]:
            continue
        k += 1
        stack = [s]
        seen[s] = True
        while stack:
            u = stack.pop()
            for v, pos in adj[u]:
                if not seen[v]:
                    seen[v] = True
                    parent[v] = u
                    parent_edge[v] = pos
                    depth[v] = depth[u] + 1
                    tree_edges.add(pos)
                    stack.append(v)

    nu = E_cnt - V + k
    cycles: list[int] = []
    for pos, (u, v) in enumerate(active):
        if pos in tree_edges:
            continue
        cmask = 1 << pos
        a, b = u, v
        while depth[a] > depth[b]:
            cmask |= 1 << parent_edge[a]
            a = parent[a]
        while depth[b] > depth[a]:
            cmask |= 1 << parent_edge[b]
            b = parent[b]
        while a != b:
            cmask |= (1 << parent_edge[a]) | (1 << parent_edge[b])
            a = parent[a]
            b = parent[b]
        cycles.append(cmask)

    require(len(cycles) == nu, "fundamental cycle count mismatch")
    gram_rows: list[int] = []
    for i in range(nu):
        ci = cycles[i]
        require((ci.bit_count() & 1) == 0, "odd cycle in bipartite grid")
        row = 0
        for j in range(nu):
            if (ci & cycles[j]).bit_count() & 1:
                row |= 1 << j
        require(((row >> i) & 1) == 0, "nonzero diagonal in bipartite cycle Gram")
        gram_rows.append(row)

    rk = f2_rank(gram_rows)
    require((rk & 1) == 0, "odd rank in bipartite cycle Gram")
    dim_bic = nu - rk
    return k, nu, dim_bic, rk


def verify_suite2_sona_exhaustive() -> dict[str, object]:
    expected = {
        "2x2": (16, 4, 0, 4),
        "2x3": (128, 15, 1, 16),
        "2x4": (1024, 56, 8, 64),
        "3x3": (4096, 192, 48, 240),
    }
    summaries: dict[str, object] = {}
    total_configs = 0
    for m, n in ((2, 2), (2, 3), (2, 4), (3, 3)):
        label = f"{m}x{n}"
        V = m * n
        edges = build_grid_edges(m, n)
        total = 1 << len(edges)
        trees = 0
        nontrees = 0
        nontree_masks: list[int] = []
        # Check potential decomposition on ALL 2x2, 2x3, 2x4 and sampled 3x3 (stride 16)
        for mask in range(total):
            c_ray = raytrace_plait_loops(m, n, edges, mask)
            check_pot = (total <= 1024) or ((mask & 15) == 0)
            c_ori = oriented_corner_plait_and_potentials(m, n, edges, mask, check_pot)
            require(c_ray == c_ori, f"ray vs oriented mismatch on {label} mask={mask}")
            k, nu, dim_bic, rk = cycle_gram_invariants(V, edges, mask)
            require(c_ray == k + dim_bic, f"bicycle rank formula mismatch on {label} mask={mask}")
            require(c_ray == (k + nu) - rk, f"ribbon minus rank mismatch on {label} mask={mask}")
            if c_ray == 1:
                require(k == 1 and (nu & 1) == 0 and rk == nu,
                        f"monolinear parity violation on {label} mask={mask}")
                if nu == 0:
                    trees += 1
                else:
                    nontrees += 1
                    nontree_masks.append(mask)
            total_configs += 1
        exp_tot, exp_tr, exp_nt, exp_all = expected[label]
        require(total == exp_tot and trees == exp_tr and nontrees == exp_nt
                and trees + nontrees == exp_all, f"census mismatch on {label}")
        summaries[label] = {
            "subsets_checked": total,
            "spanning_trees": trees,
            "nontree_monolinear": nontrees,
            "total_monolinear": trees + nontrees,
            "nontree_witness_sample": nontree_masks[:8],
        }
    require(total_configs == 5264, f"total exhaustive configs {total_configs} != 5264")
    return {
        "total_exhaustive_configs": total_configs,
        "odd_nullity_monolinear_found": 0,
        "grids": summaries,
    }


def verify_suite3_3x4_and_bare_grids() -> dict[str, object]:
    # Full 3x4 unit-square alternating Gram matrix (2x3 dual grid adjacency) & exact F2 inverse
    G34 = [
        [0, 1, 0, 1, 0, 0],
        [1, 0, 1, 0, 1, 0],
        [0, 1, 0, 0, 0, 1],
        [1, 0, 0, 0, 1, 0],
        [0, 1, 0, 1, 0, 1],
        [0, 0, 1, 0, 1, 0],
    ]
    G34_inv = [
        [0, 1, 0, 0, 0, 1],
        [1, 0, 1, 0, 1, 0],
        [0, 1, 0, 1, 0, 0],
        [0, 0, 1, 0, 1, 0],
        [0, 1, 0, 1, 0, 1],
        [1, 0, 0, 0, 1, 0],
    ]
    I6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    require(f2_mat_mul(G34, G34_inv) == I6, "G34 * G34_inv != I6")
    require(f2_mat_mul(G34_inv, G34) == I6, "G34_inv * G34 != I6")
    for i in range(6):
        require(G34[i][i] == 0, "G34 diagonal nonzero")
        for j in range(6):
            require(G34[i][j] == G34[j][i], "G34 not symmetric")

    V34 = 12
    E34 = build_grid_edges(3, 4)
    full34 = (1 << len(E34)) - 1
    cp34 = raytrace_plait_loops(3, 4, E34, full34)
    k34, nu34, bic34, rk34 = cycle_gram_invariants(V34, E34, full34)
    require(cp34 == 1 and k34 == 1 and nu34 == 6 and bic34 == 0 and rk34 == 6,
            "full 3x4 invariant mismatch")

    rng = random.Random(20270511)
    for _ in range(300):
        mask = rng.randrange(0, 1 << len(E34))
        cp = raytrace_plait_loops(3, 4, E34, mask)
        k, nu, bic, rk = cycle_gram_invariants(V34, E34, mask)
        require(cp == k + bic and cp == (k + nu) - rk, "3x4 random subset mismatch")

    # Bare grids 1 <= m, n <= 7 (all 49 grids): full cycle-Gram + raytrace + gcd(m, n) - 1
    bare_49_ok = 0
    for m in range(1, 8):
        for n in range(1, 8):
            edges = build_grid_edges(m, n)
            full = (1 << len(edges)) - 1
            cp = raytrace_plait_loops(m, n, edges, full)
            k, nu, bic, rk = cycle_gram_invariants(m * n, edges, full)
            g = math.gcd(m, n)
            require(cp == g and k == 1 and bic == g - 1 and nu - rk == g - 1,
                    f"bare grid {m}x{n} mismatch")
            bare_49_ok += 1

    # Extended bare-grid oriented check up to 12 x 12 (144 grids)
    bare_144_ok = 0
    for m in range(1, 13):
        for n in range(1, 13):
            edges = build_grid_edges(m, n)
            full = (1 << len(edges)) - 1
            co = oriented_corner_plait_and_potentials(m, n, edges, full, False)
            require(co == math.gcd(m, n), f"extended bare grid {m}x{n} mismatch")
            bare_144_ok += 1

    return {
        "grid_3x4_full": {"c_p": cp34, "nu": nu34, "gram_rank_f2": rk34, "det_f2": 1},
        "grid_3x4_random_checked": 300,
        "bare_grids_1to7_full_gram_checked": bare_49_ok,
        "bare_grids_1to12_plait_eq_gcd_checked": bare_144_ok,
    }


# =============================================================================
# Suite 4 & 5: Andean Yupana Radix-b Dichotomy + Guaman Poma + Binary CSA
# =============================================================================

def yupana_step(b: int, x: int, y: int, xp: int, yp: int) -> int:
    return ((x + y) % b) + ((xp + yp) // b)


def yupana_word_add(b: int, a: list[int], c: list[int]) -> list[int]:
    L = len(a)
    out = [0] * (L + 1)
    for i in range(L + 1):
        r = (a[i] + c[i]) % b if i < L else 0
        q = (a[i - 1] + c[i - 1]) // b if i > 0 else 0
        out[i] = r + q
    return out


def radix_val(b: int, digits: list[int]) -> int:
    total = 0
    p = 1
    for d in digits:
        total += d * p
        p *= b
    return total


def verify_suite4_yupana_dichotomy() -> dict[str, object]:
    exhaustive_radix: dict[str, dict[str, int]] = {}
    for b in range(3, 11):
        # Verify D in 1..b-1 fail with explicit witnesses
        for D in range(1, b):
            if D + 1 < b:
                require(yupana_step(b, D, 1, 0, 0) > D, f"below-radix witness failed b={b} D={D}")
            else:
                require(yupana_step(b, D, 0, D, D) > D, f"D=b-1 witness failed b={b}")

        # Exhaustive quadruple check at D = b
        fails_b = 0
        for x in range(b + 1):
            for y in range(b + 1):
                w = (x + y) % b
                for xp in range(b + 1):
                    for yp in range(b + 1):
                        z = w + (xp + yp) // b
                        if z > b:
                            require(w == b - 1 and xp == b and yp == b, "unexpected fail quadruple")
                            fails_b += 1
        require(fails_b == b + 2, f"fail count at b={b}, D={b}: got {fails_b}, expected {b + 2}")

        # Exhaustive quadruple check at D = b + 1 and D = b + 2
        max_z_succ = 0
        for x in range(b + 2):
            for y in range(b + 2):
                w = (x + y) % b
                for xp in range(b + 2):
                    for yp in range(b + 2):
                        z = w + (xp + yp) // b
                        require(z <= b + 1, f"closure failed at b={b}, D={b + 1}")
                        if z > max_z_succ:
                            max_z_succ = z
        require(max_z_succ == b + 1, f"D=b+1 not tight at b={b}")

        exhaustive_radix[str(b)] = {
            "D_min": b + 1,
            "fails_at_D_eq_b": fails_b,
            "max_z_at_D_min": max_z_succ,
        }

    # Algebraic identity check (b-2)*(D-b) >= 1 <=> max_z <= D across b=3..32, D=1..48
    alg_pairs = 0
    for b in range(3, 33):
        for D in range(1, 49):
            max_z = (b - 1) + (2 * D) // b if D >= b - 1 else (2 * D if 2 * D < b else (b - 1) + (2 * D) // b)
            closed_expected = (D >= b + 1)
            if closed_expected:
                require((b - 2) * (D - b) >= 1 and (b - 1) + (2 * D) // b <= D,
                        f"algebraic closure failed at b={b}, D={D}")
            else:
                if D == b:
                    require(yupana_step(b, b - 1, 0, b, b) == b + 1, f"D=b witness failed b={b}")
                elif D == b - 1:
                    require(yupana_step(b, D, 0, D, D) >= D + 1, f"D=b-1 witness failed b={b}")
                else:
                    require(yupana_step(b, D, 1, 0, 0) == D + 1, f"D<b-1 witness failed b={b}, D={D}")
            alg_pairs += 1

    # Binary b = 2 universal impossibility for D = 1..128
    for D in range(1, 129):
        z = yupana_step(2, 1, 0, D, D)
        require(z == D + 1 and z > D, f"binary impossibility witness failed at D={D}")
        require(1 + (2 * D) // 2 == D + 1, f"binary max output mismatch at D={D}")

    # Multi-digit word addition value preservation + radius <= 1
    rng = random.Random(20270511)
    word_trials = 0
    for b in (3, 5, 10, 16):
        D = b + 1
        for _ in range(500):
            a = [rng.randint(0, D) for _ in range(8)]
            c = [rng.randint(0, D) for _ in range(8)]
            z = yupana_word_add(b, a, c)
            require(all(0 <= d <= D for d in z), "word add exited {0..D}")
            require(radix_val(b, z) == radix_val(b, a) + radix_val(b, c), "word add value mismatch")
            # Perturb column 2 and verify columns outside {2, 3} are unchanged!
            a2 = a[:]
            a2[2] = (a2[2] + 1) % (D + 1)
            z2 = yupana_word_add(b, a2, c)
            for idx in range(len(z)):
                if idx not in (2, 3):
                    require(z2[idx] == z[idx], f"locality radius > 1 at idx={idx}")
            word_trials += 1

    return {
        "exhaustive_radix_3_to_10": exhaustive_radix,
        "algebraic_grid_b3_32_D1_48_checked": alg_pairs,
        "binary_b2_impossibility_D1_to_128_all_hit_D_plus_1": True,
        "word_add_exact_and_radius1_trials": word_trials,
    }


def verify_suite5_guaman_poma_and_csa() -> dict[str, object]:
    weights = (1, 2, 3, 5)
    by_val: dict[int, list[int]] = {}
    for m in range(16):
        v = sum(weights[i] for i in range(4) if (m >> i) & 1)
        by_val.setdefault(v, []).append(m)
    require(sorted(by_val.keys()) == list(range(12)), "Guaman Poma image != 0..11")
    require(12 not in by_val, "12 unexpectedly in Guaman Poma image")
    collisions = sorted(v for v, ms in by_val.items() if len(ms) > 1)
    require(collisions == [3, 5, 6, 8], f"collision set mismatch: {collisions}")

    # Binary 3:2 carry-save compressor exhaustive check (8 inputs)
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                s = (x + y + z) % 2
                c = (x + y + z) // 2
                require(s in (0, 1) and c in (0, 1) and x + y + z == s + 2 * c, "3:2 CSA failed")

    # Avizienis signed-digit b=10, a=6 (digits -6..6) closure check (13^4 = 28,561 quadruples)
    aviz_fails = 0
    for x in range(-6, 7):
        for y in range(-6, 7):
            s = x + y
            if s >= 6:
                w = s - 10
            elif s <= -6:
                w = s + 10
            else:
                w = s
            for xp in range(-6, 7):
                for yp in range(-6, 7):
                    sp = xp + yp
                    t = 1 if sp >= 6 else (-1 if sp <= -6 else 0)
                    z = w + t
                    if not (-6 <= z <= 6):
                        aviz_fails += 1
    require(aviz_fails == 0, f"Avizienis b=10, a=6 had {aviz_fails} failures")

    return {
        "guaman_poma_1235_image": "0..11 (16 masks)",
        "guaman_poma_collisions": collisions,
        "binary_3to2_csa_exhaustive_8_cases": "PASS",
        "avizienis_b10_a6_quadruples_checked": 13 ** 4,
        "avizienis_b10_a6_failures": aviz_fails,
    }


def main() -> int:
    report = {
        "status": "PASS",
        "suite1_f2_alternating_darboux": verify_suite1_f2_alternating_darboux(),
        "suite2_sona_exhaustive_5264": verify_suite2_sona_exhaustive(),
        "suite3_sona_3x4_and_bare_grids": verify_suite3_3x4_and_bare_grids(),
        "suite4_yupana_radix_dichotomy": verify_suite4_yupana_dichotomy(),
        "suite5_guaman_poma_and_csa": verify_suite5_guaman_poma_and_csa(),
    }
    print(json.dumps(report, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
