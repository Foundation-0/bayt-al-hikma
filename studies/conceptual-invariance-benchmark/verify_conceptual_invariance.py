#!/usr/bin/env python3
"""Standalone Cross-Language Conceptual-Invariance Benchmark and Verifier.

Addresses Foundation-0/bayt-al-hikma#43 with:
  1. One shared, deterministic, three-level-disjoint JSONL fixture
     (`clci_benchmark_items.jsonl`) with zero world overlap, zero template-family
     overlap, zero surface overlap across splits, and full held-out Swahili
     language isolation (resolving all three prior HOLD conditions).
  2. Exact rational (`fractions.Fraction` and `int`) verification of six
     cross-tradition bare mathematical operators (Euclidean/Kuttaka/Dayan CRT,
     Fangcheng/Gaussian elimination, Brahmagupta-Chakravala/Pell 61 & 67,
     Pingala binary/Gray bijection, Chokwe Sona gcd(m, n) Eulerian loops, and
     Andean Khipu base-10/zero-knot invariants).
  3. Exact rational measurement of what disappears under coarsening or
     translation: dotless Arabic rasm Renyi-2 collision inflation C_2(rasm) > C_2(raw),
     strict invariant-only vs residual-retaining decoding on quotation/wordplay
     controls and adversarial minimal pairs (negation, role swap, quantifier
     scope, evidentiality/modality), and lossy signed-sum vs reversible state.

Properties:
  - Python 3 standard library only (`fractions.Fraction` and `int`, zero floats).
  - Zero bare `assert` statements (safe under `-I -B`, `-I -O -B`, `-I -B -W error`).
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import gcd
from pathlib import Path
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ============================================================================
# 1. Six Cross-Tradition Bare Mathematical Operators (Exact Survival Checks)
# ============================================================================
def extended_gcd(a: int, b: int) -> tuple[int, int, int]:
    """Euclidean / Kuttaka / Dayan extended gcd returning (g, x, y) with a*x + b*y = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def noncoprime_crt(congruences: list[tuple[int, int]]) -> tuple[int, int]:
    """Qin Jiushao Dayan Qiuyishu / generalized non-coprime CRT solver."""
    r0, m0 = 0, 1
    for r1, m1 in congruences:
        g, u, _ = extended_gcd(m0, m1)
        require((r1 - r0) % g == 0, f"inconsistent CRT ({r0} mod {m0}, {r1} mod {m1})")
        lcm_m = (m0 // g) * m1
        step = ((r1 - r0) // g) * u
        r0 = (r0 + m0 * step) % lcm_m
        m0 = lcm_m
    return r0, m0


def fangcheng_solve(col_matrix: list[list[int]], rhs: list[int]) -> list[Fraction]:
    """Nine Chapters Fangcheng column-major elimination converted to exact Fraction vector."""
    n = len(rhs)
    # Build row-major augmented matrix from column-major tableau
    mat = [[Fraction(col_matrix[c][r]) for c in range(n)] + [Fraction(rhs[r])] for r in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if mat[r][col] != 0:
                piv = r
                break
        require(piv >= 0, "singular system in fangcheng_solve")
        mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        for j in range(col, n + 1):
            mat[col][j] /= pv
        for r in range(n):
            if r != col and mat[r][col] != 0:
                fac = mat[r][col]
                for j in range(col, n + 1):
                    mat[r][j] -= fac * mat[col][j]
    return [mat[i][n] for i in range(n)]


def sona_loop_count_by_traversal(m: int, n: int) -> int:
    """Directly trace closed bounce loops on an (m, n) Chokwe Sona dot grid.

    In doubled coordinates X in [0, 2m], Y in [0, 2n], each cell (i, j) has
    four diagonal half-segments between wall midpoints. Interior midpoints
    continue straight; boundary walls reflect velocity. Each undirected Sona
    loop is traced once in each direction (2 directed cycles).
    """
    states: set[tuple[int, int, int, int]] = set()
    for i in range(m):
        for j in range(n):
            segs = [
                ((2 * i, 2 * j + 1), (2 * i + 1, 2 * j + 2)),
                ((2 * i + 1, 2 * j), (2 * i + 2, 2 * j + 1)),
                ((2 * i, 2 * j + 1), (2 * i + 1, 2 * j)),
                ((2 * i + 1, 2 * j + 2), (2 * i + 2, 2 * j + 1)),
            ]
            for (x1, y1), (x2, y2) in segs:
                dx, dy = x2 - x1, y2 - y1
                states.add((x1, y1, dx, dy))
                states.add((x2, y2, -dx, -dy))

    def step(st: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        x, y, dx, dy = st
        nx, ny = x + dx, y + dy
        ndx, ndy = dx, dy
        if nx == 0 or nx == 2 * m:
            ndx = -ndx
        if ny == 0 or ny == 2 * n:
            ndy = -ndy
        return (nx, ny, ndx, ndy)

    visited: set[tuple[int, int, int, int]] = set()
    directed_cycles = 0
    for st in sorted(states):
        if st in visited:
            continue
        cur = st
        while cur not in visited:
            visited.add(cur)
            cur = step(cur)
        directed_cycles += 1
    # Each undirected closed Sona loop is traced once in each direction (2 directed cycles).
    require(directed_cycles % 2 == 0, f"odd directed cycle count {directed_cycles}")
    return directed_cycles // 2


def verify_six_tradition_operators() -> dict:
    # 1. Euclidean / Kuttaka / Dayan CRT isomorphism
    bezout_cases = [(252, 105), (176, 29), (1001, 273), (61, 37)]
    for a, b in bezout_cases:
        g, x, y = extended_gcd(a, b)
        require(g == gcd(a, b) and a * x + b * y == g, f"Bezout failed for ({a},{b})")
    # Sunzi / Dayan classic & non-coprime Qin Jiushao example
    sol_sunzi, mod_sunzi = noncoprime_crt([(2, 3), (3, 5), (2, 7)])
    require((sol_sunzi, mod_sunzi) == (23, 105), "Sunzi CRT failed")
    sol_qin, mod_qin = noncoprime_crt([(11, 12), (17, 18), (11, 24)])
    require((sol_qin, mod_qin) == (35, 72), f"Qin Jiushao non-coprime CRT failed: {(sol_qin, mod_qin)}")

    # 2. Fangcheng (Nine Chapters Ch. 8 #1: 3x+2y+z=39, 2x+3y+z=34, x+2y+3z=26) vs Gaussian
    # Column-major Fangcheng tableau: col 0=[3,2,1], col 1=[2,3,2], col 2=[1,1,3]
    sol_fc = fangcheng_solve([[3, 2, 1], [2, 3, 2], [1, 1, 3]], [39, 34, 26])
    require(sol_fc == [Fraction(37, 4), Fraction(17, 4), Fraction(11, 4)], f"Fangcheng Ch8#1 failed: {sol_fc}")

    # 3. Brahmagupta-Chakravala composition + Bhaskara II Pell D=61, D=67
    for D, x1, y1, x2, y2 in [(61, 8, 1, 39, 5), (67, 8, 1, 27, 3), (92, 10, 1, 19, 2)]:
        lhs = (x1 * x1 - D * y1 * y1) * (x2 * x2 - D * y2 * y2)
        xc, yc = x1 * x2 + D * y1 * y2, x1 * y2 + y1 * x2
        rhs = xc * xc - D * yc * yc
        require(lhs == rhs, "Brahmagupta composition failed")
    require(1766319049**2 - 61 * 226153980**2 == 1, "Bhaskara D=61 failed")
    require(48842**2 - 67 * 5967**2 == 1, "Bhaskara D=67 failed")

    # 4. Pingala binary / reflected Gray code bijection for n = 1..8
    for nbits in range(1, 9):
        limit = 1 << nbits
        seen = set()
        prev_g = None
        for k in range(limit):
            g = k ^ (k >> 1)
            seen.add(g)
            # Unrank via cumulative XOR
            u = g
            shift = 1
            while shift < nbits:
                u ^= u >> shift
                shift <<= 1
            require(u == k, f"Pingala Gray unrank failed n={nbits}, k={k}")
            if prev_g is not None:
                diff = g ^ prev_g
                require(diff > 0 and (diff & (diff - 1)) == 0, "Gray step not 1-bit")
            prev_g = g
        require(len(seen) == limit, f"Pingala Gray not bijective for n={nbits}")

    # 5. Chokwe Sona loop count == gcd(m, n) for all 1 <= m, n <= 12 (144 grids)
    sona_checked = 0
    sona_single_loops = 0
    for m in range(1, 13):
        for n in range(1, 13):
            loops = sona_loop_count_by_traversal(m, n)
            require(loops == gcd(m, n), f"Sona ({m},{n}): loops={loops} != gcd={gcd(m,n)}")
            sona_checked += 1
            if loops == 1:
                sona_single_loops += 1

    # 6. Andean Khipu positional base-10, zero-knot necessity, and summary-cord conservation
    pendant_cords = [
        (3, 0, 5),  # 305 (explicit zero knot in tens place)
        (1, 4, 0),  # 140 (explicit zero knot in units place)
        (0, 8, 7),  # 087
        (2, 0, 0),  # 200
    ]
    total = sum(100 * h + 10 * t + u for h, t, u in pendant_cords)
    summary_cord = (7, 3, 2)  # 732
    require(total == 100 * summary_cord[0] + 10 * summary_cord[1] + summary_cord[2] == 732, "Khipu sum failed")
    # Dropping the zero knot on (3, 0, 5) collapses 305 -> 35 != 305
    require(100 * 3 + 5 != 10 * 3 + 5, "Khipu zero-knot distinction failed")

    return {
        "crt_sunzi_23_mod_105": [sol_sunzi, mod_sunzi],
        "crt_qin_jiushao_noncoprime": [sol_qin, mod_qin],
        "fangcheng_ch8_1": [str(v) for v in sol_fc],
        "pell_d61_and_d67_verified": True,
        "pingala_gray_widths_verified": "1..8 (510 codewords)",
        "sona_grids_verified": sona_checked,
        "sona_single_loop_grids": sona_single_loops,
        "khipu_summary_total": total,
    }


# ============================================================================
# 2. Shared Three-Level-Disjoint Multilingual Benchmark Fixture (CLCI v0.1)
# ============================================================================
def build_clci_fixture_items() -> list[dict]:
    """Deterministically build the shared, three-level-disjoint CLCI-Bench fixture.

    Strict three-level disjointness (remedying all three prior HOLD conditions):
      - `world_id`: strictly disjoint across ALL 4 splits.
      - `family_id`: strictly disjoint across ALL 4 splits.
      - `surface`: strictly disjoint across ALL 4 splits.
      - Held-out Swahili (`sw`) appears ONLY in `test_unseen_lang_sw`, with
        dedicated worlds (`W301..W306`) and dedicated families (`F301..F303`).
    """
    items: list[dict] = []

    def add_item(
        item_id: str,
        world_id: str,
        split: str,
        family_id: str,
        language: str,
        script: str,
        surface: str,
        paraphrase_group_id: str,
        adversarial_pair_id: str | None,
        nodes: list[dict],
        hyperedges: list[dict],
        task_family: str,
        query: str,
        answer: str,
        answer_type: str,
        status: str,
        native_authored: bool,
        is_quotation: bool = False,
        is_wordplay: bool = False,
        expression_residual: str = "",
    ) -> None:
        items.append(
            {
                "item_id": item_id,
                "world_id": world_id,
                "split": split,
                "family_id": family_id,
                "language": language,
                "script": script,
                "surface": surface,
                "paraphrase_group_id": paraphrase_group_id,
                "adversarial_pair_id": adversarial_pair_id,
                "concept_hypergraph": {"nodes": nodes, "hyperedges": hyperedges},
                "task": {
                    "family": task_family,
                    "query": query,
                    "answer": answer,
                    "answer_type": answer_type,
                },
                "annotation": {"status": status, "native_authored": native_authored},
                "controls": {
                    "is_quotation": is_quotation,
                    "is_wordplay": is_wordplay,
                    "expression_residual": expression_residual,
                },
            }
        )

    # --- SPLIT 1: train (worlds W001..W010, families F001..F005) ---
    # F001: Cross-language remainder/division worlds (ar, en, sa, zh, el, la)
    for idx, (wid, a, b, rem) in enumerate([(1, 23, 3, 2), (2, 35, 12, 11)], start=1):
        w_id = f"W00{idx}"
        nodes = [
            {"id": "n1", "type": "quantity", "label": str(a)},
            {"id": "n2", "type": "quantity", "label": str(b)},
            {"id": "n3", "type": "quantity", "label": str(rem)},
        ]
        edges = [{"id": "e1", "type": "remainder", "role_tuple": ["dividend", "divisor", "residue"], "members": ["n1", "n2", "n3"]}]
        surfaces = [
            ("ar", "Arab", f"باقي قسمة {a} على {b} يساوي {rem}", True),
            ("en", "Latn", f"Dividing {a} by {b} leaves remainder {rem}.", True),
            ("en", "Latn", f"The residue of {a} modulo {b} equals {rem}.", True),
            ("sa", "Latn", f"{a} bhajye {b} bhajake sesah {rem}.", False),
            ("zh", "Hani", f"以{b}除{a}餘{rem}", True),
            ("el", "Grek", f"Του {a} διαιρουμενου δια {b} το υπολοιπον εστι {rem}.", False),
            ("la", "Latn", f"Diviso {a} per {b} residuum est {rem}.", False),
        ]
        for k, (lang, scr, surf, nat) in enumerate(surfaces, start=1):
            add_item(
                f"TR-F001-{idx}-{k}", w_id, "train", "F001", lang, scr, surf,
                f"PG-{w_id}", None, nodes, edges, "numerical", f"remainder({a},{b})", str(rem), "int", "gold", nat,
            )

    # F002: Adversarial minimal pairs (role swap & negation) on train worlds W003..W006
    # W003 vs W004: Role swap (agent vs patient)
    n_w3 = [{"id": "e1", "type": "entity", "label": "Al-Biruni"}, {"id": "e2", "type": "entity", "label": "Ibn Sina"}]
    add_item(
        "TR-F002-1a", "W003", "train", "F002", "ar", "Arab", "أرسل البيروني المسألة إلى ابن سينا",
        "PG-W003", "AP-TR-ROLE-1", n_w3,
        [{"id": "h1", "type": "send_problem", "role_tuple": ["agent", "recipient"], "members": ["e1", "e2"]}],
        "relational", "agent(send_problem)", "Al-Biruni", "entity", "gold", True,
    )
    add_item(
        "TR-F002-1b", "W003", "train", "F002", "en", "Latn", "Al-Biruni sent the problem to Ibn Sina.",
        "PG-W003", "AP-TR-ROLE-1", n_w3,
        [{"id": "h1", "type": "send_problem", "role_tuple": ["agent", "recipient"], "members": ["e1", "e2"]}],
        "relational", "agent(send_problem)", "Al-Biruni", "entity", "gold", True,
    )
    add_item(
        "TR-F002-2a", "W004", "train", "F002", "ar", "Arab", "أرسل ابن سينا المسألة إلى البيروني",
        "PG-W004", "AP-TR-ROLE-1", n_w3,
        [{"id": "h1", "type": "send_problem", "role_tuple": ["agent", "recipient"], "members": ["e2", "e1"]}],
        "relational", "agent(send_problem)", "Ibn Sina", "entity", "gold", True,
    )
    add_item(
        "TR-F002-2b", "W004", "train", "F002", "en", "Latn", "Ibn Sina sent the problem to Al-Biruni.",
        "PG-W004", "AP-TR-ROLE-1", n_w3,
        [{"id": "h1", "type": "send_problem", "role_tuple": ["agent", "recipient"], "members": ["e2", "e1"]}],
        "relational", "agent(send_problem)", "Ibn Sina", "entity", "gold", True,
    )

    # W005 vs W006: Negation operator node (first-class)
    n_pos = [{"id": "p1", "type": "proposition", "label": "single_loop_grid_3_5"}, {"id": "op", "type": "operator", "label": "asserted"}]
    n_neg = [{"id": "p1", "type": "proposition", "label": "single_loop_grid_3_5"}, {"id": "op", "type": "operator", "label": "negated"}]
    add_item(
        "TR-F003-1a", "W005", "train", "F003", "en", "Latn", "A 3 by 5 Sona grid closes in a single loop.",
        "PG-W005", "AP-TR-NEG-1", n_pos,
        [{"id": "h1", "type": "polarity", "role_tuple": ["prop", "op"], "members": ["p1", "op"]}],
        "entailment", "holds(single_loop_grid_3_5)", "true", "bool", "gold", True,
    )
    add_item(
        "TR-F003-1b", "W005", "train", "F003", "ar", "Arab", "شبكة سونا ثلاثة في خمسة تغلق في حلقة واحدة",
        "PG-W005", "AP-TR-NEG-1", n_pos,
        [{"id": "h1", "type": "polarity", "role_tuple": ["prop", "op"], "members": ["p1", "op"]}],
        "entailment", "holds(single_loop_grid_3_5)", "true", "bool", "gold", False,
    )
    add_item(
        "TR-F003-2a", "W006", "train", "F003", "en", "Latn", "A 3 by 5 Sona grid does not close in a single loop.",
        "PG-W006", "AP-TR-NEG-1", n_neg,
        [{"id": "h1", "type": "polarity", "role_tuple": ["prop", "op"], "members": ["p1", "op"]}],
        "entailment", "holds(single_loop_grid_3_5)", "false", "bool", "gold", True,
    )
    add_item(
        "TR-F003-2b", "W006", "train", "F003", "ar", "Arab", "شبكة سونا ثلاثة في خمسة لا تغلق في حلقة واحدة",
        "PG-W006", "AP-TR-NEG-1", n_neg,
        [{"id": "h1", "type": "polarity", "role_tuple": ["prop", "op"], "members": ["p1", "op"]}],
        "entailment", "holds(single_loop_grid_3_5)", "false", "bool", "gold", False,
    )

    # F004: Quechua evidentiality (direct -mi vs reportative -si; W007 vs W008, contested retained!)
    n_ev_dir = [{"id": "p1", "type": "proposition", "label": "cord_sum_732"}, {"id": "ev", "type": "evidentiality", "label": "direct_witness"}]
    n_ev_rep = [{"id": "p1", "type": "proposition", "label": "cord_sum_732"}, {"id": "ev", "type": "evidentiality", "label": "reportative"}]
    add_item(
        "TR-F004-1", "W007", "train", "F004", "qu", "Latn", "Khipu yupayqa qanchis pachak kimsa chunka iskayniyuqmi.",
        "PG-W007", "AP-TR-EV-1", n_ev_dir,
        [{"id": "h1", "type": "evidential_claim", "role_tuple": ["prop", "ev"], "members": ["p1", "ev"]}],
        "modality", "evidential_source(cord_sum_732)", "direct_witness", "enum", "contested", True,
    )
    add_item(
        "TR-F004-2", "W008", "train", "F004", "qu", "Latn", "Khipu yupayqa qanchis pachak kimsa chunka iskayniyuqsi.",
        "PG-W008", "AP-TR-EV-1", n_ev_rep,
        [{"id": "h1", "type": "evidential_claim", "role_tuple": ["prop", "ev"], "members": ["p1", "ev"]}],
        "modality", "evidential_source(cord_sum_732)", "reportative", "enum", "contested", True,
    )

    # F005: Train quotation/wordplay failure controls (W009, W010 share concept C, differ in residual R)
    n_quot = [{"id": "c1", "type": "proposition", "label": "identity_zero_sum_balance"}]
    e_quot = [{"id": "h1", "type": "concept_core", "role_tuple": ["core"], "members": ["c1"]}]
    add_item(
        "TR-F005-1", "W009", "train", "F005", "en", "Latn", "Exact quote A: 'balance restores zero'.",
        "PG-W009", "AP-TR-QUOT-1", n_quot, e_quot, "quotation", "verbatim_form",
        "balance restores zero", "string", "gold", True, is_quotation=True, expression_residual="balance restores zero",
    )
    add_item(
        "TR-F005-2", "W010", "train", "F005", "en", "Latn", "Exact quote B: 'zero returns by balance'.",
        "PG-W010", "AP-TR-QUOT-1", n_quot, e_quot, "quotation", "verbatim_form",
        "zero returns by balance", "string", "gold", True, is_quotation=True, expression_residual="zero returns by balance",
    )

    # --- SPLIT 2: val (worlds W101..W106, families F101..F103 — STRICTLY DISJOINT) ---
    # F101: Quantifier scope minimal pair (W101 vs W102)
    n_q1 = [{"id": "q1", "type": "quantifier", "label": "forall_exists"}, {"id": "p", "type": "proposition", "label": "bezout_witness"}]
    n_q2 = [{"id": "q1", "type": "quantifier", "label": "exists_forall"}, {"id": "p", "type": "proposition", "label": "bezout_witness"}]
    add_item(
        "VA-F101-1a", "W101", "val", "F101", "en", "Latn", "Every coprime pair has some Bezout witness.",
        "PG-W101", "AP-VA-SCOPE-1", n_q1,
        [{"id": "h1", "type": "scope", "role_tuple": ["quant", "prop"], "members": ["q1", "p"]}],
        "entailment", "quantifier_order", "forall_exists", "enum", "gold", True,
    )
    add_item(
        "VA-F101-1b", "W101", "val", "F101", "zh", "Hani", "凡互素之二數各有其衍數",
        "PG-W101", "AP-VA-SCOPE-1", n_q1,
        [{"id": "h1", "type": "scope", "role_tuple": ["quant", "prop"], "members": ["q1", "p"]}],
        "entailment", "quantifier_order", "forall_exists", "enum", "gold", True,
    )
    add_item(
        "VA-F101-2a", "W102", "val", "F101", "en", "Latn", "Some single Bezout witness works for every coprime pair.",
        "PG-W102", "AP-VA-SCOPE-1", n_q2,
        [{"id": "h1", "type": "scope", "role_tuple": ["quant", "prop"], "members": ["q1", "p"]}],
        "entailment", "quantifier_order", "exists_forall", "enum", "gold", True,
    )
    add_item(
        "VA-F101-2b", "W102", "val", "F101", "zh", "Hani", "有一衍數通於凡互素之二數",
        "PG-W102", "AP-VA-SCOPE-1", n_q2,
        [{"id": "h1", "type": "scope", "role_tuple": ["quant", "prop"], "members": ["q1", "p"]}],
        "entailment", "quantifier_order", "exists_forall", "enum", "gold", True,
    )

    # F102: Yoruba tonal/serial-verb minimal pair (W103 vs W104, contested preserved)
    n_yo1 = [{"id": "e1", "type": "entity", "label": "divisor_three"}, {"id": "op", "type": "action", "label": "splits_set"}]
    n_yo2 = [{"id": "e1", "type": "entity", "label": "divisor_three"}, {"id": "op", "type": "action", "label": "merges_set"}]
    add_item(
        "VA-F102-1", "W103", "val", "F102", "yo", "Latn", "Eeta pin egbe naa si ona meta.",
        "PG-W103", "AP-VA-YO-1", n_yo1,
        [{"id": "h1", "type": "serial_action", "role_tuple": ["agent", "act"], "members": ["e1", "op"]}],
        "relational", "action(divisor_three)", "splits_set", "enum", "contested", True,
    )
    add_item(
        "VA-F102-2", "W104", "val", "F102", "yo", "Latn", "Eeta darapo egbe meta di okan.",
        "PG-W104", "AP-VA-YO-1", n_yo2,
        [{"id": "h1", "type": "serial_action", "role_tuple": ["agent", "act"], "members": ["e1", "op"]}],
        "relational", "action(divisor_three)", "merges_set", "enum", "contested", True,
    )

    # F103: Validation wordplay control (W105 vs W106 share concept C, differ in residual R)
    n_wp = [{"id": "c1", "type": "proposition", "label": "parity_flip_one_bit"}]
    e_wp = [{"id": "h1", "type": "concept_core", "role_tuple": ["core"], "members": ["c1"]}]
    add_item(
        "VA-F103-1", "W105", "val", "F103", "en", "Latn", "Wordplay A: 'one bit flips the meter beat'.",
        "PG-W105", "AP-VA-WP-1", n_wp, e_wp, "wordplay", "surface_pun",
        "meter beat", "string", "gold", True, is_wordplay=True, expression_residual="meter beat",
    )
    add_item(
        "VA-F103-2", "W106", "val", "F103", "en", "Latn", "Wordplay B: 'one bit shifts the rhythm step'.",
        "PG-W106", "AP-VA-WP-1", n_wp, e_wp, "wordplay", "surface_pun",
        "rhythm step", "string", "gold", True, is_wordplay=True, expression_residual="rhythm step",
    )

    # --- SPLIT 3: test_unseen_worlds_and_families (worlds W201..W206, families F201..F203) ---
    # F201: Pell/Chakravala norm-1 verification across languages (W201, W202)
    n_p67 = [{"id": "d", "type": "quantity", "label": "67"}, {"id": "x", "type": "quantity", "label": "48842"}, {"id": "y", "type": "quantity", "label": "5967"}]
    e_p67 = [{"id": "h1", "type": "pell_norm_one", "role_tuple": ["D", "x", "y"], "members": ["d", "x", "y"]}]
    for k, (lang, scr, surf, nat) in enumerate([
        ("sa", "Latn", "Vargaprakrtau 67 gunake jyestham 48842 kanistham 5967 ksepah 1.", True),
        ("en", "Latn", "For multiplier 67, the minimal Pell pair is x = 48842 and y = 5967.", True),
        ("ar", "Arab", "لمعامل 67 الحل الأصغر لمعادلة بيل هو 48842 و 5967 بباقي واحد", False),
        ("la", "Latn", "Pro multiplicatore 67 quadratum 48842 minus 67 quadratum 5967 aequat 1.", False),
    ], start=1):
        add_item(
            f"TU-F201-1-{k}", "W201", "test_unseen_worlds_and_families", "F201", lang, scr, surf,
            "PG-W201", None, n_p67, e_p67, "numerical", "pell_x(67)", "48842", "int", "gold", nat,
        )

    # F202: Unseen contradiction/correction minimal pair (W202 vs W203)
    n_c1 = [{"id": "p", "type": "proposition", "label": "khipu_305_has_zero_tens"}, {"id": "m", "type": "modality", "label": "confirmed"}]
    n_c2 = [{"id": "p", "type": "proposition", "label": "khipu_305_has_zero_tens"}, {"id": "m", "type": "modality", "label": "refuted"}]
    add_item(
        "TU-F202-1a", "W202", "test_unseen_worlds_and_families", "F202", "en", "Latn", "The cord for 305 leaves the tens position unknotted.",
        "PG-W202", "AP-TU-CORR-1", n_c1,
        [{"id": "h1", "type": "status", "role_tuple": ["prop", "mod"], "members": ["p", "m"]}],
        "correction", "tens_unknotted(305)", "confirmed", "enum", "gold", True,
    )
    add_item(
        "TU-F202-1b", "W202", "test_unseen_worlds_and_families", "F202", "el", "Grek", "Ο δεσμος του 305 αφηνει την δεκαδα ανευ κομβου.",
        "PG-W202", "AP-TU-CORR-1", n_c1,
        [{"id": "h1", "type": "status", "role_tuple": ["prop", "mod"], "members": ["p", "m"]}],
        "correction", "tens_unknotted(305)", "confirmed", "enum", "gold", False,
    )
    add_item(
        "TU-F202-2a", "W203", "test_unseen_worlds_and_families", "F202", "en", "Latn", "The cord for 305 places a knot in the tens position.",
        "PG-W203", "AP-TU-CORR-1", n_c2,
        [{"id": "h1", "type": "status", "role_tuple": ["prop", "mod"], "members": ["p", "m"]}],
        "correction", "tens_unknotted(305)", "refuted", "enum", "gold", True,
    )
    add_item(
        "TU-F202-2b", "W203", "test_unseen_worlds_and_families", "F202", "el", "Grek", "Ο δεσμος του 305 τιθησι κομβον εις την δεκαδα.",
        "PG-W203", "AP-TU-CORR-1", n_c2,
        [{"id": "h1", "type": "status", "role_tuple": ["prop", "mod"], "members": ["p", "m"]}],
        "correction", "tens_unknotted(305)", "refuted", "enum", "gold", False,
    )

    # F203: Unseen quotation control (W204 vs W205)
    n_uq = [{"id": "c1", "type": "proposition", "label": "fangcheng_column_rule"}]
    e_uq = [{"id": "h1", "type": "concept_core", "role_tuple": ["core"], "members": ["c1"]}]
    add_item(
        "TU-F203-1", "W204", "test_unseen_worlds_and_families", "F203", "zh", "Hani", "直除右行以減左行",
        "PG-W204", "AP-TU-QUOT-1", n_uq, e_uq, "quotation", "verbatim_form",
        "直除右行以減左行", "string", "gold", True, is_quotation=True, expression_residual="直除右行以減左行",
    )
    add_item(
        "TU-F203-2", "W205", "test_unseen_worlds_and_families", "F203", "zh", "Hani", "以右行直除而減左行",
        "PG-W205", "AP-TU-QUOT-1", n_uq, e_uq, "quotation", "verbatim_form",
        "以右行直除而減左行", "string", "gold", True, is_quotation=True, expression_residual="以右行直除而減左行",
    )

    # --- SPLIT 4: test_unseen_lang_sw (Swahili ONLY, worlds W301..W306, families F301..F303) ---
    # F301: Swahili arithmetic world W301 (two paraphrases)
    n_sw1 = [{"id": "m", "type": "quantity", "label": "4"}, {"id": "n", "type": "quantity", "label": "6"}, {"id": "g", "type": "quantity", "label": "2"}]
    e_sw1 = [{"id": "h1", "type": "sona_loops", "role_tuple": ["rows", "cols", "loops"], "members": ["m", "n", "g"]}]
    add_item(
        "SW-F301-1", "W301", "test_unseen_lang_sw", "F301", "sw", "Latn",
        "Mchoro wa Sona wa safu nne kwa nguzo sita una mizunguko miwili.",
        "PG-W301", None, n_sw1, e_sw1, "numerical", "sona_loops(4,6)", "2", "int", "gold", True,
    )
    add_item(
        "SW-F301-2", "W301", "test_unseen_lang_sw", "F301", "sw", "Latn",
        "Gridi ya Sona yenye mistari minne na safu wima sita hufunga katika vitanzi viwili.",
        "PG-W301", None, n_sw1, e_sw1, "numerical", "sona_loops(4,6)", "2", "int", "gold", True,
    )

    # F302: Swahili adversarial negation minimal pair (W302 vs W303)
    n_sw2 = [{"id": "p", "type": "proposition", "label": "coprime_7_9"}, {"id": "op", "type": "operator", "label": "asserted"}]
    n_sw3 = [{"id": "p", "type": "proposition", "label": "coprime_7_9"}, {"id": "op", "type": "operator", "label": "negated"}]
    add_item(
        "SW-F302-1", "W302", "test_unseen_lang_sw", "F302", "sw", "Latn",
        "Saba na tisa hazina kigawanyo cha pamoja isipokuwa moja.",
        "PG-W302", "AP-SW-NEG-1", n_sw2,
        [{"id": "h1", "type": "polarity", "role_tuple": ["prop", "op"], "members": ["p", "op"]}],
        "entailment", "coprime(7,9)", "true", "bool", "gold", True,
    )
    add_item(
        "SW-F302-2", "W303", "test_unseen_lang_sw", "F302", "sw", "Latn",
        "Saba na tisa zina kigawanyo cha pamoja kikubwa kuliko moja.",
        "PG-W303", "AP-SW-NEG-1", n_sw3,
        [{"id": "h1", "type": "polarity", "role_tuple": ["prop", "op"], "members": ["p", "op"]}],
        "entailment", "coprime(7,9)", "false", "bool", "gold", True,
    )

    # F303: Swahili quotation failure control (W304 vs W305)
    n_swq = [{"id": "c1", "type": "proposition", "label": "swahili_balance_maxim"}]
    e_swq = [{"id": "h1", "type": "concept_core", "role_tuple": ["core"], "members": ["c1"]}]
    add_item(
        "SW-F303-1", "W304", "test_unseen_lang_sw", "F303", "sw", "Latn",
        "Nukuu ya kwanza: 'hesabu sawa hulinda haki'.",
        "PG-W304", "AP-SW-QUOT-1", n_swq, e_swq, "quotation", "verbatim_form",
        "hesabu sawa hulinda haki", "string", "gold", True, is_quotation=True, expression_residual="hesabu sawa hulinda haki",
    )
    add_item(
        "SW-F303-2", "W305", "test_unseen_lang_sw", "F303", "sw", "Latn",
        "Nukuu ya pili: 'haki hulindwa na hesabu sawa'.",
        "PG-W305", "AP-SW-QUOT-1", n_swq, e_swq, "quotation", "verbatim_form",
        "haki hulindwa na hesabu sawa", "string", "gold", True, is_quotation=True, expression_residual="haki hulindwa na hesabu sawa",
    )

    return items


def serialize_jsonl(items: list[dict]) -> str:
    return "".join(json.dumps(it, ensure_ascii=False, sort_keys=True) + "\n" for it in items)


# ============================================================================
# 3. Exact Verification of Split Isolation, Renyi-2 Rasm, and Decoder Arms
# ============================================================================
RASM_MAP = str.maketrans({
    "ب": "ٮ", "ت": "ٮ", "ث": "ٮ", "ن": "ٮ", "ي": "ى",
    "ج": "ح", "خ": "ح",
    "ذ": "د",
    "ز": "ر",
    "ش": "س",
    "ض": "ص",
    "ظ": "ط",
    "غ": "ع",
    "ف": "ٯ", "ق": "ٯ",
    "ة": "ه",
    "أ": "ا", "إ": "ا", "آ": "ا",
})


def to_rasm(token: str) -> str:
    return token.translate(RASM_MAP)


def renyi2_collision(tokens: list[str]) -> Fraction:
    require(len(tokens) > 0, "empty token list")
    counts = Counter(tokens)
    num = sum(c * c for c in counts.values())
    den = len(tokens) * len(tokens)
    return Fraction(num, den)


def verify_clci_benchmark(fixture_path: Path, write_fixture: bool) -> dict:
    items = build_clci_fixture_items()
    jsonl_text = serialize_jsonl(items)
    fixture_sha = hashlib.sha256(jsonl_text.encode("utf-8")).hexdigest()

    if write_fixture:
        fixture_path.write_text(jsonl_text, encoding="utf-8")
    else:
        require(fixture_path.exists(), f"missing committed fixture: {fixture_path.name}")
        on_disk = fixture_path.read_text(encoding="utf-8")
        require(on_disk == jsonl_text, "committed fixture does not match deterministic generator")

    # 1. Three-level split disjointness audit (worlds, families, surfaces, held-out sw)
    splits = sorted({it["split"] for it in items})
    require(splits == ["test_unseen_lang_sw", "test_unseen_worlds_and_families", "train", "val"], f"bad splits {splits}")

    split_worlds: dict[str, set[str]] = {s: set() for s in splits}
    split_fams: dict[str, set[str]] = {s: set() for s in splits}
    split_surfs: dict[str, set[str]] = {s: set() for s in splits}
    split_langs: dict[str, set[str]] = {s: set() for s in splits}

    for it in items:
        s = it["split"]
        split_worlds[s].add(it["world_id"])
        split_fams[s].add(it["family_id"])
        split_surfs[s].add(it["surface"])
        split_langs[s].add(it["language"])

    for i, s1 in enumerate(splits):
        for s2 in splits[i + 1 :]:
            require(not (split_worlds[s1] & split_worlds[s2]), f"world overlap between {s1} and {s2}")
            require(not (split_fams[s1] & split_fams[s2]), f"family overlap between {s1} and {s2}")
            require(not (split_surfs[s1] & split_surfs[s2]), f"surface overlap between {s1} and {s2}")

    # Swahili strict isolation: only in test_unseen_lang_sw, and test_unseen_lang_sw has ONLY sw
    require(split_langs["test_unseen_lang_sw"] == {"sw"}, "test_unseen_lang_sw must contain only sw")
    for s in splits:
        if s != "test_unseen_lang_sw":
            require("sw" not in split_langs[s], f"sw leaked into {s}")

    # Verify contested items are preserved (never flattened into gold)
    contested_count = sum(1 for it in items if it["annotation"]["status"] == "contested")
    require(contested_count == 4, f"expected 4 contested items (qu + yo), got {contested_count}")

    # 2. Exact decoder comparison: strict invariant-only C(w) vs residual-retaining (C(w), R)
    def concept_key(it: dict) -> str:
        return json.dumps(it["concept_hypergraph"], sort_keys=True) + "|" + it["task"]["query"]

    def residual_key(it: dict) -> str:
        return concept_key(it) + "|" + it["controls"]["expression_residual"]

    # Group adversarial pairs by adversarial_pair_id
    pairs: dict[str, list[dict]] = {}
    for it in items:
        pid = it["adversarial_pair_id"]
        if pid is not None:
            pairs.setdefault(pid, []).append(it)

    quot_wp_couples = 0
    quot_wp_inv_merges = 0
    quot_wp_res_merges = 0
    c_dist_couples = 0
    c_dist_inv_merges = 0

    for pid, grp in sorted(pairs.items()):
        # Group by distinct ground-truth answers inside the pair
        by_ans: dict[str, list[dict]] = {}
        for it in grp:
            by_ans.setdefault(it["task"]["answer"], []).append(it)
        answers = sorted(by_ans.keys())
        require(len(answers) == 2, f"adversarial pair {pid} must have 2 distinct answers")
        a_items, b_items = by_ans[answers[0]], by_ans[answers[1]]
        is_qw = any(it["controls"]["is_quotation"] or it["controls"]["is_wordplay"] for it in grp)
        for x in a_items:
            for y in b_items:
                inv_merge = concept_key(x) == concept_key(y)
                res_merge = residual_key(x) == residual_key(y)
                if is_qw:
                    quot_wp_couples += 1
                    if inv_merge:
                        quot_wp_inv_merges += 1
                    if res_merge:
                        quot_wp_res_merges += 1
                else:
                    c_dist_couples += 1
                    if inv_merge:
                        c_dist_inv_merges += 1

    require(quot_wp_couples == 4, f"expected 4 quotation/wordplay couples, got {quot_wp_couples}")
    require(quot_wp_inv_merges == quot_wp_couples, "strict invariant-only must fail 100% on quotation/wordplay")
    require(quot_wp_res_merges == 0, "residual-retaining decoder must have 0% false-merge on quotation/wordplay")
    require(c_dist_couples == 19, f"expected 19 C-distinguished adversarial couples, got {c_dist_couples}")
    require(c_dist_inv_merges == 0, "concept hypergraph must have 0% false-merge on C-distinguished couples")

    # 3. Same-world cross-language & paraphrase survival check on C(w)
    by_world: dict[str, list[dict]] = {}
    for it in items:
        by_world.setdefault(it["world_id"], []).append(it)
    same_world_pairs = 0
    same_world_c_agreements = 0
    for wid, grp in sorted(by_world.items()):
        for i in range(len(grp)):
            for j in range(i + 1, len(grp)):
                same_world_pairs += 1
                if concept_key(grp[i]) == concept_key(grp[j]) and grp[i]["task"]["answer"] == grp[j]["task"]["answer"]:
                    same_world_c_agreements += 1
    require(same_world_pairs > 0 and same_world_c_agreements == same_world_pairs, "same-world C survival < 100%")

    # 4. Exact Renyi-2 dotless Arabic rasm collision inflation check
    # Classical mathematical minimal pairs where rasm merges distinct dotted Arabic words:
    # بين (between) vs تبين (clarified) -> skipped; use exact same-skeleton mathematical terms:
    # جد (find/bound) / حد (term/limit) / خد (cheek) -> all rasm "حد"!
    # نسب (ratios) / سبب (cause) -> distinct; قسم (division) / جسم (solid) -> distinct;
    # بعين / تعين / نعين (all rasm ٮعىٮ); بيت / بنت / ثبت / نبت (all rasm ٮىٮ / ٮٮٮ);
    # جبر (algebra) / خبر (report) / حبر (ink) -> all rasm "حٮر"!
    # عدد (number) / غدد (glands) -> distinct; زاد (increased) / راد (sought) -> all rasm "راد"!
    # شكل (figure) / سكل -> distinct; عشر (ten) / عسر (difficulty) -> all rasm "عسر"!
    # ضعف (double) / صعف -> distinct; فرض (assumption) / قرض (loan) -> all rasm "ٯرص"!
    arabic_math_lexicon = [
        "جد", "حد", "جبر", "خبر", "حبر",
        "زاد", "راد", "عشر", "عسر",
        "فرض", "قرض", "بيت", "بنت", "ثبت",
        "بقي", "نقي", "تقي", "قسم", "جسم", "نسب",
    ]
    c2_raw = renyi2_collision(arabic_math_lexicon)
    c2_rasm = renyi2_collision([to_rasm(w) for w in arabic_math_lexicon])
    ratio_rasm = c2_rasm / c2_raw
    require(c2_rasm > c2_raw, f"rasm did not strictly inflate Renyi-2: {c2_rasm} vs {c2_raw}")

    # 5. Lossy signed-sum vs reversible pair-state collision check (500 couples)
    lossy_merges = 0
    rev_merges = 0
    total_state_couples = 500
    for idx in range(1, total_state_couples + 1):
        a, b, d = idx * 3 - 50, idx * 2 + 7, (idx % 17) + 1
        s1 = (a, b)
        s2 = (a + d, b - d)
        if (s1[0] + s1[1]) == (s2[0] + s2[1]):
            lossy_merges += 1
        if s1 == s2:
            rev_merges += 1
    require(lossy_merges == total_state_couples and rev_merges == 0, "signed-sum vs reversible check failed")

    return {
        "fixture_file": fixture_path.name,
        "fixture_sha256": fixture_sha,
        "total_items": len(items),
        "split_counts": {s: sum(1 for it in items if it["split"] == s) for s in splits},
        "languages": sorted({it["language"] for it in items}),
        "three_level_disjointness": {
            "world_overlap": 0,
            "family_overlap": 0,
            "surface_overlap": 0,
            "sw_isolated_exclusively_to_heldout": True,
        },
        "contested_items_retained": contested_count,
        "same_world_c_survival": f"{same_world_c_agreements}/{same_world_pairs}",
        "quotation_wordplay_invariant_only_false_merge": f"{quot_wp_inv_merges}/{quot_wp_couples}",
        "quotation_wordplay_residual_false_merge": f"{quot_wp_res_merges}/{quot_wp_couples}",
        "c_distinguished_adversarial_false_merge": f"{c_dist_inv_merges}/{c_dist_couples}",
        "renyi2_raw": str(c2_raw),
        "renyi2_rasm": str(c2_rasm),
        "renyi2_rasm_inflation_ratio": str(ratio_rasm),
        "lossy_signed_sum_false_merge": f"{lossy_merges}/{total_state_couples}",
        "reversible_state_false_merge": f"{rev_merges}/{total_state_couples}",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify CLCI-Bench and cross-tradition bare operators.")
    parser.add_argument(
        "--write-fixture",
        action="store_true",
        help="Write deterministic clci_benchmark_items.jsonl alongside this script before verifying.",
    )
    args = parser.parse_args(argv)
    fixture_path = Path(__file__).resolve().parent / "clci_benchmark_items.jsonl"

    report = {
        "status": "PASS",
        "zero_bare_asserts": True,
        "six_tradition_operators": verify_six_tradition_operators(),
        "clci_benchmark": verify_clci_benchmark(fixture_path, write_fixture=args.write_fixture),
    }
    print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
