# Chokwe Sona F2-symplectic bicycle rank and Andean Yupana radix dichotomy in Lean 4

This study formalizes classical binary linear algebra and grid loop-count identities, together with a modern unsigned positional addition model inspired by the Chokwe sand-drawing tradition (*Sona*) and Andean counting-board artefacts (*Yupana*). It uses Lean 4.37.1 core Init and finite exact Python checks.

The modern models are not asserted to be structural equivalents of historical practice. In particular, the quotient/remainder rule and digit ceiling used below are definitions in this study, not a reconstruction of the Inka algorithm. The historical use of the yupana remains debated.

### Sources, attribution, and novelty

- Paulus Gerdes, [*m-Canonic mirror curves*](https://www.mi.sanu.ac.rs/vismath/gerd1/), *Visual Mathematics* 4(1), 2002, describes the mirror-curve construction and its application to Tchokwe drawings. Mark D. Schlatter, [*Sona Sand Drawings and Permutation Groups*](https://archive.bridgesmathart.org/2001/bridges2001-334.html), Bridges 2001, discusses plaited-mat designs and curve-counting via permutations. The bare-grid gcd count is established mirror-curve mathematics, not a new discovery here.
- Pierre Rosenstiehl and Ronald C. Read, [*On the Principal Edge Tripartition of a Graph*](https://doi.org/10.1016/S0167-5060(08)70508-9), 1978; see also Chris Godsil and Gordon Royle, [*Algebraic Graph Theory*](https://doi.org/10.1007/978-1-4613-0163-9), Springer, 2001, chapter 17 (especially the link-component/bicycle-space result). The connected medial-link formula (components = bicycle dimension + 1) is classical; the displayed grid-subgraph identity is its componentwise instance. Rank-nullity, Gram-matrix nullity and even rank of alternating matrices are standard linear algebra.
- Felipe Guaman Poma de Ayala, *El primer nueva corónica y buen gobierno*, c. 1615, Royal Danish Library, manuscript GKS 2232 4º, [digital page 362 (manuscript p. 360)](https://permalink.kb.dk/permalink/2006/manus/253/eng/362/), depicts the chief accountant with a khipu and a board of circles. The column counts 5,3,2,1 motivate the toy weights; their sum alone does not establish a digit ceiling or historical algorithm.
- Cinzia Florio, [*The Mathematical Enigma of Guamán Poma’s Yupana: A Hundred Years' Riddle*](https://doi.org/10.1007/978-3-031-92662-4), Springer, 2025, proposes an additive interpretation; Florio and Overmann, [*The Inka Khipu and Yupana: A Reply to Zen Vasconcellos and Rojas Gamarra (2026)*](https://doi.org/10.1002/asna.70146), discuss incompatible additive and positional reconstructions. We do not adjudicate these interpretations.

The contribution is a standalone formalization and finite replay package, and the analysis of the explicitly defined modern radix rule. No mathematical priority claim is made for the classical identities, grid counts, elementary subset sums, or carry-save arithmetic; novelty of the radix closure classification is not established.

## What this study proves

`SonaYupanaSymplecticCore.lean` contains 159 public theorems verified with Lean 4.37.1, replayed by `leanchecker --fresh` and audited by the shipped `check_axioms.lean`. An additional uncached transitive audit was author-reported; its tool is not shipped and it was not independently replayed.

### 1. Chokwe Sona binary symplectic rank and plait loop law

In the rectangular mirror-curve model motivated by *Sona*, a closed curve weaves at 45 degrees around a rectangular grid of dots, reflecting off or crossing between adjacent dots. Modeling the crossing edges as a subgraph `T` of the `m x n` grid graph turns the loop count `c_P(T)` into a binary linear algebra problem over the two-element field `F2`.

- **Alternating rank parity (`alternating_darboux_symplectic_decomposition`, `alternating_rank_even`, `alternating_bordering_rank_step`):** A binary matrix is alternating when it is symmetric with zeros on the diagonal. Constructive Darboux pairing proves every alternating `F2` matrix has even rank, every invertible one has even dimension, and bordering raises rank by 0 or 2.

- **Bipartite cycle-Gram bicycle law (`bicycle_dim_eq_nullity_sub_gram_rank`, `bipartite_cycleGram_alternating`, `bipartite_bicycle_parity_wall`):** The bicycle space is the intersection of the binary cycle space `C` and cut space `C*`. Its dimension equals `nu - rank_F2(C C^T)`, where `nu` is the cycle-space dimension. On bipartite graphs, `C C^T` is alternating, so `dim(C cap C*)` shares the parity of `nu`.

- **Universal plait short exact sequence (`sona_plait_short_exact_and_loop_law`, `sona_plait_bicycle_rank_theorem`, `sona_monolinear_edge_count_constraint`):** For all `m, n >= 1` and mirror subsets `T`, corner integration proves `c_P(T) = k(T) + dim(C(T) cap C*(T)) = k(T) + nu(T) - rank_F2(C_T C_T^T)`. A single loop (`c_P = 1`) forces `k = 1`, even `nu`, and invertible `C_T C_T^T`.

- **Universal bare-grid unfolding (`bare_grid_plait_eq_gcd`, `bare_grid_bicycle_dim_eq_gcd_sub_one`, `bare_grid_monolinear_iff_coprime`):** Unfolding any bare `m x n` grid onto a modular torus proves `c_P = gcd(m, n)` and `dim(C cap C*) = gcd(m, n) - 1` for all `m, n >= 1`.

- **Full `3 x 4` witness and exhaustive censuses (`grid_3x4_full_nu6_rank6_witness`, `sona_census_2x2_exact` through `sona_census_3x3_exact`):** Verifies full `3 x 4` (`nu = 6`, rank 6, explicit inverse `G34Inv`) and proves exhaustive single-loop counts across all 5,264 grids of `2 x 2` (`4 + 0 = 4`), `2 x 3` (`15 + 1 = 16`), `2 x 4` (`56 + 8 = 64`), and `3 x 3` (`192 + 48 = 240`).

### 2. Yupana-inspired modern radix-b local closure model

On an unsigned positional counting board with base `b >= 2` and digit ceiling `D >= 1`, local two-step addition splits each column sum `s = x + y` into quotient `q = s / b` and remainder `r = s mod b`, then adds the incoming carry `q'` from the lower column to get `z = r + q'`. The board is carry-free closed when `z <= D` for all inputs in `{0, ..., D}`.

- **Master closure biconditional (`yupana_universal_closure_dichotomy`, `yupana_closed_of_ge_three_and_ge_succ`, `yupana_tight_at_succ`):** For every base `b >= 2` and digit ceiling `D >= 1`, local two-step addition stays in `{0, ..., D}` if and only if `b >= 3` and `D >= b + 1`. The threshold `D = b + 1` is tight for every `b >= 3`.

- **Boundary failure count (`yupana_exact_fail_count_at_eq_radix`, `yupana_decimal_ten_fails_twelve`, `yupana_fails_of_le_radix`):** For every `b >= 3` at `D = b`, local addition overflows on `(b - 1, 0, b, b) -> b + 1` and fails on `b + 2` quadruples. In base 10, 12 quadruples overflow at `D = 10`, while `D = 11` closes in this model. The sum 1+2+3+5=11 of the displayed column circle counts is a numerical observation, not evidence that the historical board used the rule or that ceiling.

- **Binary impossibility (`yupana_binary_impossibility`, `yupana_binary_witness`, `yupana_binary_max_output`):** In base 2 (`b = 2`), no finite digit ceiling `D >= 1` achieves unsigned two-step closure because `(1, 0, D, D)` always outputs `D + 1`.

- **Word addition, illustrative weights, and CSA escape (`yupana_word_add_exact`, `yupana_word_add_radius_one`, `guaman_poma_1235_completeness`, `binary_csa_3to2_exact`):** For `b >= 3` and `D >= b + 1`, multi-digit word addition preserves exact values with carry radius at most 1. Subsets of `{1, 2, 3, 5}` represent every integer from `0` to `11`, and a binary 3:2 carry-save adder escapes the base-2 wall.

## Files

| File | Role |
| --- | --- |
| `SonaYupanaSymplecticCore.lean` | Standalone Lean 4.37.1 proofs (`Init` only, 159 public theorems) |
| `check_axioms.lean` | Prints axioms for all 159 public theorems |
| `verify_sona_yupana_symplectic.py` | Independent exact integer Python verifier for both pillars |
| `SHA256SUMS.txt` | SHA-256 digests for the four study files |

## How to verify locally

Requires Lean 4.37.1 (`lean`, `leanchecker`) and Python 3.11+ (standard library only).

```bash
cd studies/sona-yupana-symplectic

# 1. Compile with warnings as errors, replay in leanchecker, and inspect axioms
lean -DwarningAsError=true -M 2048 -j 1 -o SonaYupanaSymplecticCore.olean SonaYupanaSymplecticCore.lean
LEAN_PATH=. leanchecker --fresh SonaYupanaSymplecticCore
LEAN_PATH=. lean -M 2048 -j 1 check_axioms.lean
rm -f SonaYupanaSymplecticCore.olean

# 2. Run the integer Python verifier in three isolated modes and check byte-identical output
python3 -I -B verify_sona_yupana_symplectic.py > /tmp/sys_m1.json
python3 -I -O -B verify_sona_yupana_symplectic.py > /tmp/sys_m2.json
python3 -I -B -W error verify_sona_yupana_symplectic.py > /tmp/sys_m3.json
cmp -s /tmp/sys_m1.json /tmp/sys_m2.json && cmp -s /tmp/sys_m1.json /tmp/sys_m3.json && echo "3-mode parity OK"
rm -f /tmp/sys_m1.json /tmp/sys_m2.json /tmp/sys_m3.json

# 3. Check file digests
sha256sum -c SHA256SUMS.txt
```
