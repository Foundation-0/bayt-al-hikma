# Akan Oware, Yoruba Ayo, and Tchoukaillon sowing dynamics in Lean 4

This study formalizes the finite sowing, capture, and solitaire rules of Akan *Oware*, Yoruba *Ayo*, and *Tchoukaillon* in Lean 4.37.1 using only core `Init`. It proves complete 12-pit retrograde endgame databases for 1, 2, and 3 seeds, compares skip-origin ring arithmetic against complete-bipartite binary bicycle spaces and cycle sandpiles, and includes an exact integer Python verifier.

The Lean definitions model the codified tournament rules of Akan *Oware* (also called *Awari*) alongside standard solitaire *Tchoukaillon*. Regional West African mancala traditions include many rule variants, and this package makes no claim to reduce that wider cultural practice to a single rule set.

### Sources, attribution, and scope

- Tournament Akan *Oware* on a 12-pit (`2 x 6`) board sows counterclockwise while skipping the starting pit on 12 or more seeds, captures opponent pits of 2 or 3 backward, requires feeding an empty opponent when possible, and forfeits *Kroo* Grand Slam captures that would clear all opponent seeds.

- John W. Romein and Henri E. Bal, [*Solving the Game of Awari using Parallel Retrograde Analysis*](https://doi.org/10.1109/MC.2002.1039515), *Computer* 35(10), 2002, introduced parallel retrograde databases indexed by stars-and-bars multinomial ranks across 12 pits.

- David M. Broline and Daniel E. Loeb, [*The Combinatorics of Mancala-Type Games: Ayo, Tchoukaillon, and 1/pi*](https://arxiv.org/abs/math/9502225), *The UMAP Journal* 16(1), 1995, analyzed solitaire *Tchoukaillon* (Veronique Gautheron, 1977) and proved its pit-reach ceiling sieve grows as `m^2 / pi`.

- Pierre Rosenstiehl and Ronald C. Read, [*On the Principal Edge Tripartition of a Graph*](https://doi.org/10.1016/S0167-5060(08)70508-9), *Annals of Discrete Mathematics* 3, 1978, defined the binary bicycle space (cycles that are also cuts). Cycle spanning-tree determinants follow Kirchhoff's matrix-tree law.

The contribution here is a zero-dependency Lean 4.37.1 proof package and exact integer Python verifier uniting these game automata, solitaire sieves, and bipartite or cyclic linear-algebra contrasts. No priority claim is made for the classical game rules, the Broline-Loeb sieve, Romein-Bal indexing, or binary bicycle theory.

## What this study proves

`OwareAyoTchoukaillonGu5Core.lean` proves 90 public theorems in Lean 4.37.1 (`Init` only, zero `sorry`, zero `native_decide`, zero `ofReduceBool`), replayed from scratch with `leanchecker --fresh` and checked by `check_axioms.lean`.

### 1. Akan Oware sowing, Kroo thresholds, and 1-to-3-seed retrograde endgames

In a sowing move, a player empties one pit and drops one seed counterclockwise into successive pits, skipping the origin pit whenever twelve or more seeds wrap around the board.

- **Non-abelian sowing and conservation (`sowRing6_preserves_sum`, `sowRing6_non_abelian_commutator`, `owareSowP0_conservation`):** Consecutive sowing moves do not commute. On `(1, 1, 0, 0, 0, 0)`, sowing pit 0 then pit 1 gives `(0, 0, 1, 1, 0, 0)` while pit 1 then pit 0 gives `(0, 1, 1, 0, 0, 0)`, with board seeds plus captures conserved.

- **Kroo threshold and Grand Slam survival (`owareSowP0_grand_slam_opponent_survives`, `oware_kroo_min_seeds_22_sub_pit`, `oware_kroo_near_slam_legal_ten_capture`):** Against `(0^5, 1)` at pit 11, at least `22 - p` (`22..17`) seeds at pit `p` are needed to sweep all six opponent pits into `{2, 3}`. Grand Slam rules forfeit that wipeout, while `21 - p` seeds against `(0^5, 3)` capture 10.

- **Zermelo-Bellman uniqueness (`retrograde_cert_unique`, `retrograde_draw_infinite_orbit`):** Retrograde analysis works backward from terminal positions to classify every state. Symbolic induction on rank proves any two valid retrograde certificates assign identical win, loss, and draw labels to all states, and draw states admit endless draw play.

- **`S = 1` endgame (`oware_endgame_S1_certified_partition`, `oware_S1_pit5_mandatory_feed_inversion`):** Across all `12` one-seed states, `5` win for the mover, `7` lose, and `0` draw. Pits `0..4` win immediately because no move reaches the empty opponent, whereas pit `5` must feed pit `6` and loses.

- **`S = 2` endgame (`oware_endgame_S2_certified_partition`, `oware_S2_unique_12cycle_and_transient`):** Across `78` two-seed states, `24` win, `41` lose, and `13` draw. Those `13` draws split into `11` one-versus-one chase states and `2` mandatory-feed bridges `(0, 5)` and `(1, 5)`, forming one `12`-cycle attractor plus transient `(1, 5) -> (0, 7)`.

- **`S = 3` endgame (`oware_endgame_S3_certified_partition`, `oware_S3_draws_closed_64`):** Across all `364` three-seed states, kernel-verified retrograde certificates indexed by Romein-Bal stars-and-bars ranks establish `121` mover wins, `179` losses, and `64` closed infinite-loop draws.

### 2. Bipartite bicycle degeneracy, skip-origin prime 11, and the C12 sandpile

A `2 x K` pit board can be viewed either as a complete bipartite graph `K_{2,K}` connecting two player rows to `K` pit columns or as a directed `2K`-cycle `C_{2K}`.

- **Complete-bipartite bicycle law (`k2k_every_cycle_is_cut`, `k2k_cycle_gram_zero`, `k2kBicycleSpace_card`, `k2k_lcd_iff_k_eq_one`):** Over `F2`, every binary cycle of `K_{2,K}` is also a cut and pairs to zero with every cycle (`C C^T = 0`). The bicycle space has size `2^(K - 1)` (dimension `5` at `K = 6`) and is trivial only at `K = 1`.

- **Skip-origin prime puncture (`full_ring_stride_two_never_visits_one`, `oware_k6_puncture_prime_11_all_hamiltonian`, `ayo_k6_mod12_and_k5_mod9_orbit_fracture`):** Stride 2 never visits pit 1 on any `2K` ring, and only `4 / 11` strides span `12` pits. Skipping the origin at `K = 6` punctures `12` to prime `11`, giving `10 / 10` full-cycle strides (versus `6 / 8` mod `9` at `K = 5`).

- **Cycle sandpile Smith Normal Form (`tridiagLaplacianDet_eq_succ`, `c12_sandpile_unimodular_P`, `c12_sandpile_unimodular_Q`, `c12_sandpile_smith_normal_form_12`):** Induction proves `det L'(C_{m+1}) = m + 1` for all `m`. Explicit `11 x 11` integer unimodular matrices `P` and `Q` satisfy `P * L'(C_12) * Q = diag(1, ..., 1, 12)`, giving cyclic sandpile order `12`.

### 3. Tchoukaillon solitaire, Broline-Loeb sieve, and Romein-Bal bijections

In *Tchoukaillon*, a single player repeatedly harvests a pit at distance `k` holding `k` seeds, dropping one seed into each closer pit and the last seed into a store at `0`.

- **Inverse sowing and solvability (`tchoukaillonBoard_seed_sum`, `tchoukaillonHarvest_step_inverse`, `tchoukaillonBoard_solvable_in_n_moves`):** Inverse sowing fills the nearest empty pit `k` with `k` seeds while subtracting `1` from pits `1..k-1`. For all `n`, `W(n)` holds `n` seeds, forward harvesting inverts inverse sowing, and `W(n)` clears in `n` moves.

- **Broline-Loeb sieve and pi bracket (`brolineLoebSieve_even_of_ge_two`, `tchoukaillon_simulation_matches_broline_loeb_m1_to_27`, `brolineLoeb_m200_pi_rational_bracket`):** Simulated pit-reach counts match `b(m)` across `m = 1..27` (`b(27) = 240`). Every `b(m)` for `m >= 2` is even, and `b(200) = 12732` gives `200^2 / b(200) = 10000 / 3183` inside `(3141 / 1000, 3142 / 1000)`.

- **Romein-Bal bijections (`romeinBal_counts_S1_to_S4`, `romeinBal_unrank_left_right_inverse_S1_to_S4`, `romeinBal_awari_S48_slice_and_cumulative`):** Certifies two-sided `rank` and `unrank` inverses across all `1,819` twelve-pit boards for `S = 1..4` (`12, 78, 364, 1365`) and evaluates `C(59, 11) = 279,871,768,995` and `C(60, 12) = 1,399,358,844,975`.

## Files

| File | Role |
| --- | --- |
| `OwareAyoTchoukaillonGu5Core.lean` | Standalone Lean 4.37.1 proofs (`Init` only, 90 public theorems) |
| `check_axioms.lean` | Prints axioms for all 90 public theorems |
| `verify_oware_ayo_tchoukaillon_gu5.py` | Independent exact integer and rational Python verifier (`22,064` checks) |
| `SHA256SUMS.txt` | SHA-256 digests for the four study files |

## How to verify locally

Requires Lean 4.37.1 (`lean`, `leanchecker`) and Python 3.11+ (standard library only).

```bash
cd studies/oware-ayo-tchoukaillon-gu5

# 1. Compile with warnings as errors, replay in leanchecker, and inspect axioms
lean -DwarningAsError=true -M 2048 -j 1 -o OwareAyoTchoukaillonGu5Core.olean OwareAyoTchoukaillonGu5Core.lean
LEAN_PATH=. leanchecker --fresh OwareAyoTchoukaillonGu5Core
LEAN_PATH=. lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -f OwareAyoTchoukaillonGu5Core.olean

# 2. Run the integer Python verifier in three isolated modes and check byte-identical output
python3 -I -B verify_oware_ayo_tchoukaillon_gu5.py > /tmp/oware_m1.json
python3 -I -O -B verify_oware_ayo_tchoukaillon_gu5.py > /tmp/oware_m2.json
python3 -I -B -W error verify_oware_ayo_tchoukaillon_gu5.py > /tmp/oware_m3.json
cmp -s /tmp/oware_m1.json /tmp/oware_m2.json && cmp -s /tmp/oware_m1.json /tmp/oware_m3.json && echo "3-mode parity OK"
rm -f /tmp/oware_m1.json /tmp/oware_m2.json /tmp/oware_m3.json

# 3. Check file digests
sha256sum -c SHA256SUMS.txt
```
