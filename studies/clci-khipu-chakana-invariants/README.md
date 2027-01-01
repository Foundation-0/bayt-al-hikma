# Conceptual Invariance, Khipu 2D Ledger Codes, and Tupu-Chakana Lattice Invariants

This standalone study uses exact integer arithmetic, rational algebra, and pure `Init` Lean 4.37.1 proofs to certify three results. It separates semantic survival from overlap inflation across twelve languages, proves error-correction bounds for attested Andean khipu cross-sum ledgers, and derives yield-distortion and conformal lattice invariants for stepped-cross grids.

## Contents

- `ClciKhipuChakanaInvariantsCore.lean`: 32 public `import Init` Lean 4.37.1 theorems across three pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` overrides.

- `check_axioms.lean`: `#print axioms` audit over all 32 public theorems (4 zero-axiom, 28 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_clci_khipu_chakana.py`: standalone standard-library Python verifier and benchmark runner using exact integers, `fractions.Fraction`, and quadratic-field arithmetic, with zero floats and zero bare `assert` statements.

- `clci_v2_benchmark_items.jsonl`: deterministic 69-item multilingual fixture across 12 languages and 14 traditions or domains, with strict three-level split isolation (`0` world, `0` family, `0` surface overlap) and isolated held-out Swahili including negation, role-swap, and quotation minimal pairs.

- `SHA256SUMS.txt`: SHA-256 manifest covering all study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `ecabd7c992ec2bce4ab7c324696990415fd12aa31d57426e9cb59cce3f729239`:

```bash
python3 -I -B verify_clci_khipu_chakana.py > out_ib.json
python3 -I -O -B verify_clci_khipu_chakana.py > out_iob.json
python3 -I -B -W error verify_clci_khipu_chakana.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `ClciKhipuChakanaInvariantsCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/ClciKhipuChakanaInvariantsCore.olean" ClciKhipuChakanaInvariantsCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh ClciKhipuChakanaInvariantsCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/ClciKhipuChakanaInvariantsCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Conceptual invariance, coarsening purity reversal, and discrete rate-distortion (10 theorems) | A representation admits zero-loss decoding iff its kernel refines the task kernel, ruling out any single translation-invariant core whenever quotation or wordplay pairs exist, while pairing a minimal conceptual quotient with a fiberwise residual restores zero loss. Merging fibers never lowers Bayes error and obeys the exact integer conservation law `Delta C_2 = Delta W + Delta G`, so collision purity `W / (W + G)` drops iff `G_1 * Delta W < W_1 * Delta G`. Merging `[3, 0]` and `[1, 3]` raises both `C_2` (`25 -> 49`) and `W` (`19 -> 25`) while dropping purity (`19/25 -> 25/49`) and tripling Bayes error (`1 -> 3`). On the 69-item fixture at equal state count `K = 31`, morphological coarsening has higher raw overlap (`209` vs `189`) yet `6.25x` more Bayes errors (`25` vs `4`) than typed concepts, whereas selective residual access hits `0/69` errors at `K = 35` (`8/69` fetch rate). Every `K`-state bottleneck on decreasing class counts obeys the tight discrete rate-distortion lower bound `D*(K) = sum_{j >= K} c_j`. |
| Andean khipu Locke bijection and 2D band-by-color ledger code (11 theorems) | The attested Locke (1923) mixed-knot decimal codec (`E = 1`, `L = 2..9`, `S = 1..9`, empty interior zero, knotless zero cord) is a full bijection on all natural numbers; six illegal knot patterns are rejected, omitting any interior empty place strictly lowers the number, and knotless delimiter cords leave sums unchanged. Any 1D laminar sum tree detects single-leaf errors yet stays stuck at `d_min = 2` under arbitrary duplicate top cords and double-sums. Combining attested band sums and color-class sums on any `R x C` grid (`R, C >= 2`) satisfies one global double-entry syzygy (`sum B_r = sum K_c`), yields exact rank `R + C - 1` over both `Z` and `F_2` (while double-sums vanish mod 2), gives universal data-kernel distance `d_ker = 4`, systematic distance `d_sys = 3` without a grand cord, and full SEC-DED distance `d_sys = 4` with unique single-cord localization across all `RC + R + C + 1` cords when the grand-sum cord is present. Erasing cord color on a 12-cord alternating specimen collapses localization from `12/12` to `0/12` and leaves `98` colliding 6-subsets (`126` all-size subsets) summing to `44`. |
| Andean tupu distortion, stepped-cross `B_1(k)` wall, and `Z[sqrt(2)]` lattice (11 theorems) | For every positive ecological yield profile `[rho_1, ..., rho_m]`, cleared integer AM-HM equality holds with a nonnegative sum-of-squares distortion excess that vanishes iff yields are uniform (certified on a three-floor profile `(10, 4, 1)` with exact equal-yield rational quantile cuts `[0, 1/6, 1/3, 1]` and excess `45/4`). Every stepped-cross `l_1`-ball `B_1(k)` has odd vertex count `2k^2 + 2k + 1` (ruling out domino tilings for every `k` and separating it from Aztec diamonds `2n(n + 1)`), edge count `4k^2`, perimeter `4(2k + 1)`, and zero degree-3 vertices, which forces negative Ising `Pal_1` log-concavity gaps `-4` (`k = 1`) and `-4(k - 1)(2k^2 - 2k + 1)` (`k >= 2`). The 45-degree doubling map `(x, y) -> (x - y, x + y)` doubles squared norm, lands on the index-2 even sublattice, squares to `(-2y, 2x)`, and preserves discrete harmonicity via the rotated Laplacian. Cayley-Hamilton proves no matrix in `SL_2(Z)` has order 8 (`M^4 = -I_2`), whereas `SO_2(Z[1/sqrt(2)])` realizes exact 8-fold rotation, and the unit ladder `(1 + sqrt(2))^n` unifies Theon's recurrence, Baudhayana's `577/408`, square doubling, and the silver half-mass inverse `sqrt(2) - 1`. |

## Scope and Limits

The Lean proofs and Python checks certify the algebraic, coding-theoretic, lattice, and finite benchmark identities listed above. Coding distances reflect algebraic consequences of attested sum rules rather than claiming intentional Hamming-code design or khipu phonetic decipherment.

Geometric checks keep square dihedral order `8` distinct from Weyl `D_4` order `192`. No universal language-independent representation or neural compute speedup is claimed without matched downstream experiments.
