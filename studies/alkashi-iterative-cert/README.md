<!-- SPDX-License-Identifier: Apache-2.0 -->
# al-Kāshī Cubic Contraction, Sexagesimal Conjugacy, and Telescopic Error Absorption (Pure-`Init` Lean `4.36.0`)

Jamshīd al-Kāshī's fixed-point computation of $\sin(1^\circ)$ in *Risālat al-Watar wa-l-Jayb* (1427 CE) is not merely a lucky numerical recipe; the cubic operator $T_{c,D}(x) = (x^3 + c)/D$ is an exact rational contraction on $[0, B]$ with Lipschitz constant $\rho = 3 B^2 / D$, so its historical sexagesimal table, its literal $D = 45$ form, and its unit-circle form all share the same convergence mechanism once scaling conjugacy is tracked properly. `AlKashiIterativeCert.lean` certifies `295/295` public theorems in standalone Pure-`Init` Lean `4.36.0` (`packages = []`, zero Mathlib, zero `sorry`, literal `[]` empty axiom footprint in `VerifyAxioms.lean` and `leanchecker --fresh`), paired with an exact-$\mathbb{Q}$ Python verifier (`verify_alkashi_cert.py` and `test_alkashi_cert.py`, zero floats, zero bare `assert`s).

## Mathematical Scope

1. **Zero-Axiom Rational Algebra & General Contraction:**
   - Constructs `QFrac` with positive denominators (`den_pos : 0 < den`), a zero-axiom multivariate polynomial normalizer (`qexpr_eq_of_norms`), cubic difference factorisation (`qcube_sub_factor`), and the general Lipschitz bound `cubicOp_contraction` ($\rho = 3 B^2 / D$ on $[0, B]$), together with self-map invariance, fixed-point error contraction (`fixed_point_error_iter`), and the geometric Cauchy range bound (`cauchy_range_bound`).
2. **Three Specialisations & the Factor-of-60 Conjugacy Catch:**
   - **Literal $D = 45$:** certifies $\rho = 1/540 < 1/100 < 1/60$ on $[0, 1/6]$ (`rho_D45_B1_6_exact`) and the tighter bound $\rho = 49/37500 < 1/600$ on $[0, 7/50]$ (`rho_D45_B7_50_exact`, `rho_D45_B7_50_lt_inv600`).
   - **Sexagesimal $R = 60$ vs. Unit-Circle $D = 3/4$:** certifies $\rho = 1/625$ both at $D = 2700, B = 6/5$ (`rho_D2700_B6_5_exact`) and at $D = 3/4, B = 1/50$ (`rho_D3_4_B1_50_exact`), and proves explicitly (`counterexample_c900_evaluates_to_s_over_3`, `counterexample_c900_does_not_evaluate_to_20s`, `corrected_c54000_evaluates_to_20s`) that writing $c = 900\sin(3^\circ)$ breaks the $60\times$ conjugacy where $c = 54000\sin(3^\circ)$ preserves it.
3. **Radical Enclosure, Monotone Sandwich & All-$k$ Precision:**
   - Brackets $\sqrt{2}, \sqrt{3}, \sqrt{5}$, the nested radical $\sqrt{10 + 2\sqrt{5}}$ in $\cos(18^\circ)$ (combined with $\sin(18^\circ), \sin(15^\circ), \cos(15^\circ)$ via $\sin(18^\circ - 15^\circ)$), and the resulting $\sin(3^\circ)$ enclosure `[52335956242, 52335956244] / 10^12` purely in exact $\mathbb{Q}$, then traps any fixed point in a four-step monotone trajectory (`fixed_point_sandwich_four`) inside the sexagesimal cell `[814259474, 814259475] / 777600000` (corresponding to `1;02,49,43,11,14` in base 60).
   - Proves all-$k$ base-60 and base-10 precision comparisons (`sexagesimal_precision_all_k`, `decimal_precision_all_k`), covering $(1/625)^k \le 60^{-k}$, $(1/625)^{2k} \le 60^{-3k}$ (at least three sexagesimal digits per two iterations), and $(1/625)^k \le 100^{-k}$.
4. **Stage A/B Depth-$L$ Telescopic Error Absorption:**
   - Proves at arbitrary depth $L$ that per-step rounding/truncation defects $|\delta_j| \le \varepsilon_j$ satisfy the weighted telescopic bound (`telescopic_error_absorption_stageA`) and uniform ceiling (`telescopic_uniform_ceiling_stageB`), instantiated at $\rho = 1/625$ in `alkashi_telescopic_uniform_ceiling_625` (amplification factor at most $625/624$).

## Scope Boundaries

- Lean verifies the exact rational algebraic expressions, contractions, radical-square brackets, and telescopic bounds (`295/295` theorems with `[]` axioms); identifying the radical expression with the algebraic number $\sin(3^\circ)$ (degree $16$ over $\mathbb{Q}$, constructible via $18^\circ - 15^\circ$) and the fixed point of $T_{\sin(3^\circ)/4,\, 3/4}$ with the algebraic number $\sin(1^\circ)$ (degree $48$ over $\mathbb{Q}$, not constructible by straightedge and compass) relies on standard trigonometric identities outside the Lean kernel.
- `QDivPos` divides by `d.num.natAbs` and therefore requires callers to supply positive divisors (`0 < d.num`), which holds at every call site in the module.
- `verify_alkashi_cert.py` independently checks the rational witnesses, the conjugacy residual, the sexagesimal long-division prefix `[1, 2, 49, 43, 11, 14]`, the Stage A/B defect cascade, and `9/9` fail-closed planted fault controls.

## Layout

| Path | Role |
|---|---|
| `AlKashiIterativeCert.lean` | Self-contained Pure-`Init` Lean `4.36.0` formalisation (`295` public theorems, `0` imports) |
| `VerifyAxioms.lean` | Exhaustive `#print axioms` audit over all `295/295` public theorems |
| `axioms.log` | Expected `VerifyAxioms.lean` output (`295/295` reporting `does not depend on any axioms`) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Standalone Lean `4.36.0` package configuration (`packages = []`) |
| `verify_alkashi_cert.py` | Exact-$\mathbb{Q}$ Python verifier (`--check`, zero floats, `9/9` planted fault controls) |
| `test_alkashi_cert.py` | Unit, conjugacy, prefix, cascade, and CLI canonical-JSON test suite (`-I` safe) |

## Reproduction (CPU-Only)

```bash
cd studies/alkashi-iterative-cert

# 1. Lean 4.36.0 clean build, axiom check, and independent kernel replay (in an isolated copy):
lake build
lake env lean VerifyAxioms.lean | diff -u axioms.log -
lake env leanchecker --fresh AlKashiIterativeCert
lake env leanchecker --fresh VerifyAxioms

# 2. Exact-Q Python verification and tests across all 3 isolated modes:
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags verify_alkashi_cert.py --check | sha256sum
  PYTHONDONTWRITEBYTECODE=1 python3 $flags test_alkashi_cert.py
  PYTHONDONTWRITEBYTECODE=1 python3 $flags -m unittest discover -s . -p test_alkashi_cert.py
done
```
