# Pure-`Init` `Lean 4.36.0` Exact-Operator Unification & Zero-Axiom `C1+C2` Suite (`studies/c1_c2_hurwitz_tusi/`)

Self-contained CPU-only / Pure-`Init` `Lean 4.36.0` (`packages = []`, zero `leanOptions`) and pure-$\mathbb{Z}/\mathbb{Q}$ Python 3 stdlib verification package (`Law 4` novelty tier: **`N1`** — rigorous typed formalization, sharp algebraic obstructions, and kernel axiom-tier elevation; zero external dependencies, zero floats on trust paths, zero bare `assert`s).

## Contents

1. **Hurwitz / `SU(2)` Spinor / `SO(3)` / Krein / Holonomy Bridge (`lean/F0BaytC1Unify/C1Bridge.lean`, `26` literal-`[]` theorems):**
   - Typed isomorphism $\Phi : \mathrm{Quat4Z} \leftrightarrow \mathrm{QuatZ}$ preserving quaternion multiplication, conjugation, squared norm, and 3D imaginary cross-product squared norm (`c1_phi_*`).
   - Universal exact commutator-defect identity `c1_comm_w_universal`:
     $$\mathrm{comm}_w(A, B) = \|A\|^2 \|B\|^2 - 2\,\|\mathrm{Im}(A) \times \mathrm{Im}(B)\|^2$$
     bridging Hurwitz 4-square norm composition (`c1_hurwitz_norm_composition`), Fricke-Cayley discriminant Lagrange identity (`c1_fricke_disc_lagrange_comm`), unit-norm `SU(2)` specialization (`c1_unit_su2_reduction`), 4-term associative holonomy scan (`c1_quat_scan_assoc_4`), `SO(3)` trace & Frobenius bridges (`c1_so3_trace_bridge`, `c1_so3_frob_from_comm_w`), 2×2 Gaussian-integer Krein inner-product conservation / eigen-pairing / broken-PT null-norm (`c1_krein_*`), 3×3 non-scalar `G_3 = diag(3, 1, 1)` vs. `I_3` `UL`/`LU` diagonal sign split (`c1_nonscalar_krein_ul_lu_split`), and universal 64/64 tetrahedral $\mathbb{Z}_2$ Bianchi identity (`c1_tetrahedral_z2_bianchi`).
   - Sharp algebraic obstructions: non-unit scale factor (`c1_nonunit_scale_obstruction`), split-quaternion `GL(2, Z)` non-positivity (`c1_split_gl2_nonpos_obstruction`) with minimal strict-negative witness `-1156 < 0` (`c1_split_cf53_strict_neg_witness`), obtuse Cayley sign flip (`c1_obtuse_cayley_sign_flip`), and abelian vanishing (`c1_abelian_commutator_vanishes`).
2. **Shift Adjoint / al-Ṭūsī Rotation / DFT4 / Walsh-Hadamard / 6×6 Flux-Helicity Bridge (`lean/F0BaytC1Unify/C2Bridge.lean`, `24` literal-`[]` theorems):**
   - Arbitrary-length `List Int` unilateral shift adjointness (`c2_shift_adjoint`), right-shift isometry (`c2_rshift_isometry`), left-shift contraction (`c2_lshift_contraction`), left-inverse identity (`c2_lshift_rshift_id`), and sharp non-unitarity obstruction (`c2_rshift_lshift_non_id_obstruction`).
   - al-Ṭūsī spherical rotation norm invariance & adjointness (`c2_tusi_rotation_norm_preserved`, `c2_tusi_rotation_adjoint`) plus sharp spherical hippopede curvature defect obstruction (`c2_tusi_hippopede_obstruction`).
   - Exact 4-point real DFT Parseval (`c2_fourier4_parseval_int`) and 4D / 16D Walsh-Hadamard self-adjointness, involution, and Parseval (`c2_walsh4_*`, `c2_walsh16_*`).
   - Universal 6×6 Flux-Helicity orthogonal projector algebra (`c2_fh_resolution_of_identity`, `c2_fh_self_adjoint`, `c2_fh_p0_idempotent`, pairwise orthogonality `c2_fh_p0_ppos_orthogonal`, `c2_fh_p0_pneg_orthogonal`, `c2_fh_ppos_pneg_orthogonal`, and weighted Parseval `c2_fh_weighted_parseval`) proved universally over all Pythagorean quadruples $k_x^2 + k_y^2 + k_z^2 = D^2$ via exact BAC-CAB algebra (`oracle.py` additionally verifies $P_\pm^2 = P_\pm$ across all `8` tested Pythagorean wavevectors).
   - Sharp obstructions: non-symmetric orthogonal skew-Hadamard matrix $U^\top U = 4I,\, U \neq U^\top,\, U^2 \neq 4I$ (`c2_nonsymm_orthog_obstruction`) and non-Pythagorean $(1,1,1)$ failure at $D = 2$ (`c2_nonpythagorean_fh_obstruction`).
3. **Zero-Axiom `Int` Ring Core & `bayt-al-hikma` Axiom-Tier Elevations (`lean/F0BaytC1Unify/IntRingNorm.lean` [`45`] + `BaytResonance.lean` [`12`], literal `[]`):**
   - Clean-room Grothendieck `subPair` integer commutative ring, order axioms, and sparse multivariate polynomial normalizer (`zEvalPoly_zNorm`, `zpoly_eq_of_znorm_eq`), achieving literal `[]` (`0` kernel axioms: `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`) across all **`107/107`** public theorems (`VerifyAxioms.lean`, `leanchecker --fresh RC=0`).
   - Formalized axiom-tier lattice (`s3_tau_cliff_gap`, `s3_tau_score_antitone`, `s3_statement_invariance_soundness`, `s3_zero_elevation_gain`), zero-axiom elevations of `7` flagship `bayt-al-hikma` theorems (including `bayt_totalVariation_nonneg_zero`, corresponding to the Choice-elimination fix in `socratic-operator-seminar/lean_pilot1_theorems/S150Pilot1Theorems/Topic2ValveKhipu.lean`), and the baseline `4`-package corpus tomography accounting identity (`bayt_corpus_tomography_accounting`).

## Layout

| Path | Role |
|---|---|
| `lean/F0BaytC1Unify/IntRingNorm.lean` | Strictly `0`-axiom (`[]`) constructive `Int` ring, order, and multivariate polynomial normalizer (`45` public theorems) |
| `lean/F0BaytC1Unify/C1Bridge.lean` | Hurwitz / `SU(2)` / `SO(3)` / Krein / Holonomy exact bridge & obstructions (`26` public theorems, `0` axioms) |
| `lean/F0BaytC1Unify/C2Bridge.lean` | Shift / al-Ṭūsī / DFT4 / Walsh / Flux-Helicity exact bridge & obstructions (`24` public theorems, `0` axioms) |
| `lean/F0BaytC1Unify/BaytResonance.lean` | Axiom-tier lattice, `7` zero-axiom `bayt-al-hikma` elevations, and baseline tomography accounting (`12` public theorems, `0` axioms) |
| `lean/VerifyAxioms.lean` | Exhaustive `#print axioms` verification over all `107/107` public theorems (`[]` = zero kernel axioms) |
| `oracle.py` | Zero-shared-code exact-$\mathbb{Q}$ Python oracle (`int`, `Fraction`, `math.isqrt`, `0` floats, `0` bare `assert`s; `390,625`-pair C1 grid + C2 + tomography + live Lean verifier) |
| `test_oracle.py` | Unit, boundary, Lean tamper, and `12/12` negative falsification test suite |
| `STAGE1_VERDICT.json` | Canonical JSON verdict pinned against `--live-lean --check` |
| `REPORT.md` | Detailed mathematical and verification report |
| `SHA256SUMS` | SHA-256 manifest of study artifacts |

## Reproduction (CPU-Only)

```bash
cd studies/c1_c2_hurwitz_tusi

# 1. Unit tests + 12/12 negative controls + static oracle across 3 isolated Python modes:
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" python3 $flags test_oracle.py
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py --test | sha256sum
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py | sha256sum
done

# 2. Full isolated live-Lean 4.36.0 + 390,625-pair C1 + C2 parity check against STAGE1_VERDICT.json:
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --live-lean --check | sha256sum

# 3. Direct Lean 4.36.0 kernel verification (packages = [], 107/107 literal 0 axioms):
(cd lean && lake build && lake env lean -DwarningAsError=true VerifyAxioms.lean \
  && lake env leanchecker --fresh F0BaytC1Unify \
  && lake env leanchecker --fresh VerifyAxioms)

# 4. Artifact integrity check:
sha256sum -c SHA256SUMS
```
