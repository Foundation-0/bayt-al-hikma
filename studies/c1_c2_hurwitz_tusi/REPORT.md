# Scientific & Verification Report — Pure-`Init` Exact-Operator Unification (`C1+C2`)

- **Package Path:** `studies/c1_c2_hurwitz_tusi/`
- **Law-4 Novelty Tier:** **`N1`** (rigorous typed zero-axiom Lean `4.36.0` formalization, sharp algebraic obstructions, and live kernel axiom-tomography elevation — historical mathematical concepts and existing treatises remain `N0` prior art)
- **Execution Envelope:** Strictly CPU / Pure-`Init` Lean `4.36.0` / Exact-$\mathbb{Z}/\mathbb{Q}$ (`CUDA_VISIBLE_DEVICES=""`, `0` GPU calls, `0` floating-point arithmetic, `0` bare `assert`s)
- **Canonical Verdict:** `STAGE1_VERDICT.json` (`status: "PASS"`, `overall_pass: true`)

---

## 1. Executive Summary

1. **Zero-Axiom (`[]`) Pure-`Init` Lean `4.36.0` Library `F0BaytC1Unify` (`107/107` Public Theorems):**
   - Built with `packages = []` in `lean/lake-manifest.json` and zero `leanOptions`.
   - Every public theorem (**`107/107`** across `IntRingNorm.lean` [`45`], `C1Bridge.lean` [`26`], `C2Bridge.lean` [`24`], and `BaytResonance.lean` [`12`]) prints **`does not depend on any axioms`** (`[]` — `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`/`native_decide`).
   - Verified end-to-end by `lake build`, `lake env lean -DwarningAsError=true VerifyAxioms.lean`, `lake env leanchecker --fresh F0BaytC1Unify`, and `lake env leanchecker --fresh VerifyAxioms` (all exiting `0`).
2. **Quaternion / `SU(2)` / `SO(3)` / Krein / Holonomy Exact Bridge & Obstructions (`C1`):**
   - Typed isomorphism $\Phi : \mathrm{Quat4Z} \leftrightarrow \mathrm{QuatZ}$, universal identity $\mathrm{comm}_w(A, B) = \|A\|^2\|B\|^2 - 2\|\mathrm{Im}(A)\times\mathrm{Im}(B)\|^2$, Fricke-Cayley Lagrange commutator identity, unit `SU(2)` reduction, 4-term associative holonomy scan, `SO(3)` trace/Frobenius bridges, `2×2` Gaussian-integer Krein conservation & broken-PT null-norm, `3×3` non-scalar `G_3 = diag(3,1,1)` vs. `I_3` `UL`/`LU` diagonal sign split, tetrahedral $\mathbb{Z}_2$ Bianchi, and sharp obstructions (non-unit scale factor, split `GL(2, Z)` non-positivity with witness `-1156 < 0`, obtuse Cayley sign flip, abelian vanishing). Cross-checked by `oracle.py` across all **`390,625`** integer quaternion pairs in `[-2, 2]^8` (`0` mismatches).
3. **Shift / al-Ṭūsī / DFT4 / Walsh-Hadamard / 6×6 Flux-Helicity Bridge & Obstructions (`C2`):**
   - Arbitrary-length `List Int` unilateral shift adjointness/isometry/contraction + non-unitarity obstruction, al-Ṭūsī spherical rotation norm invariance & adjointness + hippopede defect obstruction, exact 4-point real DFT Parseval (`200/200` oracle vectors), 4D/16D Walsh-Hadamard self-adjoint involution & Parseval, and universal 6×6 Flux-Helicity orthogonal projector algebra (`2 D^2 (P_0 + P_+ + P_-) = 2 D^2 I_6`, self-adjointness, `P_0` Lean idempotence + oracle `P_0, P_+, P_-` idempotence, pairwise orthogonality, weighted Parseval via BAC-CAB) over all Pythagorean quadruples $k_x^2 + k_y^2 + k_z^2 = D^2$ (`8/8` oracle wavevectors), plus sharp non-symmetric orthogonal skew-Hadamard and non-Pythagorean $(1,1,1)$ obstructions.
4. **Axiom-Tier Tomography & Choice-Zero Remediation (`BaytResonance.lean` + Companion Repo Fixes):**
   - Live full-environment scanning (`Lean.collectAxioms`) of the `4` baseline Lean packages in `bayt-al-hikma` (`94` public theorems, `1,138` total compiled constants) confirmed `0` public `Classical.choice` leaks, while surfacing **`2` private `Classical.choice` leaks** in `socratic-operator-seminar/lean_pilot1_theorems/S150Pilot1Theorems/Topic2ValveKhipu.lean:132` (`totalVariation_nonneg` and its equation-compiler helper `..._f`) plus `3/4` packages lacking a `VerifyAxioms.lean` harness.
   - Structural `induction xs` + `cases rest` replacement eliminates both private Choice leaks (`2 -> 0`, `1,138 -> 1,137` constants in `S150Pilot1Theorems`), `VerifyAxioms.lean` covers all `3` remaining Lean packages, and `BaytResonance.lean` elevates `7` flagship `bayt-al-hikma` theorems (including `bayt_totalVariation_nonneg_zero`) to literal `[]` (`0` axioms).

---

## 2. Bridge 1 — Hurwitz / `SU(2)` Spinor / Krein / Holonomy (`F0BaytC1Unify/C1Bridge.lean`, `26` Zero-Axiom Theorems)

### 2.1 Typed Algebraic Isomorphism & Universal Identities

| Theorem | Exact Mathematical Statement | Related Target |
|---|---|---|
| `c1_phi_left_inv`, `c1_phi_right_inv`, `c1_phi_mul_hom`, `c1_phi_conj_hom`, `c1_phi_normSq_preserved`, `c1_phi_crossSq_preserved` | Explicit typed bijection $\Phi : \mathrm{Quat4Z} \leftrightarrow \mathrm{QuatZ}$ preserving multiplication, conjugation, squared norm, and 3D imaginary cross-product squared norm | `socratic-operator-seminar` (`Topic1FrickeCayley.lean`) |
| `c1_comm_coord_ident` | $\mathrm{comm}_w(A, B) = (A B A^* B^*)_w = a_0^2\|B\|^2 + (a_1^2+a_2^2+a_3^2)b_0^2 + 2\langle\vec{a},\vec{b}\rangle^2 - \|\vec{a}\|^2\|\vec{b}\|^2$ | Coordinate commutator form |
| `c1_comm_w_universal` | $\mathrm{comm}_w(A, B) = \|A\|^2 \|B\|^2 - 2\,\|\vec{a}\times\vec{b}\|^2$ | Core commutator-defect law |
| `c1_comm_dot_identity` | $\mathrm{comm}_w(A, B) = \|A\|^2\|B\|^2 - 2(\|\vec{a}\|^2\|\vec{b}\|^2 - \langle\vec{a},\vec{b}\rangle^2)$ | Lagrange cross-dot bridge |
| `c1_hurwitz_norm_composition` | $\|A B\|^2 = \|A\|^2 \|B\|^2$ | Hurwitz 4-square composition |
| `c1_fricke_disc_lagrange_comm` | $\mathrm{frickeDisc}(\|A\|^2,\|B\|^2, 2a_0, 2b_0, 2(a_0 b_0 - \langle\vec{a},\vec{b}\rangle)) = 4\|\vec{a}\times\vec{b}\|^2$ and $2\,\mathrm{comm}_w(A,B) + \mathrm{frickeDisc} = 2\|A\|^2\|B\|^2$ | `Topic1FrickeCayley.t1_fricke_definite_commutator_exact` |
| `c1_unit_su2_reduction` | $\|A\|^2 = 1 \wedge \|B\|^2 = 1 \implies \mathrm{comm}_w(A, B) = 1 - 2\|\vec{a}\times\vec{b}\|^2$ | Unit `SU(2)` specialization |
| `c1_quat_mul_assoc`, `c1_quat_scan_assoc_4` | Associative 3-fold and 4-fold quaternion product scan | Non-abelian associative scan |
| `c1_so3_trace_bridge`, `c1_so3_frob_from_comm_w` | $\mathrm{tr}(R_{\mathrm{unnorm}}(Q)) = 3q_0^2 - \|\vec{q}\|^2$ and $\|R(AB)-R(BA)\|_F^2 = 16\|A\|^2\|B\|^2(\|A\|^2\|B\|^2 - \mathrm{comm}_w(A,B)) = 32\|A\|^2\|B\|^2\|\vec{a}\times\vec{b}\|^2$ | `Topic1FrickeCayley.t1_so3_frobenius_commutator_exact` |
| `c1_krein_inner_conserved_2x2`, `c1_krein_eigen_pairing_zero_2x2`, `c1_krein_broken_pt_null_norm_2x2` | Exact $2\times 2$ Gaussian-integer Krein inner product conservation under $J$-unitary evolution, $(\bar\lambda - \mu)\langle u, v\rangle_J = 0$, and broken-PT ($\mathrm{Im}\,\lambda \neq 0$) forced zero Krein norm $\langle v, v\rangle_J = 0$ | Indefinite Krein geometry |
| `c1_nonscalar_krein_ul_lu_split` | Under $G_3 = \mathrm{diag}(3,1,1)$, concrete diagonal defect matrices $D_{UL} = \mathrm{diag}(66,-83,16)$ (`0 < 16`, one negative diagonal entry) vs. $D_{LU} = \mathrm{diag}(66,-2,-11)$ (`-11 < 0`, two negative diagonal entries), strictly breaking scalar $I_3$ blindness (`diag(66,-83,4)` vs. `diag(66,-2,4)`) | Non-scalar Krein sign split |
| `c1_tetrahedral_z2_bianchi` | $\forall a,b,c,d,e,f : \mathrm{Bool},\; \mathrm{xor}(\mathrm{face}_1, \mathrm{face}_2, \mathrm{face}_3, \mathrm{face}_4) = \mathrm{false}$ (`64/64`) | `ClassicalHeritageAtlas.tetrahedral_z2_bianchi_universal` |

### 2.2 Sharp Obstructions

1. **Non-unit scale obstruction (`c1_nonunit_scale_obstruction`):** For $A = (1,1,0,0),\, B = (0,0,1,0)$ ($\|A\|^2 = 2, \|B\|^2 = 1$), $\mathrm{comm}_w(A,B) = 0 \neq -1 = 1 - 2\|\vec{a}\times\vec{b}\|^2$.
2. **Split-quaternion `GL(2, Z)` non-positivity (`c1_split_gl2_nonpos_obstruction`, `c1_split_cf53_strict_neg_witness`):** Split `Mat2Z` flips the Fricke discriminant sign to $\le 0$; $W = \begin{pmatrix}16 & 5\\ 3 & 1\end{pmatrix}$ yields $\mathrm{frickeSplit}(W) = -1156 < 0$.
3. **Obtuse Cayley sign flip (`c1_obtuse_cayley_sign_flip`):** At $(a,b,c,d) = (3,5,1,2)$, $3\cdot 1 - 5\cdot 2 = -7 < 0$.
4. **Abelian commutator vanishing (`c1_abelian_commutator_vanishes`):** Any aligned imaginary vectors yield $\|\vec{a}\times\vec{b}\|^2 = 0$ and $\mathrm{comm}_w(A,B) = \|A\|^2\|B\|^2$.

### 2.3 Exact-$\mathbb{Q}$ Oracle Cross-Check (`oracle.py`)

- Exhaustive integer grid `[-2, 2]^8`: **`390,625 / 390,625`** quaternion pairs verified (`grid_mismatches = 0`).
- Exact rational unit `SU(2)` witness: $A = (3/5, 4/5, 0, 0),\, B = (1/3, 2/3, 2/3, 0)$ gives `comm_w = 97/225`, `cross_sq = 64/225`, `expected_w = 1 - 2*(64/225) = 97/225`, and `so3_lhs = so3_rhs = 329728/50625`.
- Exhaustive Boolean `64/64` tetrahedral $\mathbb{Z}_2$ Bianchi verified (`0` mismatches).
- Exact `2×2` Krein broken-PT witness (`krein_broken_pt_null_norm = [0, 0]`) and `3×3` non-scalar `G_3` sign split (`UL: 1, LU: 2` vs `I_3`: `UL: 1, LU: 1`).

---

## 3. Bridge 2 — Shift / al-Ṭūsī / DFT4 / Walsh-Hadamard / 6×6 Flux-Helicity (`F0BaytC1Unify/C2Bridge.lean`, `24` Zero-Axiom Theorems)

| Operator Family | Zero-Axiom Lean Theorems | Exact Law / Obstruction | Oracle Cross-Check |
|---|---|---|---|
| **Unilateral Shift (`List Int`)** | `c2_shift_adjoint`, `c2_rshift_isometry`, `c2_lshift_contraction`, `c2_lshift_rshift_id`, `c2_rshift_lshift_non_id_obstruction` | $\langle R x, y\rangle = \langle x, L y\rangle$, $\|R x\|^2 = \|x\|^2$, $\|L x\|^2 \le \|x\|^2$, $L(R x) = x$, and **obstruction** $R(L[1,2,3]) = [0,2,3] \neq [1,2,3]$ | `4/4` arbitrary-length vectors + `R5_C2_F1` |
| **al-Ṭūsī Spherical Rotation** | `c2_tusi_rotation_norm_preserved`, `c2_tusi_rotation_adjoint`, `c2_tusi_hippopede_obstruction` | For $c^2 + s^2 = D^2$: $\|T_{c,s} v\|^2 = D^2\|v\|^2$, $\langle T_{c,s} u, v\rangle = \langle u, T_{c,-s} v\rangle$; **obstruction**: for $0 < D,\, ca < D,\, 0 < sa,\, 0 < st,\, 0 < ct$, the spherical hippopede lateral defect satisfies $0 < 2\,sa\,(D - ca)\,(st^2)\,ct$ | `3/3` Pythagorean triples `(3,4,5)`, `(5,12,13)`, `(8,15,17)` |
| **4-Point Real DFT** | `c2_fourier4_parseval_int` | $\|F_4^{\mathbb{R}} x\|^2 = 4\|x\|^2$ over $\mathbb{Z}^4$ | `200/200` exact-$\mathbb{Q}$ vectors |
| **4D & 16D Walsh-Hadamard** | `c2_walsh4_{self_adjoint,involution,parseval}`, `c2_walsh16_{self_adjoint,involution,parseval}` | $\langle H_n x, y\rangle = \langle x, H_n y\rangle$, $H_n^2 x = n x$, $\|H_n x\|^2 = n\|x\|^2$ for $n \in \{4, 16\}$ | `16/16` Walsh characters ($d=4$) |
| **6×6 Flux-Helicity Projectors** | `c2_fh_resolution_of_identity`, `c2_fh_self_adjoint`, `c2_fh_p0_idempotent`, `c2_fh_p0_ppos_orthogonal`, `c2_fh_p0_pneg_orthogonal`, `c2_fh_ppos_pneg_orthogonal`, `c2_fh_weighted_parseval` | Universal over ALL Pythagorean quadruples $k_x^2 + k_y^2 + k_z^2 = D^2$: $2D^2(P_0 + P_+ + P_-) = 2D^2 I_6$, self-adjointness, $P_0^2 = 2D^2 P_0$, pairwise orthogonality, and exact weighted Parseval via BAC-CAB (`k × (k × u) = (k·u)k - ‖k‖²u`); `oracle.py` additionally verifies $P_0^2=P_0, P_+^2=P_+, P_-^2=P_-$ | `8/8` Pythagorean wavevectors `(1,0,0), (0,1,0), (0,0,1), (1,2,2), (2,3,6), (1,4,8), (4,4,7), (2,6,9)` + exact VJP epilogue |
| **Sharp Obstructions** | `c2_nonsymm_orthog_obstruction`, `c2_nonpythagorean_fh_obstruction` | Skew-Hadamard $U_4$: $U_4^\top U_4 = 4I_4$ yet $U_4 \neq U_4^\top$ and $(U_4^2)_{00} = -2 \neq 4$; non-Pythagorean $k=(1,1,1)$ fails $k_x^2 + k_y^2 + k_z^2 = 2^2$ (`oracle.py` checks `isqrt(3)^2 != 3`) | Verified in `oracle.py` + `R5_C2_F2`, `R5_C2_F3` |

---

## 4. Axiom-Tier Tomography & Zero-Axiom Elevations (`F0BaytC1Unify/BaytResonance.lean`, `12` Zero-Axiom Theorems)

- Baseline 4-package audit of `bayt-al-hikma` (`heritage-corpus-atlas`, `heritage-exact-operators`, `raw-arabic-scientific-mesh`, `socratic-operator-seminar`): `94` public theorems (`13` `[]`, `16` `[propext]`, `65` `[propext, Quot.sound]`, `0` public Choice leaks), `27` private theorems, and `1,138` total compiled constants containing `2` live private `Classical.choice` leaks in `Topic2ValveKhipu.lean:132` (`totalVariation_nonneg` and `..._f`).
- Eliminating 2-element pattern lookahead + `simp [totalVariation]` via structural `induction xs` + `cases rest` removes both private Choice leaks (`2 -> 0`, `1,137/1,137` constants Choice-free), while adding `VerifyAxioms.lean` across the remaining `3` packages provides `4/4` package axiom audits.
- `BaytResonance.lean` formalizes the axiom-tier `TAU`-ladder (`s3_tau_cliff_gap >= 600`, `s3_tau_score_antitone`, `s3_statement_invariance_soundness`, `s3_zero_elevation_gain`) and elevates `7` flagship `bayt-al-hikma` theorems (`bayt_t1_fricke_homogeneity_16_zero`, `bayt_kn_silo_cut_edges_exact_zero`, `bayt_schur_3node_compounding_strict_zero`, `bayt_khwarizmi_completing_square_zero`, `bayt_biruni_dip_radius_cleared_zero`, `bayt_t3_schur_fraction_free_2x2_zero`, `bayt_totalVariation_nonneg_zero`) to literal `[]` (`0` axioms), plus `bayt_corpus_tomography_accounting`.
