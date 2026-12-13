# Classical Algebra, Stereographic Optics & Constructive Arithmetic in Pure-`Init` Lean `4.36.0`

- **Study ID:** `CLASSICAL_LAURENT_BIRUNI_KASHI_LEAN4`
- **Toolchain:** `leanprover/lean4:v4.36.0` (`packages = []`, zero `Mathlib`/`Std` imports)
- **Theorem Inventory:** `18/18` public theorems verified with zero axioms (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`/`Lean.trustCompiler`) via `lake build`, `lake env leanchecker --fresh ClassicalAlgebraAndOpticsHeritage`, and `VerifyAxioms.lean`
- **Certificate SHA-256s:**
  - `payload_sha256`: `79459e79f8b677e65bb9af43386223b9ae930e52a95cc376c1a470e24d513e97`
  - `certificate_sha256`: `a6931aba30bc26470077c21e3504ec761889de2ec4d551544e5082fb23d79120`
  - `heritage_lean4_certificate.json`: `5373074006e545f28b61ac2cdbd4e2d4b2125333082b0e76d0f589053d5160ab`

---

## Five Formalized Heritage Sections (`18` Theorems)

### 1. Summation Identities & $\mathbb{Z}$-Indexed Laurent Algebra (`6` Theorems)
- **Al-Karajī (`al_karaji_sum_cubes_eq_sum_sq`, `al_karaji_sum_cubes_cleared_universal`):** Universal inductive proof of $\sum_{k=1}^n k^3 = (\sum_{k=1}^n k)^2$ and cleared identity $4 \sum_{k=1}^n k^3 = n^2 (n+1)^2$, replayed in pure $\mathbb{Z}$ for $n = 0..40$.
- **Al-Samawʾal al-Maghribī (`al_samawal_laurent_monomial_index_law`, `al_samawal_laurent_table_mul_exact`):** Universal $\mathbb{Z}$-indexed Laurent monomial exponent monoid laws and exact equivalence between tabular row-wise Laurent multiplication (`laurentTableMul`) and convolution (`laurentConvCoeff`), plus exact coefficient verification across `26` evaluation points (`[(2,2),(3,1),(4,-1)] * [(5,1),(-1,-2)] -> [10, 15, 18, -3, -4]` at exponents `[3, 2, 0, -1, -3]`).
- **Ibn al-Haytham (`ibn_al_haytham_cube_to_fourth_identity`, `ibn_al_haytham_sum_fourth_powers_universal`):** Universal discrete summation-by-parts $(n+1)\sum_{k=1}^n k^3 = \sum_{k=1}^n k^4 + \sum_{j=0}^{n-1}\sum_{k=0}^j k^3$ and exact cleared fourth-power formula $30 \sum_{k=1}^n k^4 = n(n+1)(2n+1)(3n^2+3n-1)$ (explicitly rejecting denominator `15`).

### 2. Al-Bīrūnī Stereographic $S^2$ Projection & `2/1` Diagonal Obstruction (`3` Theorems)
- **Stereographic Sphere Invariant (`biruni_asturlab_stereographic_sphere_invariant`):** South-pole *Istīʿāb al-Wujūh* map $(2ud, 2vd, d^2 - u^2 - v^2) / (u^2 + v^2 + d^2)$ preserving $x^2 + y^2 + z^2 = 1$, cross-ratio $(u^2+v^2)/d^2 = (1-z)/(1+z)$, north/south pole duality ($z_N = -z_S$), and *Taḥdīd* secant dip bound $(R+h)^2 - R^2 = h(2R+h) > 2Rh$.
- **Circle/Line Pullback (`biruni_stereographic_circle_line_and_rim_blowup`):** Exact planar circle pullback under inverse stereographic projection, linear degeneration at $C + D = 0$, and conformal rim monotonicity.
- **Flat-Lattice Diagonal Obstruction (`biruni_ibn_sina_flat_diagonal_2_to_1_obstruction`):** Constructive $2$-adic infinite descent proving $c^2 = 2 a^2 \implies a = c = 0$ over $\mathbb{N}$ and $\mathbb{Z}$, paired with `5` Pell convergent bounds ($|c^2 - 2a^2| = 1$) and $(3,4,5)$, $(5,12,13)$ circle triples.
- **Dynamic Corpus Manifest Verification:** `biruni_corpus_manifest.json` (`biruni_asturlab`, `15,907` tokens, corpus SHA-256 `be393fecf6d0394af949c305d5c31e9621abd48d61b5537d6e83547d87eba666`) is verified dynamically at runtime against `../../raw-arabic-scientific-mesh/s92_raw_arabic_anchor.json` (`eeffe3c912d8f4037b5e04cfc06abbe6fd9145802ca9009ac0a2ae184621db89`) and cross-bound to Lean constant `biruniTokens` with zero hardcoded corpus hashes or token counts in `verify_heritage_lean4.py`.

### 3. Girih $\frac{1}{2}\mathbb{Z}[\varphi]$ Ring, Al-Kāshī Chords & Al-Ṭūsī Couple (`3` Theorems)
- **Girih Decagonal Ring (`heritage_girih_half_zphi_closure_and_v120_bridge`):** Exact $\mathbb{Z}[\varphi]$ ($\varphi^2 = \varphi + 1$) Chebyshev cosine recurrence $c_1 c_k = c_{k+1} + c_{k-1}$ for $k=1..4$ and verification that all `120` scaled vertices of the 600-cell lie inside the Girih coordinate ring box.
- **Al-Kāshī Chord-Doubling & Cubic Contraction (`heritage_kashi_rational_chord_and_cubic_contraction`):** Rationalized chord identity $(2R^2 - 2Rc)(2R^2 + 2Rc) = (2Rs)^2$ avoiding subtraction cancellation, algebraic cubic difference factorization $4x^3 - 4y^3 = 4(x-y)(x^2+xy+y^2)$, and exact Lipschitz contraction bounds `1/225` ($R=60, B=2$) and `1/625` ($R=50, B=1$).
- **Al-Ṭūsī Couple & Isoclinic Split (`heritage_tusi_couple_sum_difference_and_isoclinic_bridge`):** Exact rectilinear counter-rotating cancellation $y_{\text{Tusi}} = 0$, $x_{\text{Tusi}}^2 + (2Rs_L)^2 = 4R^2(c_L^2 + s_L^2)$, and `SO(2) × SO(2)` product-to-sum isoclinic decomposition.

### 4. Al-Khwārizmī Group Completion & Al-Kāshī Base-60 Carry (`3` Theorems)
- **Group Completion (`khwarizmi_al_jabr_muqabala_group_completion_iff`):** Universal equivalence `ofPair a b = ofPair c d <-> a + d = c + b` and its $\mathbb{Z}$-indexed multiset generalization (`zsub rp rn = zsub sp sn <-> zadd rp sn = zadd sp rn`).
- **Base-60 Positional Carry (`kashi_sexagesimal_positional_carry_exact`):** Universal value-preserving base-60 normalization (`sexaEvalLSB (normSexa ds) = sexaEvalLSB ds`, `allDigitsLt60 (normSexa ds) = true`) plus exact MSB encoding of $60 \sin(1^\circ)$ digits `[1, 2, 49, 43, 11, 14] -> 814259474`.
- **Fixed-Radix Remainder Wall (`kashi_fixed_radix_truncation_remainder_wall`):** Exact Euclidean quotient-remainder conservation for base $b$ and $b^k$ (`0 < b`), quantifying truncation remainder loss across radices $60^1..60^4$.

### 5. Al-Samawʾal Ruffini Division, Al-Kāshī $\mathbb{Z}[\sqrt{2}]$ Polish & Back-Substitution (`3` Theorems)
- **Polynomial Table & Ruffini Division (`samawal_poly_table_algebra_and_ruffini_division`):** Universal `polyAdd`/`polyScale`/`polyMul` evaluation homomorphisms, universal synthetic Ruffini remainder identity $p(x) = (x-r)q(x) + p(r)$, and the concrete *al-Bāhir* witness `[-3, -3, -1, 3] / (x - 2)` giving quotient `[7, 5, 3]` and remainder `11`.
- **Horner Equivalence & $\mathbb{Z}[\sqrt{2}]$ Cubic Polish (`kashi_horner_table_and_cubic_polish_contraction`):** Universal Horner MSB equivalence `hornerEval 0 (listRev p) x = polyEval p x`, non-negativity of $2d^3 - (3d^2 u - u^3) = (d-u)^2(2d+u)$ on $[0, 2d]$, exact $\mathbb{Z}[\sqrt{2}]$ contraction witness, and integer `isqrt` bracket `1414213/10^6 < sqrt(2) < 1414214/10^6`.
- **Pyramidal Sum & Triangular Back-Substitution (`samawal_pyramidal_sum_and_triangular_backsub_unique`):** Universal induction $6 \sum_{k=1}^n k^2 = n(n+1)(2n+1)$ (`sumSq 10 = 385`) and uniqueness/injectivity of invertible $3\times 3$ upper-triangular linear systems (`u00, u11, u22 != 0`).

---

## Verification Ledger

- **Lean `4.36.0` Build & Kernel Audit:** `lake build` (`RC=0`), `lake env leanchecker --fresh ClassicalAlgebraAndOpticsHeritage` (`RC=0`), and `lake env lean VerifyAxioms.lean` (`18/18` zero-axiom theorems matching `axiom_audit.log` byte-for-byte).
- **Pure-$\mathbb{Z}/\mathbb{Q}$ & Three-Mode Parity:** `0` bare `assert`s, `0` floats, `0` `ast.Div`, `0` `ast.Pow`, `16/16` built-in R5 controls killed, `6/6` standalone R5 tamper tests passing across `-I -B`, `-I -O -B`, and `-I -B -W error`, and `2/2` built-in `--test` checks passing.
