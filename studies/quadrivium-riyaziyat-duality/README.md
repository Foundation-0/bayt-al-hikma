# Smooth hypotenuses, conic-pencil identities and power-grid quadrature in Lean 4

This study formalizes modern arithmetic and geometric identities in Lean 4, with an independent exact finite Python verifier. Historical names in identifiers are retained as labels, not as proof of historical authorship or transmission. No primary-source historical reconstruction was performed for this study.

The Gaussian-integer method, the monic cubic pencil and the arbitrary-power grid are modern formulations. The identification of Plimpton 322 with a generating-pair construction is contested; this study does not depend on that interpretation. The historical methods themselves are not formalized, and no historical priority is claimed.

## What this study proves

`QuadriviumRiyaziyatDualityCore.lean` contains 59 public theorems (44 main study theorems plus 15 commutative ring helper laws), verified with Lean 4.37.1, replayed by `leanchecker --fresh`, and with an author-reported uncached axiom traversal (not shipped or independently replayed).

### 1. Smooth hypotenuses and Mersenne prime extinction

A nondegenerate primitive integer right triangle admits Euclid’s parametrization with coprime opposite-parity positive integers p,q, represented here by a Gaussian integer `p + i q` whose norm `p^2 + q^2` is the hypotenuse. Modern iterated angle doubling maps `z` to `z^2`, multiplying the angle by two at each step.

- **Base 2 and base 12 smooth-hypotenuse obstruction (`base2_base12_circle_rank_zero`):** Because 3 stays prime in the Gaussian integers (`inert_mod3_sum_sq`) and opposite parity forces an odd hypotenuse (`odd_hypotenuse_of_opp_parity`), no primitive Pythagorean triple has hypotenuse `2^a * 3^b`.

- **Base 10 and base 60 pure-power restriction (`base10_base60_hypotenuse_pure_pow5`, `base60_cyclic_gen_closure`):** A primitive triple with a {2,3,5}-smooth hypotenuse has hypotenuse `5^c`. The separate norm identity checks `gNorm((3+4i)^k)=5^(2k)`; it does not classify all generators, primitive triples or group rank.

- **Universal Mersenne prime extinction (`gaussian_frobenius_inert`, `universal_mersenne_circle_extinction`):** For every Mersenne prime `ell = 2^r - 1` (`r >= 2`) and every pair `(p, q)` with neither coordinate divisible by `ell`, repeated doubling hits a step `1 <= k <= r - 1` where `ell` divides `Re((p + i q)^(2^k))` and not `Im`.

- **Plimpton 322 two-doubling wall (`plimpton_base60_extinct_by_step2`, `plimpton_base2_extinct_step1`, `mersenne_exhaustive_3_7_31`, `plimpton_step1_survivors_killed_by_7_at_step2`):** At `ell = 7`, for coordinates both nonzero modulo 7, step 1 or 2 has real part divisible by 7 and imaginary part not divisible by 7. The four step 1 survivors found by the finite Python search with p < 200 `(2, 1)`, `(3, 2)`, `(4, 1)`, `(5, 4)` hit `-7`, `-119`, `161`, `-1519` at step 2.

### 2. Modern conic pencil and resolvent identities

A modern representation of a monic cubic uses the parabola `y = x^2` and a second conic `Q_lam(x,y)=0`. This is motivated by classical conic constructions, but is not attributed to Omar Khayyam. It does not formalize his separate cubic species or identify them with the Ferrari-Lagrange resolvent.

Using a reflective 4-variable polynomial normalizer (`Poly4`) built inside the file, all identities below hold over every commutative ring `CR R`:

- **Pencil intersection (`khayyam_pencil_parabola_intersection`):** Substituting `y = x^2` into `Q_lam(x, y)` gives `x * (x^3 + a x^2 + b x + c)` for every parameter `lam`.

- **Coefficient rewriting (`khayyam_circle_iff_depressed`):** the theorem proves only `(-lam = 1 ∧ a = 0) ↔ (lam = -1 ∧ a = 0)`. It defines no circle predicate and proves no conic classification.

- **Resolvent cubic (`khayyam_det2M_eq_two_resolvent`, `khayyam_resolvent_vieta_factor`):** The projective degeneracy determinant `det(2 M(lam))` equals `2 * R_f(lam)`, where `R_f(lam) = lam^3 + 2 b lam^2 + (b^2 + a c) lam + (a b c - c^2)` has Vieta roots `lam_k = r_i * r_j - b`.

- **Universal discriminant law (`khayyam_resolvent_disc_eq_c_sq_disc`):** Over every commutative ring, `disc(R_f) = c^2 * disc(f)`.

- **Three-root witness (`khayyam_missed_quadrinomial_witness`):** The quadrinomial `(x - 1)(x - 2)(x - 3) = x^3 - 6 x^2 + 11 x - 6` maps to resolvent roots `{-9, -8, -5}`, giving three positive integer roots with discriminant `4` and resolvent discriminant `144 = (-6)^2 * 4`.

### 3. Modern power-grid quadrature identities

The formulas extend unequal power-grid strips and uniform power sums to all positive integer powers. They are modern identities; no claim is made that historical scholars proved the general-m statements. The fourth-power calculation is not an argument about revolving a parabola about its axis. A fourth-power cross-section calculation can arise for revolution about an ordinate (perpendicular to the parabola’s axis); no primary-source attribution or solid-volume theorem is established here.

- **Young-Legendre complementarity (`thabit_haytham_young_legendre_lower`, `thabit_haytham_young_legendre_upper`, `thabit_darboux_gap_exact`):** For all `m, n >= 1`, the power-grid lower sum for `x^(1/m)` plus the uniform upper sum for `x^m` equals 1, the power-grid upper sum plus the uniform lower sum equals 1, and the bracket width is `1 / n`.

- **Trapezoidal-average laws at `m = 2` and `m = 3` (`haytham_sum_sq`, `haytham_sum_cube`, `thabit_m2_midpoint_exact`, `thabit_m3_midpoint_exact`):** The endpoint (trapezoidal) average `M_n(m) = (L_n + U_n) / 2` gives `M_n(2) = 2/3 - 1/(6 n^2)` and `M_n(3) = 3/4 - 1/(4 n^2)`. One Richardson step `(4 M_{2n} - M_n) / 3` reaches the exact integral for every `n >= 1` (`thabit_m2_richardson_exact`, `thabit_m3_richardson_exact`).

- **Fourth-power Bernoulli onset (`haytham_sum_fourth`, `thabit_m4_bernoulli_B4_onset`, `thabit_m4_richardson_1step_residual`):** At `m = 4`, `B_4 = -1/30` enters: `M_n(4) = 4/5 - 1/(3 n^2) + 1/(30 n^4)`. One Richardson step leaves an exact nonzero residual `-1 / (120 n^4)`.

- **Geometric-grid rational squeeze (`geomSum_mul_sub`, `geomSum_succ_alt`, `fermat_archimedes_geometric_squeeze`):** For every rational ratio `0 < p / q < 1` and every `m >= 1`, the geometric Riemann sums strictly bracket `m / (m + 1)`.

## Files

| File | Role |
| --- | --- |
| `QuadriviumRiyaziyatDualityCore.lean` | Standalone Lean 4.37.1 proofs (`Init` only, 59 public theorems) |
| `check_axioms.lean` | Prints axioms for all 59 public theorems |
| `verify_quadrivium_riyaziyat_duality.py` | Independent exact Python (`int` and `Fraction`) verifier for all three pillars |
| `SHA256SUMS.txt` | SHA-256 digests for three source files and the README |

## How to verify locally

Requires Lean 4.37.1 (`lean`, `leanchecker`) and Python 3.11+ (standard library only).

```bash
cd studies/quadrivium-riyaziyat-duality

# 1. Compile with warnings as errors, replay in leanchecker, and inspect axioms
lean -DwarningAsError=true -M 2048 -j 1 -o QuadriviumRiyaziyatDualityCore.olean QuadriviumRiyaziyatDualityCore.lean
LEAN_PATH=. leanchecker --fresh QuadriviumRiyaziyatDualityCore
LEAN_PATH=. lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -f QuadriviumRiyaziyatDualityCore.olean

# 2. Run the exact Python verifier in three isolated modes and check byte-identical output
python3 -I -B verify_quadrivium_riyaziyat_duality.py > /tmp/qrd_m1.json
python3 -I -O -B verify_quadrivium_riyaziyat_duality.py > /tmp/qrd_m2.json
python3 -I -B -W error verify_quadrivium_riyaziyat_duality.py > /tmp/qrd_m3.json
cmp -s /tmp/qrd_m1.json /tmp/qrd_m2.json && cmp -s /tmp/qrd_m1.json /tmp/qrd_m3.json && echo "3-mode parity OK"
rm -f /tmp/qrd_m1.json /tmp/qrd_m2.json /tmp/qrd_m3.json

# 3. Check file digests
sha256sum -c SHA256SUMS.txt
```
