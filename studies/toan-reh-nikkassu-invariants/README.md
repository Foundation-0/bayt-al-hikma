# Plimpton 322 regular unit-circle finiteness, Rhind 2/p four-term prime barrier, and Dai Thanh frustum and sagitta geometry in Lean 4

This study proves three arithmetic and geometric theorems connecting Mesopotamian base-60 tables (Plimpton 322 and BM 85194), Ancient Egyptian papyri (Rhind and Moscow Mathematical Papyri), and classical Vietnamese *Toan hoc* manuals (*Dai Thanh Toan Phap* and *Lap Thanh Toan Phap*) in Lean 4. Every proof uses only Lean's core `Init` library, and an exact Python script checks all three parts.

Modern terms (cyclotomic divisibility, bilinear covariance, and fixed-point rounding ULP bounds) describe structural properties of the historical procedures. They do not attribute modern algebraic notation to classical scribes or authors.

## What this study proves

`ToanRehNikkassuInvariantsCore.lean` contains 25 public theorems (57 total theorems including private helpers) verified with Lean 4.37.1, replayed by `leanchecker --fresh`, and checked by an uncached transitive axiom audit.

### 1. Mesopotamian Plimpton 322 regular unit-circle finiteness

Babylonian base-60 reciprocal tables draw generators from the regular 5-smooth numbers `S_5 = {2^a * 3^b * 5^c}`, whose prime factors divide 60. Coprime regular pairs `(p, q)` with `p > q >= 1` generate right triangles `(p^2 - q^2, 2pq, p^2 + q^2)` that land directly on `S^1(Z[1/60])` without rescaling when `p^2 + q^2` also lies in `S_5`.

- **Cyclotomic obstructions (`thirteen_dvd_pow5_four_mul`, `prime1181_dvd_pow9_odd_five`):** Proves `13` divides `5^(4k) - 1` and `1181` divides `9^(10k + 5) + 1` for all `k >= 0`, blocking higher powers of 5 from matching sums of powers of 4 and 9.

- **Exponential Diophantine classification (`eq_one_add_pow4_pow9_eq_pow5`, `eq_pow4_add_pow9_eq_pow5`, `eq_pow9_add_one_eq_two_pow5`):** Solves all three parity and 3-adic branches over all natural numbers: `1 + 4^a * 9^b = 5^g` forces `(1, 0, 1)`, `4^a + 9^b = 5^g` forces `(2, 1, 2)`, and `9^b + 1 = 2 * 5^g` forces `(1, 1)`.

- **Complete `Nat^2` classification (`plimpton_s5_unit_circle_iff`, `plimpton_s5_unit_circle_max_hypotenuse_25`):** Across all infinitely many coprime pairs `(p, q)` in `S_5^2` with `p > q >= 1`, `p^2 + q^2` lies in `S_5` if and only if `(p, q)` is `(2, 1)`, `(3, 1)`, or `(4, 3)`. Every such generator has hypotenuse `p^2 + q^2 <= 25`.

### 2. Rhind Mathematical Papyrus 2/p four-term prime barrier and nine-prime exception set

The Rhind Mathematical Papyrus (RMP) opens with its `2/n` rectifier table, expressing `2/n` for odd `n` from `3` to `101` as a sum of at most four distinct unit fractions `1/d_1 + ... + 1/d_k` (`k <= 4`). Writing `M_{<=4}(2/p)` for the smallest possible maximum denominator among distinct `<= 4`-term unit-fraction representations of `2/p`, this section classifies every odd prime `p` in `Nat`.

- **Universal `6n` four-term construction (`rhind_universal_four_term_6n`):** For every `n >= 1`, `2/n = 1/n + 1/(2n) + 1/(3n) + 1/(6n)` gives a valid four-term split with maximum denominator `6n` (the identity used in RMP at `n = 101`).

- **Complete odd-prime `< 6p` classification (`rhind_four_term_lt_6p_iff`, `rhind_exception_primes_lt_6p`):** Using Euclid's lemma (`prime_dvd_mul`) and `60 = lcm(1..5)`, proves for every odd prime `p` in `Nat` that `2/p` admits a `<= 4`-term split with maximum denominator `< 6p` if and only if `p` is in `{3, 5, 7, 11, 13, 17, 29, 31, 73}`.

- **RMP barrier witnesses (`rhind_all_primes_gt_73_barrier_6p`, `rhind_p19_and_p101_barrier`):** Every odd prime `p > 73` satisfies `M >= 6p`, certifying RMP `p = 73 -> (60, 219, 292, 365)` at `5 * 73` as the largest `< 6p` prime exception in arithmetic, while RMP `p = 19` (`114`) and `p = 101` (`606`) attain `6p`.

- **Three-term floor and semiprime threshold (`rhind_three_term_superlinear_lb`, `rhind_semiprime_two_term_trichotomy`, `rhind_semiprime_balanced_witness`):** Proves `p^3 < 2 * M^2` for all `<= 3`-term splits of `2/p`, and proves the two-term `2/(pq)` threshold for odd primes `p < q` separating `q < p^2` (`2y >= q(p + q)`, attained at RMP `35, 91`) from `p^2 < q` (`2y >= pq(p + 1)`).

### 3. Dai Thanh Toan Phap, Moscow Papyrus Problem 14, and BM 85194 frustum and sagitta laws

Classical Vietnamese *Dai Thanh Toan Phap* (Luong The Vinh and Vu Huu) treats rectangular frustums (*phuong dinh*) and wedges (*so dong*), circular-segment areas (*vien dien*) from chord `c` and sagitta `v`, and precomputed division tables (*Lap Thanh*).

- **Bilinear frustum covariance (`frustum_mid_covariance_identity`, `frustum_end_covariance_identity`, `frustum_cavalieri_two_to_one`):** Over `Int` (cleared by `12`), proves `V12Exact - V12Mid = h(a_2 - a_1)(b_2 - b_1)`, `V12End - V12Exact = 2h(a_2 - a_1)(b_2 - b_1)`, and `2 * V12Mid + V12End = 3 * V12Exact`.

- **Moscow Papyrus specialization and saddle flip (`mmp14_square_frustum_specialization`, `frustum_saddle_wedge_sign_flip`):** Specializes to Moscow Mathematical Papyrus Problem 14 (`h = 6, a = 2, b = 4 -> 56`) and proves the midsection inequality reverses (`V12Exact < V12Mid`) on antiprism saddle wedges (`a_1 < a_2` and `b_2 < b_1`).

- **Circular-segment `8/13` crossover and Huygens bound (`daithanh_archimedes_crossover_8_13`, `daithanh_strictly_lt_huygens`):** On `c^2 = 4v(2R - v)` (`c, v > 0`), proves `(cv + v^2)/2 = (2/3)cv` if and only if `13v = 8R` (`v/R = 8/13`), while Huygens' rational bound `(2/3)cv + v^3/(2c)` strictly exceeds `(cv + v^2)/2` for all `v > 0`.

- **Fixed-point table saturation (`lapthanh_q16_rounding_crossover_k8`):** Comparing linear interpolation step `2^(-k)` on `1/x` over `[1, 2)` (error denominator `2^(2k + 2)`) against 16-bit fractional rounding (half-ULP denominator `2^17`), proves interpolation error exceeds rounding for `k <= 7` and rounding dominates for all `k >= 8` (256-entry, 512-byte table).

## Files

| File | Role |
| --- | --- |
| `ToanRehNikkassuInvariantsCore.lean` | Standalone Lean 4.37.1 proofs (`Init` only, 25 public theorems, 57 total) |
| `check_axioms.lean` | Prints axioms for all 25 public theorems |
| `verify_toan_reh_nikkassu.py` | Independent exact `int` and `Fraction` Python verifier across all three parts |
| `SHA256SUMS.txt` | SHA-256 digests for the study files |

## How to verify locally

Requires Lean 4.37.1 (`lean`, `leanchecker`) and Python 3.11+ (standard library only).

```bash
cd studies/toan-reh-nikkassu-invariants

# 1. Compile with warnings as errors, replay in leanchecker, and inspect axioms
lean -DwarningAsError=true -M 2048 -j 1 --root=. -o ToanRehNikkassuInvariantsCore.olean ToanRehNikkassuInvariantsCore.lean
LEAN_PATH=. leanchecker --fresh ToanRehNikkassuInvariantsCore
LEAN_PATH=. lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f ToanRehNikkassuInvariantsCore.olean

# 2. Run the exact Python verifier in three isolated modes and check byte-identical output
python3 -I -B verify_toan_reh_nikkassu.py > /tmp/trn_m1.json
python3 -I -O -B verify_toan_reh_nikkassu.py > /tmp/trn_m2.json
python3 -I -B -W error verify_toan_reh_nikkassu.py > /tmp/trn_m3.json
cmp -s /tmp/trn_m1.json /tmp/trn_m2.json && cmp -s /tmp/trn_m1.json /tmp/trn_m3.json && echo "3-mode parity OK"
rm -f /tmp/trn_m1.json /tmp/trn_m2.json /tmp/trn_m3.json

# 3. Check file digests
sha256sum -c SHA256SUMS.txt
```
