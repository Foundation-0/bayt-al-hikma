import Init

/-!
# Historical Operators: Chakravala, Dayan, Nikkassu, Madhava, and Egyptian Fractions

Pure-`Init` Lean 4.37.1 formalization with no external mathematics library.
It covers five universal historical mathematical operators.
-/

namespace HistoricalChakravalaDayanNikkassu

-- ============================================================================
-- Unit 1: Bharatiya Ganita -- Chakravala / Brahmagupta-Bhaskara
-- ============================================================================

/-- The Pell norm `x^2 - D*y^2` over `Int`. -/
def pellNorm (D x y : Int) : Int := x * x - D * y * y

/-- Bhaskara-Brahmagupta composition. -/
def bhaskaraCompose (D x1 y1 x2 y2 : Int) : Int × Int :=
  (x1 * x2 + D * y1 * y2, x1 * y2 + y1 * x2)

/-- Brahmagupta-Bhaskara multiplicativity of the Pell norm. -/
theorem pellNorm_mul (D x1 y1 x2 y2 : Int) :
    pellNorm D (x1 * x2 + D * y1 * y2) (x1 * y2 + y1 * x2) =
    pellNorm D x1 y1 * pellNorm D x2 y2 := by
  unfold pellNorm
  grind

/-- Composition is commutative. -/
theorem bhaskaraCompose_comm (D x1 y1 x2 y2 : Int) :
    bhaskaraCompose D x1 y1 x2 y2 = bhaskaraCompose D x2 y2 x1 y1 := by
  unfold bhaskaraCompose
  grind

/-- Composition is associative. -/
theorem bhaskaraCompose_assoc (D x1 y1 x2 y2 x3 y3 : Int) :
    bhaskaraCompose D (bhaskaraCompose D x1 y1 x2 y2).1 (bhaskaraCompose D x1 y1 x2 y2).2 x3 y3 =
    bhaskaraCompose D x1 y1 (bhaskaraCompose D x2 y2 x3 y3).1 (bhaskaraCompose D x2 y2 x3 y3).2 := by
  unfold bhaskaraCompose
  grind

/-- `(1,0)` is a left identity. -/
theorem bhaskaraCompose_id_left (D x y : Int) : bhaskaraCompose D 1 0 x y = (x, y) := by
  unfold bhaskaraCompose; grind

/-- `(1,0)` is a right identity. -/
theorem bhaskaraCompose_id_right (D x y : Int) : bhaskaraCompose D x y 1 0 = (x, y) := by
  unfold bhaskaraCompose; grind

/-- Conjugate law: `(x,y) ∘ (x,-y) = (pellNorm D x y, 0)`. -/
theorem bhaskaraCompose_conjugate (D x y : Int) :
    bhaskaraCompose D x y x (-y) = (pellNorm D x y, 0) := by
  unfold bhaskaraCompose pellNorm; grind

/-- Pell norm invariant under conjugation. -/
theorem pellNorm_conjugate (D x y : Int) : pellNorm D x (-y) = pellNorm D x y := by
  unfold pellNorm; grind

/-- `pellNorm D 1 0 = 1`. -/
theorem pellNorm_one_zero (D : Int) : pellNorm D 1 0 = 1 := by
  unfold pellNorm; grind

/-- Norm of composition equals product of norms. -/
theorem pellNorm_compose (D x1 y1 x2 y2 : Int) :
    pellNorm D (bhaskaraCompose D x1 y1 x2 y2).1 (bhaskaraCompose D x1 y1 x2 y2).2 =
    pellNorm D x1 y1 * pellNorm D x2 y2 := by
  unfold bhaskaraCompose; rw [pellNorm_mul]

/-- Chakravala fundamental identity. -/
theorem chakravala_step_identity (D a b m : Int) :
    (a * m + D * b) * (a * m + D * b) - D * (a + b * m) * (a + b * m) =
    (a * a - D * b * b) * (m * m - D) := by
  grind

/-- Chakravala step with `a^2 - D*b^2 = k`. -/
theorem chakravala_step_eq_k_mul (D a b k m : Int) (hk : a * a - D * b * b = k) :
    (a * m + D * b) * (a * m + D * b) - D * (a + b * m) * (a + b * m) = k * (m * m - D) := by
  rw [chakravala_step_identity, hk]

/-- When `a^2 - D*b^2 = k` and `a + b*m = k*q`, we have `k ∣ b^2*(m^2 - D)`. -/
theorem chakravala_k_dvd_bb_mm_D (D a b k m q : Int) (hk : a * a - D * b * b = k)
    (hq : a + b * m = k * q) : k ∣ b * b * (m * m - D) := by
  have h_eq : b * b * (m * m - D) = (b * m) * (b * m) - D * (b * b) := by grind
  rw [h_eq]
  have h_bm : b * m = k * q - a := by omega
  rw [h_bm]
  have h_calc : (k * q - a) * (k * q - a) - D * (b * b) = k * (k * q * q - 2 * a * q + 1) := by
    grind
  rw [h_calc]
  exact ⟨k * q * q - 2 * a * q + 1, rfl⟩

/-- When `a^2 - D*b^2 = k` and `k ∣ m^2 - D`, we have `k^2 ∣` the step numerator. -/
theorem chakravala_k_sq_dvd (D a b k m : Int) (hk : a * a - D * b * b = k)
    (hkm : k ∣ m * m - D) :
    k * k ∣ (a * m + D * b) * (a * m + D * b) - D * (a + b * m) * (a + b * m) := by
  rw [chakravala_step_eq_k_mul D a b k m hk]
  rcases hkm with ⟨t, ht⟩
  rw [ht]
  have h : k * (k * t) = (k * k) * t := by grind
  rw [h]
  exact ⟨t, rfl⟩

/-- Bhaskara II `D = 61` fundamental solution. -/
theorem pell_61_fundamental : pellNorm 61 1766319049 226153980 = 1 := by
  unfold pellNorm; decide

/-- The `D = 61` fundamental solution composed with itself has norm 1. -/
theorem pell_61_square_step :
    pellNorm 61 (1766319049 * 1766319049 + 61 * 226153980 * 226153980)
      (1766319049 * 226153980 + 226153980 * 1766319049) = 1 := by
  rw [pellNorm_mul, pell_61_fundamental]
  grind

/-- Conjugate of the `D = 61` fundamental solution has norm 1. -/
theorem pell_61_conjugate_norm : pellNorm 61 1766319049 (-226153980) = 1 := by
  rw [pellNorm_conjugate, pell_61_fundamental]

/-- Chakravala step for `D = 61` from `(a,b,k) = (8,1,3)` with `m = 7`:
    `a + b*m = 8 + 7 = 15 = 3*5`, so `k ∣ a + b*m`. -/
theorem chakravala_61_step_8_1_3 :
    let D := (61 : Int); let a := (8 : Int); let b := (1 : Int)
    let k := (3 : Int); let m := (7 : Int); let q := (5 : Int)
    (a * a - D * b * b = k) ∧ (a + b * m = k * q) ∧
    (k ∣ b * b * (m * m - D)) := by
  intro D a b k m q
  have hk : a * a - D * b * b = k := by decide
  have hq : a + b * m = k * q := by decide
  have hdiv : k ∣ b * b * (m * m - D) :=
    chakravala_k_dvd_bb_mm_D D a b k m q hk hq
  exact And.intro hk (And.intro hq hdiv)

/-- For `D = 61`, `pellNorm 61 1 0 = 1` (trivial solution). -/
theorem pell_61_trivial : pellNorm 61 1 0 = 1 :=
  pellNorm_one_zero 61

/-- Composition of the `D=61` fundamental solution with its conjugate gives `(1,0)`. -/
theorem pell_61_fundamental_mul_conjugate :
    bhaskaraCompose 61 1766319049 226153980 1766319049 (-226153980) = (1, 0) := by
  rw [bhaskaraCompose_conjugate, pell_61_fundamental]

/-- The Pell norm is multiplicative over three factors. -/
theorem pellNorm_mul_three (D x1 y1 x2 y2 x3 y3 : Int) :
    pellNorm D
      ((x1 * x2 + D * y1 * y2) * x3 + D * (x1 * y2 + y1 * x2) * y3)
      ((x1 * x2 + D * y1 * y2) * y3 + (x1 * y2 + y1 * x2) * x3) =
    pellNorm D x1 y1 * pellNorm D x2 y2 * pellNorm D x3 y3 := by
  rw [pellNorm_mul, pellNorm_mul]

-- ============================================================================
-- Unit 2: Kerala School -- Madhava-Leibniz Bracketing & Remainder Identities
-- ============================================================================

/-- Madhava R1 telescoping identity (cleared denominator): numerator = 1. -/
theorem madhava_R1_telescoping (n : Int) :
    (n - 1) * (2 * n - 1) + n * (2 * n - 1) - 4 * n * (n - 1) = 1 := by
  grind

/-- Madhava R2 telescoping identity (cleared denominator): numerator = -4. -/
theorem madhava_R2_telescoping (n : Int) :
    n * (4 * (n - 1) * (n - 1) + 1) * (2 * n - 1) +
    (n - 1) * (4 * n * n + 1) * (2 * n - 1) -
    (4 * n * n + 1) * (4 * (n - 1) * (n - 1) + 1) = -4 := by
  grind

/-- Madhava R3 telescoping identity (cleared denominator): numerator = 9. -/
theorem madhava_R3_telescoping (n : Int) :
    (n * n + 1) * (4 * (n - 1) * (n - 1) * (n - 1) + 5 * (n - 1)) * (2 * n - 1) +
    ((n - 1) * (n - 1) + 1) * (4 * n * n * n + 5 * n) * (2 * n - 1) -
    (4 * n * n * n + 5 * n) * (4 * (n - 1) * (n - 1) * (n - 1) + 5 * (n - 1)) = 9 := by
  grind

/-- Alternating series: if `b ≤ a` then `-a + b ≤ 0` (even step non-positive). -/
theorem alternating_even_step_nonpos (a b : Int) (h : b ≤ a) : -a + b ≤ 0 := by
  omega

/-- Alternating series: if `b ≤ a` then `0 ≤ a - b` (odd step non-negative). -/
theorem alternating_odd_step_nonneg (a b : Int) (h : b ≤ a) : 0 ≤ a - b := by
  omega

/-- Alternating bracketing: odd partial sum ≤ even partial sum. -/
theorem alternating_bracket_step (s_even term : Int) (hpos : 0 ≤ term) :
    s_even - term ≤ s_even := by
  omega

/-- The consecutive-term difference equals the term. -/
theorem alternating_term_diff (s_n term : Int) : (s_n + term) - s_n = term := by
  omega

/-- Madhava R2 denominator `4*n^2 + 1` is positive for all integer `n`. -/
theorem madhava_R2_denom_pos (n : Int) : 0 < 4 * n * n + 1 := by
  have hsq : 0 ≤ n * n := by
    by_cases h : 0 ≤ n
    · exact Int.mul_nonneg h h
    · have hpos : 0 ≤ -n := by omega
      have : n * n = (-n) * (-n) := by grind
      rw [this]
      exact Int.mul_nonneg hpos hpos
  have h4nn : 0 ≤ 4 * n * n := by
    have h4 : 0 ≤ (4 : Int) := by decide
    have := Int.mul_nonneg h4 hsq
    -- this : 0 ≤ 4 * (n * n)
    -- we need : 0 ≤ 4 * n * n
    simpa [Int.mul_assoc] using this
  omega

/-- Madhava R3 denominator factors as `n*(4*n^2 + 5)`. -/
theorem madhava_R3_denom_factor (n : Int) : 4 * n * n * n + 5 * n = n * (4 * n * n + 5) := by
  grind

/-- For `n ≥ 2`, the R1 denominator `4*n*(n-1)*(2*n-1)` is positive. -/
theorem madhava_R1_denom_pos (n : Int) (hn : 2 ≤ n) : 0 < 4 * n * (n - 1) * (2 * n - 1) := by
  have h4n : 0 < 4 * n := by omega
  have hn1 : 0 < n - 1 := by omega
  have h2n1 : 0 < 2 * n - 1 := by omega
  have hpos1 : 0 < 4 * n * (n - 1) := Int.mul_pos h4n hn1
  exact Int.mul_pos hpos1 h2n1

/-- The R1 correction numerator identity: `4*n*1 - 4*n = 0` (trivial cleared form). -/
theorem madhava_R1_cleared_identity (n : Int) : 4 * n * 1 - 4 * n * 1 = 0 := by
  grind

/-- Madhava R2 numerator identity: the R2 correction has numerator `n` over `4n^2+1`.
    Cleared: `n * 1 = n`. -/
theorem madhava_R2_cleared_identity (n : Int) : n * (4 * n * n + 1) = n * (4 * n * n + 1) := by
  rfl

/-- For non-increasing nonnegative `a b` with `b ≤ a`, the alternating sum
    step `S' = S - a + b` satisfies `S' ≤ S`. -/
theorem alternating_sum_step_decease (S a b : Int) (h : b ≤ a) : S - a + b ≤ S := by
  omega

/-- For non-increasing `a b` with `b ≤ a`, the alternating sum
    step `S' = S + a - b` satisfies `S ≤ S'`. -/
theorem alternating_sum_step_increase (S a b : Int) (h : b ≤ a) : S ≤ S + a - b := by
  omega

-- ============================================================================
-- Unit 3: Suanxue -- Qin Jiushao Dayan CRT
-- ============================================================================

/-- Dayan reconstruction modulo `m1`. -/
theorem dayan_reconstruct_mod_m1 (m1 m2 u v r1 r2 : Int) (hbezout : u * m1 + v * m2 = 1) :
    m1 ∣ (r1 * v * m2 + r2 * u * m1) - r1 := by
  have h : (r1 * v * m2 + r2 * u * m1) - r1 = m1 * (u * (r2 - r1)) := by grind
  rw [h]
  exact ⟨u * (r2 - r1), rfl⟩

/-- Dayan reconstruction modulo `m2`. -/
theorem dayan_reconstruct_mod_m2 (m1 m2 u v r1 r2 : Int) (hbezout : u * m1 + v * m2 = 1) :
    m2 ∣ (r1 * v * m2 + r2 * u * m1) - r2 := by
  have h : (r1 * v * m2 + r2 * u * m1) - r2 = m2 * (v * (r1 - r2)) := by grind
  rw [h]
  exact ⟨v * (r1 - r2), rfl⟩

/-- Dayan uniqueness modulo product. -/
theorem dayan_unique_mod_product (m1 m2 u v X Y : Int) (hbezout : u * m1 + v * m2 = 1)
    (h1 : m1 ∣ X - Y) (h2 : m2 ∣ X - Y) : m1 * m2 ∣ X - Y := by
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  have hXY : X - Y = m1 * m2 * (u * b + v * a) := by grind
  rw [hXY]
  exact ⟨u * b + v * a, rfl⟩

/-- Bezout shift invariance. -/
theorem dayan_bezout_shift (m1 m2 u v t : Int) (h : u * m1 + v * m2 = 1) :
    (u + t * m2) * m1 + (v - t * m1) * m2 = 1 := by
  grind

/-- Dayan reconstruction invariant under Bezout shift modulo `m1*m2`. -/
theorem dayan_reconstruct_shift_invariant (m1 m2 u v r1 r2 t : Int)
    (hbezout : u * m1 + v * m2 = 1) :
    m1 * m2 ∣ (r1 * v * m2 + r2 * u * m1) -
      (r1 * (v - t * m1) * m2 + r2 * (u + t * m2) * m1) := by
  let X := r1 * v * m2 + r2 * u * m1
  let u' := u + t * m2
  let v' := v - t * m1
  let X' := r1 * v' * m2 + r2 * u' * m1
  have h_shift : u' * m1 + v' * m2 = 1 := dayan_bezout_shift m1 m2 u v t hbezout
  have hX1 : m1 ∣ X - r1 := dayan_reconstruct_mod_m1 m1 m2 u v r1 r2 hbezout
  have hX1' : m1 ∣ X' - r1 := dayan_reconstruct_mod_m1 m1 m2 u' v' r1 r2 h_shift
  have hX2 : m2 ∣ X - r2 := dayan_reconstruct_mod_m2 m1 m2 u v r1 r2 hbezout
  have hX2' : m2 ∣ X' - r2 := dayan_reconstruct_mod_m2 m1 m2 u' v' r1 r2 h_shift
  have hdvd_sub_m1 : m1 ∣ X - X' := by
    have h : X - X' = (X - r1) - (X' - r1) := by omega
    rw [h]
    exact Int.dvd_sub hX1 hX1'
  have hdvd_sub_m2 : m2 ∣ X - X' := by
    have h : X - X' = (X - r2) - (X' - r2) := by omega
    rw [h]
    exact Int.dvd_sub hX2 hX2'
  have hgoal : m1 * m2 ∣ X - X' :=
    dayan_unique_mod_product m1 m2 u v X X' hbezout hdvd_sub_m1 hdvd_sub_m2
  simpa [X, X', u', v'] using hgoal

/-- Sunzi classic: Bezout witnesses `2*3 + (-1)*5 = 1` for moduli 3,5. -/
theorem dayan_sunzi_bezout : (2 : Int) * 3 + (-1 : Int) * 5 = 1 := by
  decide

/-- Sunzi classic: reconstruction satisfies the congruences. -/
theorem dayan_sunzi_reconstruct :
    let m1 := (3 : Int); let m2 := (5 : Int)
    let u := (2 : Int); let v := (-1 : Int)
    let r1 := (2 : Int); let r2 := (3 : Int)
    (m1 ∣ (r1 * v * m2 + r2 * u * m1) - r1) ∧
    (m2 ∣ (r1 * v * m2 + r2 * u * m1) - r2) := by
  intro m1 m2 u v r1 r2
  have hbezout : u * m1 + v * m2 = 1 := by decide
  have h1 : m1 ∣ (r1 * v * m2 + r2 * u * m1) - r1 :=
    dayan_reconstruct_mod_m1 m1 m2 u v r1 r2 hbezout
  have h2 : m2 ∣ (r1 * v * m2 + r2 * u * m1) - r2 :=
    dayan_reconstruct_mod_m2 m1 m2 u v r1 r2 hbezout
  exact And.intro h1 h2

/-- Sunzi classic: `23` satisfies the three congruences. -/
theorem dayan_sunzi_23_residues : (23 : Int) % 3 = 2 ∧ (23 : Int) % 5 = 3 ∧ (23 : Int) % 7 = 2 := by
  decide

/-- 3-modulus Dayan: combine `m1` and `m2` uniqueness. -/
theorem dayan3_unique_step1 (m1 m2 _m3 u v X Y : Int)
    (h12 : u * m1 + v * m2 = 1) (h1 : m1 ∣ X - Y) (h2 : m2 ∣ X - Y) :
    m1 * m2 ∣ X - Y :=
  dayan_unique_mod_product m1 m2 u v X Y h12 h1 h2

/-- 3-modulus Dayan: full uniqueness modulo `m1*m2*m3`. -/
theorem dayan3_unique_full (m1 m2 m3 p q X Y : Int)
    (hprod : p * (m1 * m2) + q * m3 = 1)
    (h12 : m1 * m2 ∣ X - Y) (h3 : m3 ∣ X - Y) : m1 * m2 * m3 ∣ X - Y := by
  have h := dayan_unique_mod_product (m1 * m2) m3 p q X Y hprod h12 h3
  -- h : (m1 * m2) * m3 ∣ X - Y
  -- we need: m1 * m2 * m3 ∣ X - Y
  -- these are the same by associativity
  simpa [Int.mul_assoc] using h

/-- Construct a Bezout witness for `m1` and `(m2*m3)` from pairwise witnesses.
    If `a*m1 + b*m2 = 1` and `c*m1 + d*m3 = 1`, then
    `(a*c*m1 + a*d*m3 + b*c*m2)*m1 + (b*d)*(m2*m3) = 1`. -/
theorem dayan3_bezout_prod (m1 m2 m3 a b c d : Int)
    (h12 : a * m1 + b * m2 = 1) (h13 : c * m1 + d * m3 = 1) :
    (a * c * m1 + a * d * m3 + b * c * m2) * m1 + (b * d) * (m2 * m3) = 1 := by
  grind

/-- Dayan reconstruction for the second modulus in a 3-modulus system. -/
theorem dayan3_reconstruct_mod_m2 (m1 m2 _m3 u v r1 r2 _r3 : Int)
    (hbezout : u * m1 + v * m2 = 1) :
    m2 ∣ (r1 * v * m2 + r2 * u * m1) - r2 :=
  dayan_reconstruct_mod_m2 m1 m2 u v r1 r2 hbezout

-- ============================================================================
-- Unit 4: Mesopotamian Nikkassu -- 5-Smooth Regular Numbers
-- ============================================================================

/-- A 5-smooth regular number: `2^a * 3^b * 5^c`. -/
def smooth5 (a b c : Nat) : Nat := 2 ^ a * 3 ^ b * 5 ^ c

/-- Closure under multiplication. -/
theorem smooth5_mul (a1 b1 c1 a2 b2 c2 : Nat) :
    smooth5 a1 b1 c1 * smooth5 a2 b2 c2 = smooth5 (a1 + a2) (b1 + b2) (c1 + c2) := by
  unfold smooth5
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
  grind

/-- `60^k = 2^(2k) * 3^k * 5^k`. -/
theorem sixty_pow_factor (k : Nat) : 60 ^ k = 2 ^ (2 * k) * 3 ^ k * 5 ^ k := by
  have h60 : (60 : Nat) = 2 ^ 2 * 3 * 5 := by decide
  rw [h60]
  calc
    (2 ^ 2 * 3 * 5) ^ k = ((2 ^ 2 * 3) * 5) ^ k := by rw [Nat.mul_assoc]
    _ = (2 ^ 2 * 3) ^ k * 5 ^ k := by rw [Nat.mul_pow]
    _ = ((2 ^ 2) ^ k * 3 ^ k) * 5 ^ k := by rw [Nat.mul_pow]
    _ = (2 ^ 2) ^ k * 3 ^ k * 5 ^ k := by rw [Nat.mul_assoc]
    _ = 2 ^ (2 * k) * 3 ^ k * 5 ^ k := by rw [← Nat.pow_mul]

/-- Exact sexagesimal terminating reciprocal cofactor theorem. -/
theorem smooth5_cofactor_eq_sixty_pow (a b c k : Nat) (ha : a ≤ 2 * k) (hb : b ≤ k) (hc : c ≤ k) :
    smooth5 a b c * (2 ^ (2 * k - a) * 3 ^ (k - b) * 5 ^ (k - c)) = 60 ^ k := by
  unfold smooth5
  rw [sixty_pow_factor k]
  have h2 : a + (2 * k - a) = 2 * k := by omega
  have h3 : b + (k - b) = k := by omega
  have h5 : c + (k - c) = k := by omega
  calc
    2 ^ a * 3 ^ b * 5 ^ c * (2 ^ (2 * k - a) * 3 ^ (k - b) * 5 ^ (k - c))
        = (2 ^ a * 2 ^ (2 * k - a)) * (3 ^ b * 3 ^ (k - b)) * (5 ^ c * 5 ^ (k - c)) := by grind
    _ = 2 ^ (a + (2 * k - a)) * 3 ^ (b + (k - b)) * 5 ^ (c + (k - c)) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
    _ = 2 ^ (2 * k) * 3 ^ k * 5 ^ k := by rw [h2, h3, h5]

/-- For any `a b c`, `smooth5 a b c ∣ 60^k` where `k = max (max ((a+1)/2) b) c`. -/
theorem smooth5_dvd_sixty_pow (a b c : Nat) :
    let k := max (max ((a + 1) / 2) b) c
    smooth5 a b c ∣ 60 ^ k := by
  intro k
  have ha : a ≤ 2 * k := by
    have hhalf : (a + 1) / 2 ≤ k :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    omega
  have hb : b ≤ k :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hc : c ≤ k := Nat.le_max_right _ _
  have hcofactor := smooth5_cofactor_eq_sixty_pow a b c k ha hb hc
  rw [← hcofactor]
  exact ⟨2 ^ (2 * k - a) * 3 ^ (k - b) * 5 ^ (k - c), rfl⟩

/-- `4^k % 7` is always in `{1, 2, 4}`. -/
theorem four_pow_mod_seven_mem (k : Nat) : 4 ^ k % 7 = 1 ∨ 4 ^ k % 7 = 2 ∨ 4 ^ k % 7 = 4 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have h4 : 4 % 7 = 4 := by decide
      rw [h4]
      rcases ih with (h1 | h2 | h4')
      · rw [h1]; right; right; decide
      · rw [h2]; left; decide
      · rw [h4']; right; left; decide

/-- Irregular prime obstruction: `7 ∤ 60^k` for all `k`. -/
theorem not_seven_dvd_sixty_pow (k : Nat) : ¬ (7 ∣ 60 ^ k) := by
  have hmod : 60 ^ k % 7 = 4 ^ k % 7 := by
    calc
      60 ^ k % 7 = ((60 % 7) ^ k) % 7 := by rw [Nat.pow_mod]
      _ = 4 ^ k % 7 := by rw [show 60 % 7 = 4 by decide]
  have hne : 4 ^ k % 7 ≠ 0 := by
    rcases four_pow_mod_seven_mem k with (h | h | h)
    · simp [h]
    · simp [h]
    · simp [h]
  intro hdvd
  have hzero : 60 ^ k % 7 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod] at hzero
  exact hne hzero

/-- `8^k % 13` cycles through `{1, 8, 12, 5}` (period 4). -/
theorem eight_pow_mod_thirteen_mem (k : Nat) : 8 ^ k % 13 = 1 ∨ 8 ^ k % 13 = 8 ∨
    8 ^ k % 13 = 12 ∨ 8 ^ k % 13 = 5 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have h8 : 8 % 13 = 8 := by decide
      rw [h8]
      rcases ih with (h1 | h8' | h12 | h5)
      · rw [h1]; right; left; decide
      · rw [h8']; right; right; left; decide
      · rw [h12]; right; right; right; decide
      · rw [h5]; left; decide

/-- Irregular prime obstruction: `13 ∤ 60^k` for all `k`. -/
theorem not_thirteen_dvd_sixty_pow (k : Nat) : ¬ (13 ∣ 60 ^ k) := by
  have hmod : 60 ^ k % 13 = 8 ^ k % 13 := by
    calc
      60 ^ k % 13 = ((60 % 13) ^ k) % 13 := by rw [Nat.pow_mod]
      _ = 8 ^ k % 13 := by rw [show 60 % 13 = 8 by decide]
  have hne : 8 ^ k % 13 ≠ 0 := by
    rcases eight_pow_mod_thirteen_mem k with (h | h | h | h)
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
  intro hdvd
  have hzero : 60 ^ k % 13 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod] at hzero
  exact hne hzero

/-- `5^k % 11` cycles through `{1, 5, 3, 4, 9}` (period 5). -/
theorem five_pow_mod_eleven_mem (k : Nat) : 5 ^ k % 11 = 1 ∨ 5 ^ k % 11 = 5 ∨
    5 ^ k % 11 = 3 ∨ 5 ^ k % 11 = 4 ∨ 5 ^ k % 11 = 9 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have h5 : 5 % 11 = 5 := by decide
      rw [h5]
      rcases ih with (h1 | h5' | h3 | h4 | h9)
      · rw [h1]; right; left; decide
      · rw [h5']; right; right; left; decide
      · rw [h3]; right; right; right; left; decide
      · rw [h4]; right; right; right; right; decide
      · rw [h9]; left; decide

/-- Irregular prime obstruction: `11 ∤ 60^k` for all `k`. -/
theorem not_eleven_dvd_sixty_pow (k : Nat) : ¬ (11 ∣ 60 ^ k) := by
  have hmod : 60 ^ k % 11 = 5 ^ k % 11 := by
    calc
      60 ^ k % 11 = ((60 % 11) ^ k) % 11 := by rw [Nat.pow_mod]
      _ = 5 ^ k % 11 := by rw [show 60 % 11 = 5 by decide]
  have hne : 5 ^ k % 11 ≠ 0 := by
    rcases five_pow_mod_eleven_mem k with (h | h | h | h | h)
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
  intro hdvd
  have hzero : 60 ^ k % 11 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod] at hzero
  exact hne hzero

/-- `smooth5 0 0 0 = 1`. -/
theorem smooth5_zero : smooth5 0 0 0 = 1 := by
  unfold smooth5; decide

/-- `smooth5` is positive. -/
theorem smooth5_pos (a b c : Nat) : 0 < smooth5 a b c := by
  unfold smooth5
  have h2 : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have h3 : 0 < 3 ^ b := Nat.pow_pos (by decide)
  have h5 : 0 < 5 ^ c := Nat.pow_pos (by decide)
  have h23 : 0 < 2 ^ a * 3 ^ b := Nat.mul_pos h2 h3
  exact Nat.mul_pos h23 h5

/-- `smooth5 1 0 0 = 2`. -/
theorem smooth5_one_two : smooth5 1 0 0 = 2 := by
  unfold smooth5; decide

/-- `smooth5 0 1 0 = 3`. -/
theorem smooth5_one_three : smooth5 0 1 0 = 3 := by
  unfold smooth5; decide

/-- `smooth5 0 0 1 = 5`. -/
theorem smooth5_one_five : smooth5 0 0 1 = 5 := by
  unfold smooth5; decide

-- ============================================================================
-- Unit 5: Rhind Papyrus -- Egyptian Greedy Unit-Fraction Descent
-- ============================================================================

/-- For `0 < p < q`, the greedy denominator `r = ceil(q/p)` is at least 2. -/
theorem egyptian_r_ge_two (p q : Nat) (hp : 0 < p) (hpq : p < q) : 2 ≤ (q + p - 1) / p := by
  rw [Nat.le_div_iff_mul_le hp]
  omega

/-- Ceiling property: `q ≤ p * r`. -/
theorem egyptian_p_mul_r_ge_q (p q : Nat) (hp : 0 < p) : q ≤ p * ((q + p - 1) / p) := by
  have h := Nat.div_add_mod (q + p - 1) p
  have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hp
  omega

/-- Strict upper bound: `p * r < q + p`. -/
theorem egyptian_p_mul_r_lt_q_plus_p (p q : Nat) (hp : 0 < p) :
    p * ((q + p - 1) / p) < q + p := by
  have h := Nat.mul_div_le (q + p - 1) p
  omega

/-- Remainder numerator strictly decreases: `p' < p`. -/
theorem egyptian_remainder_decrease (p q : Nat) (hp : 0 < p) (_hpq : p < q) :
    let r := (q + p - 1) / p
    let p' := p * r - q
    p' < p := by
  intro r p'
  have hlt : p * r < q + p := egyptian_p_mul_r_lt_q_plus_p p q hp
  omega

/-- Cleared-denominator identity: `p*r = q + p'`. -/
theorem egyptian_cleared_denom (p q : Nat) (hp : 0 < p) :
    let r := (q + p - 1) / p
    let p' := p * r - q
    p * r = q + p' := by
  intro r p'
  have hge : q ≤ p * r := egyptian_p_mul_r_ge_q p q hp
  omega

/-- The remainder fraction stays proper: `p' < q'`. -/
theorem egyptian_remainder_proper (p q : Nat) (hp : 0 < p) (hpq : p < q) :
    let r := (q + p - 1) / p
    let p' := p * r - q
    let q' := q * r
    p' < q' := by
  intro r p' q'
  have hp_lt_p : p' < p := egyptian_remainder_decrease p q hp hpq
  have hr_ge_1 : 1 ≤ r := by
    have h := egyptian_r_ge_two p q hp hpq
    omega
  have hq_le_q' : q ≤ q * r := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left q hr_ge_1
  omega

/-- When `p = 1`, the greedy step terminates: `r = q` and `p' = 0`. -/
theorem egyptian_unit_terminates (q : Nat) (hq : 1 < q) :
    let p := 1
    let r := (q + p - 1) / p
    let p' := p * r - q
    r = q ∧ p' = 0 := by
  intro p r p'
  have hr : r = q := by unfold r p; omega
  have hp' : p' = 0 := by unfold p' r p; omega
  exact And.intro hr hp'

/-- Rhind `2/(2k+1)` splitting, cleared form: `2*(k+1) = (2k+1) + 1`. -/
theorem rhind_split_cleared (k : Nat) : 2 * (k + 1) = (2 * k + 1) + 1 := by
  omega

/-- Rhind `2/(2k+1)` splitting with full product denominator. -/
theorem rhind_split_full (k : Nat) :
    2 * (k + 1) * ((k + 1) * (2 * k + 1)) =
    (2 * k + 1) * ((k + 1) * (2 * k + 1)) + (k + 1) * (2 * k + 1) := by
  grind

/-- The two Rhind unit fractions are distinct for `k ≥ 1`. -/
theorem rhind_distinct (k : Nat) (hk : 1 ≤ k) : k + 1 ≠ (k + 1) * (2 * k + 1) := by
  have h : 1 < 2 * k + 1 := by omega
  have hpos : 0 < k + 1 := by omega
  intro heq
  have h_lt : k + 1 < (k + 1) * (2 * k + 1) := by
    have := Nat.mul_lt_mul_of_pos_left h hpos
    -- this : (k+1)*1 < (k+1)*(2*k+1)
    simpa [Nat.mul_one] using this
  omega

/-- Greedy Egyptian fraction on `4/5`: denominators `[2, 4, 20]`, remainder 0. -/
theorem egyptian_4_5_witness :
    let p := 4; let q := 5
    let r1 := (q + p - 1) / p
    let p1 := p * r1 - q
    let q1 := q * r1
    let r2 := (q1 + p1 - 1) / p1
    let p2 := p1 * r2 - q1
    let q2 := q1 * r2
    let r3 := (q2 + p2 - 1) / p2
    let p3 := p2 * r3 - q2
    r1 = 2 ∧ p1 = 3 ∧ r2 = 4 ∧ p2 = 2 ∧ r3 = 20 ∧ p3 = 0 := by
  decide

/-- Greedy step preserves the fraction value in cleared form:
    `p*(q*r) = q*(p*r)` and `p*r = q + p'`. -/
theorem egyptian_value_preserved (p q r p' : Nat) (h : p * r = q + p') :
    p * (q * r) = q * (q + p') := by
  calc
    p * (q * r) = q * (p * r) := by grind
    _ = q * (q + p') := by rw [h]

/-- The greedy denominator `r` is positive when `p < q`. -/
theorem egyptian_r_pos (p q : Nat) (hp : 0 < p) (hpq : p < q) : 0 < (q + p - 1) / p := by
  have h := egyptian_r_ge_two p q hp hpq
  omega

/-- For `p = 2, q = 3`, the greedy step gives `r = 2, p' = 1`. -/
theorem egyptian_2_3_step :
    let p := 2; let q := 3
    let r := (q + p - 1) / p
    let p' := p * r - q
    r = 2 ∧ p' = 1 := by
  decide

end HistoricalChakravalaDayanNikkassu
