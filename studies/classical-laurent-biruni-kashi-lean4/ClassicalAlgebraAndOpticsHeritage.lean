/-
Pure-Init Lean 4.36.0 Classical Mathematical Heritage Formalization
(Foundation-0/bayt-al-hikma).

Zero external imports (0 Mathlib, 0 Std), zero `sorry`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, zero `omega`, zero `simp`, zero `dsimp`,
zero `ac_rfl`, zero `Classical.choice` / `propext` / `Quot.sound`.

Contains 18 universally quantified and witness-checked classical heritage theorems:
  Section 1 (6 theorems — Summation & Laurent Ring Algebra):
    1. `al_karaji_sum_cubes_eq_sum_sq` (Al-Karaji)
    2. `al_karaji_sum_cubes_cleared_universal` (Al-Karaji)
    3. `al_samawal_laurent_monomial_index_law` (Al-Samaw'al, al-Bahir)
    4. `al_samawal_laurent_table_mul_exact` (Al-Samaw'al, al-Bahir)
    5. `ibn_al_haytham_cube_to_fourth_identity` (Ibn al-Haytham, discrete summation by parts)
    6. `ibn_al_haytham_sum_fourth_powers_universal` (Ibn al-Haytham, denom = 30)
  Section 2 (3 theorems — Stereographic S^2 Projection & Diagonal Obstruction):
    7. `biruni_asturlab_stereographic_sphere_invariant` (Al-Biruni, Isti'ab & Tahdid)
    8. `biruni_stereographic_circle_line_and_rim_blowup` (Al-Biruni, circle/line pullback)
    9. `biruni_ibn_sina_flat_diagonal_2_to_1_obstruction` (Al-Biruni vs Ibn Sina 2-adic descent)
  Section 3 (3 theorems — Girih Ring, Rational Chords & Tusi Couple):
   10. `heritage_girih_half_zphi_closure_and_v120_bridge` (Girih (1/2)Z[phi] Chebyshev closure)
   11. `heritage_kashi_rational_chord_and_cubic_contraction` (Al-Kashi chord identity & 1/225, 1/625)
   12. `heritage_tusi_couple_sum_difference_and_isoclinic_bridge` (Al-Tusi couple & isoclinic split)
  Section 4 (3 theorems — Al-Jabr Group Completion & Base-60 Positional Carry):
   13. `khwarizmi_al_jabr_muqabala_group_completion_iff` (Al-Khwarizmi group completion)
   14. `kashi_sexagesimal_positional_carry_exact` (Al-Kashi base-60 normalization)
   15. `kashi_fixed_radix_truncation_remainder_wall` (Al-Kashi fixed-radix remainder wall)
  Section 5 (3 theorems — Ruffini Division, Z[sqrt(2)] Cubic Polish & Pyramidal Back-Sub):
   16. `samawal_poly_table_algebra_and_ruffini_division` (Al-Samaw'al polynomial table & Ruffini)
   17. `kashi_horner_table_and_cubic_polish_contraction` (Al-Kashi Horner & Z[sqrt(2)] polish)
   18. `samawal_pyramidal_sum_and_triangular_backsub_unique` (Al-Samaw'al pyramidal sum & back-sub)
-/

namespace ClassicalAlgebraAndOpticsHeritage

-- ===========================================================================
-- Cross-Bound Heritage Constants
-- ===========================================================================

def expectedTheoremCount : Nat := 18
def ibnHaythamScaleDenom : Nat := 30
def biruniTokens : Nat := 15907
def kashiSexagesimalR : Nat := 60
def kashiBoundB : Nat := 2
def kashiContractionDen : Nat := 225
def kashiSexaBase : Nat := 60
def kashiSin1Digits : List Nat := [1, 2, 49, 43, 11, 14]
def kashiSin1ScaledNum : Nat := 814259474

-- ===========================================================================
-- Section 0: Pure-Init Nat, Int Ring/Order & Polynomial Reflection Helpers
-- ===========================================================================

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem nat_add_right_comm (a b c : Nat) : (a + b) + c = (a + c) + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem nat_add_4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, nat_add_left_comm b c d, ← Nat.add_assoc]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih, Nat.add_assoc (a * k) (b * k) (a + b), nat_add_left_comm (b * k) a b, ← Nat.add_assoc (a * k) a (b * k + b)]

private theorem nat_add_right_cancel {n m k : Nat} (h : n + m = k + m) : n = k := by
  induction m with
  | zero => exact h
  | succ r ih => exact ih (Nat.succ.inj h)

private theorem nat_beq_refl (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    rename_i m _
    refine ⟨k + 1, ?_⟩
    change m + 1 = a + (k + 1)
    rw [hk, Nat.add_assoc]

private theorem nat_succ_add (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ k ih => change ((a + 1) + k) + 1 = ((a + k) + 1) + 1; rw [ih]

private theorem nat_add_sub_cancel_left (b k : Nat) : (b + k) - b = k := by
  induction b with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [nat_succ_add, Nat.succ_sub_succ]
    exact ih

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  rw [nat_add_sub_cancel_left, Nat.add_comm]

private theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk, nat_succ_add, Nat.add_assoc, nat_add_sub_cancel_left]
  exact Nat.zero_lt_succ k

private theorem nat_sub_add_right (a b c : Nat) : (a + c) - (b + c) = a - b := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (b + k + 1) = a - b
    rw [Nat.succ_sub_succ, ih]

private theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => change ys.length = 0 + ys.length; rw [Nat.zero_add]
  | cons _ xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

private theorem list_length_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => change (xs.map f).length + 1 = xs.length + 1; rw [ih]

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

private theorem nat_mul_right_comm (a b c : Nat) : (a * b) * c = (a * c) * b := by
  rw [nat_mul_assoc, Nat.mul_comm b c, ← nat_mul_assoc]

private theorem nat_mul_4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc, nat_mul_left_comm b c d, ← nat_mul_assoc]

-- Zero-axiom pure-Init Int ring algebra (via Nat pair canonicalization)
def ofPair (a b : Nat) : Int := Int.subNatNat a b

private theorem ofPair_zero_right (a : Nat) : ofPair a 0 = Int.ofNat a := by
  change Int.subNatNat a 0 = Int.ofNat a
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem ofPair_zero_left (b : Nat) : ofPair 0 (b + 1) = Int.negSucc b := rfl

private theorem ofPair_add_left (a b c : Nat) : ofPair (a + c) (b + c) = ofPair a b := by
  change Int.subNatNat (a + c) (b + c) = Int.subNatNat a b
  unfold Int.subNatNat
  rw [nat_sub_add_right a b c, nat_sub_add_right b a c]

private theorem ofPair_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ofPair a b = ofPair c d := by
  have h1 : ofPair a b = ofPair (a + c) (b + c) := (ofPair_add_left a b c).symm
  have h2 : ofPair c d = ofPair (c + a) (d + a) := (ofPair_add_left c d a).symm
  have h3 : a + c = c + a := Nat.add_comm a c
  have h4 : b + c = d + a := by rw [Nat.add_comm b c, ← h, Nat.add_comm a d]
  rw [h1, h2, h3, h4]

private def toPair : Int → Nat × Nat
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

private theorem ofPair_toPair (x : Int) : ofPair (toPair x).1 (toPair x).2 = x := by
  cases x with
  | ofNat n => exact ofPair_zero_right n
  | negSucc _ => rfl

private theorem ofPair_canonical (a b : Nat) :
    (∃ k : Nat, a = b + k ∧ ofPair a b = Int.ofNat k) ∨
    (∃ k : Nat, b = a + (k + 1) ∧ ofPair a b = Int.negSucc k) := by
  rcases Nat.le_total b a with hba | hab
  · rcases nat_exists_add_of_le hba with ⟨k, hk⟩
    refine Or.inl ⟨k, hk, ?_⟩
    rw [← ofPair_zero_right k]
    exact ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_comm])
  · rcases nat_exists_add_of_le hab with ⟨k, hk⟩
    cases k with
    | zero =>
      refine Or.inl ⟨0, ?_, ?_⟩
      · rw [hk, Nat.add_zero]
      · rw [← ofPair_zero_right 0]
        exact ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_zero, Nat.zero_add])
    | succ m =>
      refine Or.inr ⟨m, hk, ?_⟩
      rw [← ofPair_zero_left m]
      exact ofPair_eq_of_cross (by rw [Nat.zero_add, hk])

private theorem ofPair_neg (a b : Nat) : -(ofPair a b) = ofPair b a := by
  rcases ofPair_canonical a b with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
  · rw [heq]
    have hr : ofPair b a = ofPair 0 k := ofPair_eq_of_cross (by rw [Nat.zero_add, hk, Nat.add_comm])
    rw [hr]
    cases k <;> rfl
  · rw [heq]
    have hr : ofPair b a = ofPair (k + 1) 0 := ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_comm])
    rw [hr, ofPair_zero_right]
    rfl

private theorem ofPair_add_canon_ofNat (k1 k2 : Nat) :
    ofPair k1 0 + ofPair k2 0 = ofPair (k1 + k2) 0 := by
  rw [ofPair_zero_right, ofPair_zero_right, ofPair_zero_right]; rfl

private theorem ofPair_add_canon_negSucc (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair 0 (k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1)) := by
  rw [ofPair_zero_left, ofPair_zero_left]
  change Int.negSucc (k1 + k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1))
  rw [← ofPair_zero_left (k1 + k2 + 1)]
  apply ofPair_eq_of_cross
  rw [Nat.zero_add, Nat.zero_add, Nat.add_assoc k1 1 (k2 + 1), nat_add_left_comm 1 k2 1, Nat.add_assoc, Nat.add_assoc]

private theorem ofPair_add_canon_mixed (k1 k2 : Nat) :
    ofPair k1 0 + ofPair 0 (k2 + 1) = ofPair k1 (k2 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

private theorem ofPair_add_canon_mixed2 (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair k2 0 = ofPair k2 (k1 + 1) := by
  rw [ofPair_zero_left, ofPair_zero_right]; rfl

private theorem ofPair_add (a b c d : Nat) : ofPair a b + ofPair c d = ofPair (a + c) (b + d) := by
  rcases ofPair_canonical a b with ⟨k1, hk1, heq1⟩ | ⟨k1, hk1, heq1⟩ <;>
  rcases ofPair_canonical c d with ⟨k2, hk2, heq2⟩ | ⟨k2, hk2, heq2⟩
  · have hr : ofPair (a + c) (b + d) = ofPair (k1 + k2) 0 := ofPair_eq_of_cross (by
      rw [Nat.add_zero, hk1, hk2, nat_add_4, Nat.add_comm (b + d) (k1 + k2)])
    rw [heq1, heq2, ← ofPair_zero_right k1, ← ofPair_zero_right k2, ofPair_add_canon_ofNat, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair k1 (k2 + 1) := ofPair_eq_of_cross (by
      rw [hk1, hk2, Nat.add_assoc b k1 c, nat_add_left_comm b k1 c,
          Nat.add_assoc k1 (b + c) (k2 + 1), Nat.add_assoc b c (k2 + 1)])
    rw [heq1, heq2, ← ofPair_zero_right k1, ← ofPair_zero_left k2, ofPair_add_canon_mixed, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair k2 (k1 + 1) := ofPair_eq_of_cross (by
      rw [hk1, hk2]
      calc
        (a + (d + k2)) + (k1 + 1) = ((a + d) + k2) + (k1 + 1) := by rw [Nat.add_assoc a d k2]
        _ = (a + d) + (k2 + (k1 + 1)) := Nat.add_assoc (a + d) k2 (k1 + 1)
        _ = (a + d) + ((k1 + 1) + k2) := by rw [Nat.add_comm k2 (k1 + 1)]
        _ = ((a + d) + (k1 + 1)) + k2 := (Nat.add_assoc (a + d) (k1 + 1) k2).symm
        _ = k2 + ((a + d) + (k1 + 1)) := Nat.add_comm _ k2
        _ = k2 + (a + (d + (k1 + 1))) := by rw [Nat.add_assoc a d (k1 + 1)]
        _ = k2 + (a + ((k1 + 1) + d)) := by rw [Nat.add_comm d (k1 + 1)]
        _ = k2 + ((a + (k1 + 1)) + d) := by rw [Nat.add_assoc a (k1 + 1) d])
    rw [heq1, heq2, ← ofPair_zero_left k1, ← ofPair_zero_right k2, ofPair_add_canon_mixed2, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair 0 (k1 + 1 + (k2 + 1)) := ofPair_eq_of_cross (by
      rw [Nat.zero_add, hk1, hk2, nat_add_4])
    rw [heq1, heq2, ← ofPair_zero_left k1, ← ofPair_zero_left k2, ofPair_add_canon_negSucc, hr]

private theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_add, Nat.add_comm, Nat.add_comm (toPair x).2]

private theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ← ofPair_toPair z]
  rw [ofPair_add, ofPair_add, ofPair_add, ofPair_add, Nat.add_assoc, Nat.add_assoc]

private theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]

private theorem int_add_right_comm (a b c : Int) : (a + b) + c = (a + c) + b := by
  rw [int_add_assoc, int_add_comm b c, ← int_add_assoc]

private theorem int_add_4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, int_add_left_comm b c d, ← int_add_assoc]

private theorem int_zero_add (x : Int) : (0 : Int) + x = x := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, hz, ofPair_add, Nat.zero_add, Nat.zero_add]

private theorem int_add_zero (x : Int) : x + (0 : Int) = x := by
  rw [int_add_comm, int_zero_add]

private theorem int_add_left_neg (x : Int) : -x + x = (0 : Int) := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, ofPair_neg, ofPair_add, hz]
  apply ofPair_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

private theorem int_add_right_neg (x : Int) : x + -x = (0 : Int) := by
  rw [int_add_comm, int_add_left_neg]

private theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_neg, ofPair_neg, ofPair_neg, ofPair_add]

private theorem int_negOfNat_eq (n : Nat) : Int.negOfNat n = ofPair 0 n := by
  cases n <;> rfl

private theorem int_neg_ofNat (n : Nat) : -(Int.ofNat n) = ofPair 0 n := by
  rw [← ofPair_zero_right n, ofPair_neg]

private theorem int_zero_mul (x : Int) : (0 : Int) * x = (0 : Int) := by
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

private theorem int_neg_zero : -(0 : Int) = (0 : Int) := rfl

private theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero =>
      have hz : -(Int.ofNat 0) = Int.ofNat 0 := rfl
      rw [hz]
      change (0 : Int) * y = -((0 : Int) * y)
      rw [int_zero_mul, int_neg_zero]
    | succ a' =>
      cases y with
      | ofNat b =>
        change Int.negOfNat ((a' + 1) * b) = -(Int.ofNat ((a' + 1) * b))
        rw [int_negOfNat_eq, int_neg_ofNat]
      | negSucc b =>
        change Int.ofNat ((a' + 1) * (b + 1)) = -(Int.negOfNat ((a' + 1) * (b + 1)))
        rw [int_negOfNat_eq, ofPair_neg, ofPair_zero_right]
  | negSucc a =>
    cases y with
    | ofNat b =>
      change Int.ofNat ((a + 1) * b) = -(Int.negOfNat ((a + 1) * b))
      rw [int_negOfNat_eq, ofPair_neg, ofPair_zero_right]
    | negSucc b =>
      change Int.negOfNat ((a + 1) * (b + 1)) = -(Int.ofNat ((a + 1) * (b + 1)))
      rw [int_negOfNat_eq, int_neg_ofNat]

private theorem int_mul_comm (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]

private theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

private theorem int_one_mul (x : Int) : (1 : Int) * x = x := by
  cases x with
  | ofNat n => change Int.ofNat (1 * n) = Int.ofNat n; rw [Nat.one_mul]
  | negSucc n => change Int.negOfNat (1 * (n + 1)) = Int.negSucc n; rw [Nat.one_mul]; rfl

private theorem int_mul_one (x : Int) : x * (1 : Int) = x := by
  rw [int_mul_comm, int_one_mul]

private theorem int_ofNat_succ_mul (k : Nat) (x : Int) :
    Int.ofNat (k + 1) * x = Int.ofNat k * x + x := by
  cases x with
  | ofNat b =>
    change Int.ofNat ((k + 1) * b) = Int.ofNat (k * b) + Int.ofNat b
    rw [nat_add_mul, Nat.one_mul]; rfl
  | negSucc b =>
    change Int.negOfNat ((k + 1) * (b + 1)) = Int.negOfNat (k * (b + 1)) + Int.negSucc b
    rw [int_negOfNat_eq, int_negOfNat_eq, ← ofPair_zero_left b, ofPair_add, Nat.zero_add]
    rw [nat_add_mul, Nat.one_mul]

private theorem int_ofNat_mul_add (k : Nat) (y z : Int) :
    Int.ofNat k * (y + z) = Int.ofNat k * y + Int.ofNat k * z := by
  induction k with
  | zero =>
    change (0 : Int) * (y + z) = (0 : Int) * y + (0 : Int) * z
    rw [int_zero_mul, int_zero_mul, int_zero_mul, int_zero_add]
  | succ k ih =>
    rw [int_ofNat_succ_mul, ih, int_ofNat_succ_mul, int_ofNat_succ_mul]
    rw [int_add_assoc, int_add_assoc]
    apply congrArg (Int.ofNat k * y + ·)
    rw [← int_add_assoc y (Int.ofNat k * z) z, int_add_comm y (Int.ofNat k * z), int_add_assoc]

private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat k => exact int_ofNat_mul_add k y z
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, int_neg_mul, int_neg_mul, int_neg_mul, int_ofNat_mul_add, int_neg_add]

private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

private theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  cases x with
  | ofNat k =>
    induction k with
    | zero =>
      change ((0 : Int) * y) * z = (0 : Int) * (y * z)
      rw [int_zero_mul, int_zero_mul, int_zero_mul]
    | succ k ih =>
      rw [int_ofNat_succ_mul, int_add_mul, ih, int_ofNat_succ_mul]
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, int_neg_mul, int_neg_mul, int_neg_mul]
    have ih : (Int.ofNat (k + 1) * y) * z = Int.ofNat (k + 1) * (y * z) := by
      clear hneg
      induction (k + 1) with
      | zero =>
        change ((0 : Int) * y) * z = (0 : Int) * (y * z)
        rw [int_zero_mul, int_zero_mul, int_zero_mul]
      | succ m ihm =>
        rw [int_ofNat_succ_mul, int_add_mul, ihm, int_ofNat_succ_mul]
    rw [ih]

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← int_mul_assoc, int_mul_comm a b, int_mul_assoc]

private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [int_mul_assoc, int_mul_comm b c, ← int_mul_assoc]

private theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := by
  cases x <;> cases y <;> rfl

private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_right_neg]

private theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [int_sub_add_cancel, int_zero_add] at h1
  exact h1

private theorem int_eq_sub_of_add_eq {a b c : Int} (h : a + b = c) : a = c - b := by
  rw [← h, int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]

private theorem int_eq_add_of_sub_eq {a b c : Int} (h : a - b = c) : a = c + b := by
  rw [← h, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem nat_sub_add_cancel_add {a b c d : Nat}
    (h1 : a < b) (h2 : c < d) (heq : b - a = d - c) : b + c = d + a := by
  have h1' : (b - a) + a = b := nat_sub_add_cancel (Nat.le_of_lt h1)
  have h2' : (d - c) + c = d := nat_sub_add_cancel (Nat.le_of_lt h2)
  calc
    b + c = ((b - a) + a) + c := by rw [h1']
    _ = ((d - c) + a) + c := by rw [heq]
    _ = ((d - c) + c) + a := by rw [Nat.add_assoc, Nat.add_comm a c, ← Nat.add_assoc]
    _ = d + a := by rw [h2']

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [← ofPair_toPair x, ofPair_neg, ofPair_neg]

private theorem int_mul_zero (x : Int) : x * (0 : Int) = (0 : Int) := by
  rw [int_mul_comm, int_zero_mul]

private theorem nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk, nat_add_sub_cancel_left]

private theorem nat_le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases nat_exists_add_of_le hab with ⟨k1, rfl⟩
  rcases nat_exists_add_of_le hbc with ⟨k2, rfl⟩
  rw [Nat.add_assoc]
  exact Nat.le_add_right a (k1 + k2)

private theorem nat_not_succ_le_self (k : Nat) : ¬ (k + 1 ≤ k) := by
  induction k with
  | zero =>
    intro h
    exact Nat.not_lt_zero 0 h
  | succ k ih =>
    intro h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases nat_exists_add_of_le ha with ⟨ka, hka⟩
  rcases nat_exists_add_of_le hb with ⟨kb, hkb⟩
  have ha' : a = ka + 1 := by rw [hka, Nat.add_comm]
  have hb' : b = kb + 1 := by rw [hkb, Nat.add_comm]
  rw [ha', hb', Nat.mul_add, Nat.mul_one]
  exact Nat.zero_lt_succ _

private theorem nat_lt_of_not_le {a b : Nat} (h : ¬ (b ≤ a)) : a < b := by
  rcases Nat.le_total b a with hba | hab
  · exact absurd hba h
  · cases hab with
    | refl => exact absurd (Nat.le_refl a) h
    | step hle => exact Nat.succ_le_succ hle

private theorem nat_sub_lt_of_pos_le {a b : Nat} (hb : 0 < b) (hba : b ≤ a) : a - b < a := by
  rcases nat_exists_add_of_le hba with ⟨k, hk⟩
  rcases nat_exists_add_of_le hb with ⟨kb, hkb⟩
  have hb1 : b = kb + 1 := by rw [hkb, Nat.add_comm]
  rw [hk, nat_add_sub_cancel_left, hb1]
  change k + 1 ≤ (kb + 1) + k
  rw [Nat.add_comm (kb + 1) k, ← Nat.add_assoc]
  exact Nat.succ_le_succ (Nat.le_add_right k kb)

private theorem ofPair_cross_of_eq {a b c d : Nat} (h : ofPair a b = ofPair c d) : a + d = c + b := by
  rcases ofPair_canonical a b with ⟨k1, hk1, heq1⟩ | ⟨k1, hk1, heq1⟩ <;>
  rcases ofPair_canonical c d with ⟨k2, hk2, heq2⟩ | ⟨k2, hk2, heq2⟩
  · rw [heq1, heq2] at h
    have hk : k1 = k2 := Int.ofNat.inj h
    rw [hk1, hk2, hk, Nat.add_comm b k2, Nat.add_assoc k2 b d, Nat.add_comm b d, ← Nat.add_assoc k2 d b, Nat.add_comm k2 d]
  · rw [heq1, heq2] at h
    exact Int.noConfusion h
  · rw [heq1, heq2] at h
    exact Int.noConfusion h
  · rw [heq1, heq2] at h
    have hk : k1 = k2 := Int.negSucc.inj h
    rw [hk1, hk2, hk]
    exact nat_add_left_comm a c (k2 + 1)

def intBeq (a b : Int) : Bool :=
  match a with
  | Int.ofNat m =>
    match b with
    | Int.ofNat n => m == n
    | Int.negSucc _ => false
  | Int.negSucc m =>
    match b with
    | Int.ofNat _ => false
    | Int.negSucc n => m == n

private theorem intBeq_refl (a : Int) : intBeq a a = true := by
  cases a with
  | ofNat m => exact nat_beq_refl m
  | negSucc m => exact nat_beq_refl m

private theorem int_eq_of_intBeq_true {a b : Int} (h : intBeq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (m == n) = true at h
      rw [Nat.eq_of_beq_eq_true h]
    | negSucc n =>
      change false = true at h
      exact Bool.noConfusion h
  | negSucc m =>
    cases b with
    | ofNat n =>
      change false = true at h
      exact Bool.noConfusion h
    | negSucc n =>
      change (m == n) = true at h
      rw [Nat.eq_of_beq_eq_true h]

private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_sub_zero (x : Int) : x - 0 = x := by
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

private theorem int_zero_sub (x : Int) : 0 - x = -x := by
  rw [int_sub_eq_add_neg, int_zero_add]

private theorem int_sub_sub_add (a b c : Int) : (c - b) + (b - a) = c - a := by
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc, ← int_add_assoc (-b) b (-a),
      int_add_left_neg, int_zero_add, ← int_sub_eq_add_neg]

private theorem int_le_of_sub_ofNat {a b : Int} {k : Nat} (h : b - a = Int.ofNat k) : a ≤ b := by
  change (b - a).NonNeg
  rw [h]
  exact Int.NonNeg.mk k

private theorem int_le_elim {a b : Int} (h : a ≤ b) : ∃ k : Nat, b - a = Int.ofNat k := by
  have hnn : (b - a).NonNeg := h
  match heq : b - a with
  | Int.ofNat k => exact ⟨k, rfl⟩
  | Int.negSucc _ => rw [heq] at hnn; cases hnn

private theorem int_lt_of_sub_succ {a b : Int} {k : Nat} (h : b - a = Int.ofNat (k + 1)) : a < b := by
  change a + 1 ≤ b
  apply int_le_of_sub_ofNat (k := k)
  have h1 : b - (a + 1) = (b - a) - 1 := by
    rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, ← int_sub_eq_add_neg, ← int_sub_eq_add_neg]
  rw [h1, h]
  have hsub1 : Int.ofNat (k + 1) - (1 : Int) = Int.ofNat k := by
    have hn1 : (-1 : Int) = ofPair 0 1 := rfl
    rw [int_sub_eq_add_neg, ← ofPair_zero_right (k + 1), hn1, ofPair_add, Nat.add_zero]
    rw [← ofPair_zero_right k]
    exact ofPair_eq_of_cross (by rw [Nat.add_zero, Nat.add_comm k 1])
  exact hsub1

private theorem int_lt_elim {a b : Int} (h : a < b) : ∃ k : Nat, b - a = Int.ofNat (k + 1) := by
  have hle : a + 1 ≤ b := h
  rcases int_le_elim hle with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : b - a = (b - (a + 1)) + 1 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc, int_add_assoc]
    apply congrArg (b + ·)
    rw [int_add_left_neg 1, int_add_zero]
  rw [h1, hk]
  rfl

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases int_lt_elim ha with ⟨k1, hk1⟩
  rcases int_lt_elim hb with ⟨k2, hk2⟩
  have hae : a = Int.ofNat (k1 + 1) := by
    have t : a - 0 = a := by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
    rw [t] at hk1; exact hk1
  have hbe : b = Int.ofNat (k2 + 1) := by
    have t : b - 0 = b := by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
    rw [t] at hk2; exact hk2
  rw [hae, hbe]
  change (0 : Int) < Int.ofNat ((k1 + 1) * (k2 + 1))
  have hp : 0 < (k1 + 1) * (k2 + 1) := nat_mul_pos (Nat.zero_lt_succ k1) (Nat.zero_lt_succ k2)
  cases hprod : (k1 + 1) * (k2 + 1) with
  | zero => rw [hprod] at hp; cases hp
  | succ m =>
    apply int_lt_of_sub_succ (k := m)
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    apply int_le_of_sub_ofNat (k := n * n)
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl
  | negSucc n =>
    apply int_le_of_sub_ofNat (k := (n + 1) * (n + 1))
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl

private theorem int_add_lt_of_lt_of_le {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  rcases int_lt_elim h1 with ⟨k1, hk1⟩
  rcases int_le_elim h2 with ⟨k2, hk2⟩
  apply int_lt_of_sub_succ (k := k1 + k2)
  have he : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_neg_add, int_add_assoc, int_add_left_comm d (-a) (-c),
        ← int_add_assoc, ← int_sub_eq_add_neg, ← int_sub_eq_add_neg]
  rw [he, hk1, hk2]
  change Int.ofNat ((k1 + 1) + k2) = Int.ofNat ((k1 + k2) + 1)
  rw [nat_succ_add]

private theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  rcases int_lt_elim h with ⟨k, hk⟩
  apply int_lt_of_sub_succ (k := k)
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk
  exact hk

private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  rcases int_lt_elim h with ⟨k, hk⟩
  apply int_lt_of_sub_succ (k := k)
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero, hk]

private theorem int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c := by
  rcases int_lt_elim hab with ⟨k1, hk1⟩
  rcases int_lt_elim hbc with ⟨k2, hk2⟩
  apply int_lt_of_sub_succ (k := k2 + (k1 + 1))
  rw [← int_sub_sub_add a b c, hk2, hk1]
  change Int.ofNat ((k2 + 1) + (k1 + 1)) = Int.ofNat ((k2 + (k1 + 1)) + 1)
  rw [nat_succ_add]

inductive PExpr : Type where
  | var : Nat → PExpr
  | lit : Int → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

private def peval (env : Nat → Int) : PExpr → Int
  | .var i => env i
  | .lit c => c
  | .add a b => peval env a + peval env b
  | .sub a b => peval env a - peval env b
  | .neg a => -(peval env a)
  | .mul a b => peval env a * peval env b

private def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | x + 1, y + 1 => natCmp x y

private def listNatCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => listNatCmp xs ys

private theorem nat_eq_of_cmp_eq {x y : Nat} (h : natCmp x y = .eq) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ => cases h
  | succ x ih =>
    cases y with
    | zero => cases h
    | succ y => exact congrArg Nat.succ (ih h)

private theorem listNat_eq_of_cmp_eq {xs ys : List Nat} (h : listNatCmp xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      unfold listNatCmp at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq =>
        rw [hc] at h
        rw [nat_eq_of_cmp_eq hc, ih h]

private def natInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match natCmp x y with
    | .gt => y :: natInsert x ys
    | .lt => x :: y :: ys
    | .eq => x :: y :: ys

private def natMerge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => natInsert x (natMerge xs ys)

private def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | x :: xs => env x * evalMono env xs

private theorem evalMono_insert (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMono env (natInsert x ys) = env x * evalMono env ys := by
  induction ys with
  | nil =>
    change env x * 1 = env x * 1
    rfl
  | cons y ys ih =>
    unfold natInsert
    cases natCmp x y with
    | lt => rfl
    | eq => rfl
    | gt =>
      change env y * evalMono env (natInsert x ys) = env x * (env y * evalMono env ys)
      rw [ih, int_mul_left_comm]

private theorem evalMono_merge (env : Nat → Int) (xs ys : List Nat) :
    evalMono env (natMerge xs ys) = evalMono env xs * evalMono env ys := by
  induction xs with
  | nil =>
    change evalMono env ys = 1 * evalMono env ys
    rw [int_one_mul]
  | cons x xs ih =>
    change evalMono env (natInsert x (natMerge xs ys)) = (env x * evalMono env xs) * evalMono env ys
    rw [evalMono_insert, ih, int_mul_assoc]

private def pevalNorm (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * evalMono env m + pevalNorm env rest

private def pinsertNonZero (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
  match p with
  | [] => [(m, c)]
  | (m', c') :: rest =>
    match listNatCmp m m' with
    | .lt => (m, c) :: (m', c') :: rest
    | .eq =>
      match c + c' with
      | Int.ofNat 0 => rest
      | Int.ofNat (k + 1) => (m, Int.ofNat (k + 1)) :: rest
      | Int.negSucc k => (m, Int.negSucc k) :: rest
    | .gt => (m', c') :: pinsertNonZero m c rest

private def pinsertTerm (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
  match c with
  | Int.ofNat 0 => p
  | Int.ofNat (k + 1) => pinsertNonZero m (Int.ofNat (k + 1)) p
  | Int.negSucc k => pinsertNonZero m (Int.negSucc k) p

private theorem pevalNorm_pinsertNonZero (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pinsertNonZero m c p) = c * evalMono env m + pevalNorm env p := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    change pevalNorm env
        (match listNatCmp m m' with
        | .lt => (m, c) :: (m', c') :: rest
        | .eq =>
          match c + c' with
          | Int.ofNat 0 => rest
          | Int.ofNat (k + 1) => (m, Int.ofNat (k + 1)) :: rest
          | Int.negSucc k => (m, Int.negSucc k) :: rest
        | .gt => (m', c') :: pinsertNonZero m c rest) =
        c * evalMono env m + (c' * evalMono env m' + pevalNorm env rest)
    cases hc : listNatCmp m m' with
    | lt => rfl
    | gt =>
      change c' * evalMono env m' + pevalNorm env (pinsertNonZero m c rest) =
          c * evalMono env m + (c' * evalMono env m' + pevalNorm env rest)
      rw [ih, int_add_left_comm]
    | eq =>
      have hm : m = m' := listNat_eq_of_cmp_eq hc
      rw [← hm]
      cases hs : c + c' with
      | ofNat s =>
        cases s with
        | zero =>
          change pevalNorm env rest = c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
          rw [← int_add_assoc, ← int_add_mul, hs]
          change pevalNorm env rest = (0 : Int) * evalMono env m + pevalNorm env rest
          rw [int_zero_mul, int_zero_add]
        | succ r =>
          change Int.ofNat (r + 1) * evalMono env m + pevalNorm env rest =
              c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
          rw [← int_add_assoc, ← int_add_mul, hs]
      | negSucc r =>
        change Int.negSucc r * evalMono env m + pevalNorm env rest =
            c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
        rw [← int_add_assoc, ← int_add_mul, hs]

private theorem pevalNorm_pinsertTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pinsertTerm m c p) = c * evalMono env m + pevalNorm env p := by
  cases c with
  | ofNat n =>
    cases n with
    | zero =>
      change pevalNorm env p = (0 : Int) * evalMono env m + pevalNorm env p
      rw [int_zero_mul, int_zero_add]
    | succ k => exact pevalNorm_pinsertNonZero env m (Int.ofNat (k + 1)) p
  | negSucc k => exact pevalNorm_pinsertNonZero env m (Int.negSucc k) p

private def padd (p1 p2 : List (List Nat × Int)) : List (List Nat × Int) :=
  match p1 with
  | [] => p2
  | (m, c) :: rest => pinsertTerm m c (padd rest p2)

private theorem pevalNorm_padd (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (padd p1 p2) = pevalNorm env p1 + pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change pevalNorm env p2 = 0 + pevalNorm env p2
    rw [int_zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (pinsertTerm m c (padd rest p2)) = (c * evalMono env m + pevalNorm env rest) + pevalNorm env p2
    rw [pevalNorm_pinsertTerm, ih, int_add_assoc]

private def pneg : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => (m, -c) :: pneg rest

private theorem pevalNorm_pneg (env : Nat → Int) (p : List (List Nat × Int)) :
    pevalNorm env (pneg p) = -(pevalNorm env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change (-c) * evalMono env m + pevalNorm env (pneg rest) = -(c * evalMono env m + pevalNorm env rest)
    rw [ih, int_neg_mul, int_neg_add]

private def pmulMono (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => pinsertTerm (natMerge m m') (c * c') (pmulMono m c rest)

private theorem pevalNorm_pmulMono (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pmulMono m c p) = (c * evalMono env m) * pevalNorm env p := by
  induction p with
  | nil =>
    change 0 = (c * evalMono env m) * 0
    rw [int_mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    change pevalNorm env (pinsertTerm (natMerge m m') (c * c') (pmulMono m c rest)) =
        (c * evalMono env m) * (c' * evalMono env m' + pevalNorm env rest)
    rw [pevalNorm_pinsertTerm, ih, evalMono_merge, int_mul_add]
    apply congrArg (· + (c * evalMono env m) * pevalNorm env rest)
    rw [int_mul_assoc, int_mul_assoc, int_mul_left_comm c' (evalMono env m) (evalMono env m')]

private def pmul (p1 p2 : List (List Nat × Int)) : List (List Nat × Int) :=
  match p1 with
  | [] => []
  | (m, c) :: rest => padd (pmulMono m c p2) (pmul rest p2)

private theorem pevalNorm_pmul (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (pmul p1 p2) = pevalNorm env p1 * pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change 0 = 0 * pevalNorm env p2
    rw [int_zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (padd (pmulMono m c p2) (pmul rest p2)) =
        (c * evalMono env m + pevalNorm env rest) * pevalNorm env p2
    rw [pevalNorm_padd, pevalNorm_pmulMono, ih, int_add_mul]

private def pnorm : PExpr → List (List Nat × Int)
  | .var i => [([i], 1)]
  | .lit c =>
    match c with
    | Int.ofNat 0 => []
    | Int.ofNat (k + 1) => [([], Int.ofNat (k + 1))]
    | Int.negSucc k => [([], Int.negSucc k)]
  | .add a b => padd (pnorm a) (pnorm b)
  | .sub a b => padd (pnorm a) (pneg (pnorm b))
  | .neg a => pneg (pnorm a)
  | .mul a b => pmul (pnorm a) (pnorm b)

private theorem pevalNorm_pnorm (env : Nat → Int) (e : PExpr) :
    pevalNorm env (pnorm e) = peval env e := by
  induction e with
  | var i =>
    change (1 : Int) * (env i * 1) + 0 = env i
    rw [int_one_mul, int_mul_one, int_add_zero]
  | lit c =>
    cases c with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        change Int.ofNat (k + 1) * 1 + 0 = Int.ofNat (k + 1)
        rw [int_mul_one, int_add_zero]
    | negSucc k =>
      change Int.negSucc k * 1 + 0 = Int.negSucc k
      rw [int_mul_one, int_add_zero]
  | add a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pnorm b)) = peval env a + peval env b
    rw [pevalNorm_padd, iha, ihb]
  | sub a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pneg (pnorm b))) = peval env a - peval env b
    rw [pevalNorm_padd, pevalNorm_pneg, iha, ihb, int_sub_eq_add_neg]
  | neg a ih =>
    change pevalNorm env (pneg (pnorm a)) = -(peval env a)
    rw [pevalNorm_pneg, ih]
  | mul a b iha ihb =>
    change pevalNorm env (pmul (pnorm a) (pnorm b)) = peval env a * peval env b
    rw [pevalNorm_pmul, iha, ihb]

def intCmp : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.negSucc a, Int.negSucc b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

private theorem int_eq_of_intCmp {a b : Int} (h : intCmp a b = true) : a = b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      change (match natCmp x y with | .eq => true | .lt => false | .gt => false) = true at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq => rw [nat_eq_of_cmp_eq hc]
    | negSucc => cases h
  | negSucc x =>
    cases b with
    | ofNat => cases h
    | negSucc y =>
      change (match natCmp x y with | .eq => true | .lt => false | .gt => false) = true at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq => rw [nat_eq_of_cmp_eq hc]

private def pnormEq : List (List Nat × Int) → List (List Nat × Int) → Bool
  | [], [] => true
  | (m1, c1) :: t1, (m2, c2) :: t2 =>
    match listNatCmp m1 m2 with
    | .eq =>
      match intCmp c1 c2 with
      | true => pnormEq t1 t2
      | false => false
    | .lt => false
    | .gt => false
  | [], _ :: _ => false
  | _ :: _, [] => false

private theorem pnorm_eq_of_pnormEq {p1 p2 : List (List Nat × Int)} (h : pnormEq p1 p2 = true) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons => cases h
  | cons hd1 t1 ih =>
    rcases hd1 with ⟨m1, c1⟩
    cases p2 with
    | nil => cases h
    | cons hd2 t2 =>
      rcases hd2 with ⟨m2, c2⟩
      unfold pnormEq at h
      cases hcmp : listNatCmp m1 m2 with
      | lt => rw [hcmp] at h; cases h
      | gt => rw [hcmp] at h; cases h
      | eq =>
        rw [hcmp] at h
        cases hint : intCmp c1 c2 with
        | false => rw [hint] at h; cases h
        | true =>
          rw [hint] at h
          rw [listNat_eq_of_cmp_eq hcmp, int_eq_of_intCmp hint, ih h]

private theorem ring_id (env : Nat → Int) (e1 e2 : PExpr) (h : pnormEq (pnorm e1) (pnorm e2) = true) :
    peval env e1 = peval env e2 := by
  rw [← pevalNorm_pnorm env e1, ← pevalNorm_pnorm env e2, pnorm_eq_of_pnormEq h]

private theorem poly_eq (env : Nat → Int) (lhs rhs : PExpr) (h : pnormEq (pnorm lhs) (pnorm rhs) = true) :
    peval env lhs = peval env rhs :=
  ring_id env lhs rhs h

private def pv (i : Nat) : PExpr := .var i
private def pk (c : Int) : PExpr := .lit c
private def paddE (a b : PExpr) : PExpr := .add a b
private def psubE (a b : PExpr) : PExpr := .sub a b
private def pmulE (a b : PExpr) : PExpr := .mul a b
private def pnegE (a : PExpr) : PExpr := .neg a

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ k =>
      have hp : (0 : Int) < Int.ofNat (k + 1) := by
        apply int_lt_of_sub_succ (k := k)
        rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
      exact int_mul_pos hp hp
  | negSucc n =>
    have hp : (0 : Int) < Int.ofNat (n + 1) := by
      apply int_lt_of_sub_succ (k := n)
      rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
    have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    have hsq : Int.negSucc n * Int.negSucc n = Int.ofNat (n + 1) * Int.ofNat (n + 1) := by
      rw [hneg, int_neg_mul, int_mul_neg, int_neg_neg]
    rw [hsq]
    exact int_mul_pos hp hp

private theorem int_add_left_cancel {a b c : Int} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun t => -a + t) h
  rw [← int_add_assoc, ← int_add_assoc, int_add_left_neg, int_zero_add, int_zero_add] at h1
  exact h1

private theorem int_eq_zero_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 := congrArg (fun t => t + b) h
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero, int_zero_add] at h1
  exact h1

private theorem int_mul_eq_zero_or {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => exact Or.inl rfl
    | succ m' =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => exact Or.inr rfl
        | succ n' =>
          have hnz : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj h
          have hpos : 0 < (m' + 1) * (n' + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            exact Nat.zero_lt_succ _
          rw [hnz] at hpos
          exact absurd hpos (Nat.not_lt_zero 0)
      | negSucc n' =>
        have h1 : Int.negOfNat ((m' + 1) * (n' + 1)) = 0 := h
        have hpos : 0 < (m' + 1) * (n' + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.zero_lt_succ _
        rcases nat_exists_add_of_le hpos with ⟨k, hk⟩
        have hk1 : (m' + 1) * (n' + 1) = k + 1 := by rw [hk, Nat.add_comm]
        rw [hk1] at h1
        exact Int.noConfusion h1
  | negSucc m' =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n' =>
        have h1 : Int.negOfNat ((m' + 1) * (n' + 1)) = 0 := h
        have hpos : 0 < (m' + 1) * (n' + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.zero_lt_succ _
        rcases nat_exists_add_of_le hpos with ⟨k, hk⟩
        have hk1 : (m' + 1) * (n' + 1) = k + 1 := by rw [hk, Nat.add_comm]
        rw [hk1] at h1
        exact Int.noConfusion h1
    | negSucc n' =>
      have hnz : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj h
      have hpos : 0 < (m' + 1) * (n' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.zero_lt_succ _
      rw [hnz] at hpos
      exact absurd hpos (Nat.not_lt_zero 0)

private theorem int_mul_left_cancel {c a b : Int} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hsub : c * (a - b) = 0 := by
    rw [int_mul_sub, h, int_sub_self]
  rcases int_mul_eq_zero_or hsub with hc0 | hab0
  · exact absurd hc0 hc
  · exact int_eq_zero_of_sub_eq_zero hab0

-- Zero-Axiom Int Order
private theorem int_le_of_nonneg_sub {a b : Int} (h : Int.NonNeg (b - a)) : a ≤ b := h

private theorem int_nonneg_of_le_zero {a : Int} (h : (0 : Int) ≤ a) : Int.NonNeg a := by
  have h1 : Int.NonNeg (a - 0) := h
  rw [int_sub_zero] at h1
  exact h1

private theorem int_le_zero_of_nonneg {a : Int} (h : Int.NonNeg a) : (0 : Int) ≤ a := by
  apply int_le_of_nonneg_sub
  rw [int_sub_zero]
  exact h

private theorem int_nonneg_of_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n :=
  int_le_zero_of_nonneg (Int.NonNeg.mk n)

private theorem int_le_refl (x : Int) : x ≤ x := by
  apply int_le_of_nonneg_sub
  rw [int_sub_self]
  exact Int.NonNeg.mk 0

private theorem int_add_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a + b := by
  have ha' : Int.NonNeg a := int_nonneg_of_le_zero ha
  have hb' : Int.NonNeg b := int_nonneg_of_le_zero hb
  cases ha' with
  | mk m =>
    cases hb' with
    | mk n => exact int_nonneg_of_ofNat (m + n)

private theorem int_mul_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a * b := by
  have ha' : Int.NonNeg a := int_nonneg_of_le_zero ha
  have hb' : Int.NonNeg b := int_nonneg_of_le_zero hb
  cases ha' with
  | mk m =>
    cases hb' with
    | mk n => exact int_nonneg_of_ofNat (m * n)

private theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply int_le_of_nonneg_sub
  have heq : c - a = (c - b) + (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    rw [int_add_assoc, ← int_add_assoc (-b) b (-a), int_add_left_neg, int_zero_add]
  rw [heq]
  have h1 : (0 : Int) ≤ c - b := int_le_zero_of_nonneg hbc
  have h2 : (0 : Int) ≤ b - a := int_le_zero_of_nonneg hab
  exact int_nonneg_of_le_zero (int_add_nonneg h1 h2)

private theorem int_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b :=
  int_nonneg_of_le_zero h

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a :=
  int_le_zero_of_nonneg h

private theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  apply int_le_of_sub_nonneg
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_4]
  rw [heq]
  exact int_add_nonneg (int_sub_nonneg_of_le hab) (int_sub_nonneg_of_le hcd)

private theorem int_mul_nonpos_of_nonneg_nonpos {a b : Int} (ha : (0 : Int) ≤ a) (hb : b ≤ (0 : Int)) :
    a * b ≤ (0 : Int) := by
  have hb' : (0 : Int) ≤ -b := by
    have h := int_sub_nonneg_of_le hb
    rw [int_sub_eq_add_neg, int_zero_add] at h
    exact h
  have hmul := int_mul_nonneg ha hb'
  apply int_le_of_sub_nonneg
  rw [int_sub_eq_add_neg, int_zero_add, ← int_mul_neg]
  exact hmul

private theorem int_mul_le_mul_of_nonneg_left {c a b : Int} (hc : (0 : Int) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  apply int_le_of_sub_nonneg
  rw [← int_mul_sub]
  exact int_mul_nonneg hc (int_sub_nonneg_of_le hab)

private theorem int_exists_ofNat_of_nonneg {z : Int} (h : Int.NonNeg z) : ∃ k : Nat, z = Int.ofNat k := by
  cases h with
  | mk k => exact ⟨k, rfl⟩

private theorem int_ofNat_le_ofNat_iff {m n : Nat} (h : Int.ofNat m ≤ Int.ofNat n) : m ≤ n := by
  rcases int_exists_ofNat_of_nonneg h with ⟨k, hk⟩
  have heq : Int.ofNat n = Int.ofNat m + Int.ofNat k := by
    have h2 := congrArg (fun t => t + Int.ofNat m) hk
    rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero, int_add_comm] at h2
    exact h2
  have hnat : n = m + k := Int.ofNat.inj heq
  rw [hnat]
  exact Nat.le_add_right m k

private inductive PE where
  | c : Int → PE
  | v : Nat → PE
  | add : PE → PE → PE
  | neg : PE → PE
  | mul : PE → PE → PE

private def peSub (a b : PE) : PE := PE.add a (PE.neg b)

private def peEval (env : Nat → Int) : PE → Int
  | PE.c k => k
  | PE.v i => env i
  | PE.add a b => peEval env a + peEval env b
  | PE.neg a => -(peEval env a)
  | PE.mul a b => peEval env a * peEval env b

private def monEval (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: is => env i * monEval env is

private def nfEval (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * monEval env m + nfEval env rest

private def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private theorem natCmp_eq_imp {a b : Nat} (h : natCmp a b = Ordering.eq) : a = b := nat_eq_of_cmp_eq h

private def monIns (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js =>
    match natLeBool i j with
    | true => i :: j :: js
    | false => j :: monIns i js

private def monMul : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => monIns x (monMul xs ys)

private def monCmp : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | Ordering.lt => Ordering.lt
    | Ordering.gt => Ordering.gt
    | Ordering.eq => monCmp xs ys

private def isZ : Int → Bool
  | Int.ofNat n =>
    match n with
    | 0 => true
    | _ + 1 => false
  | Int.negSucc _ => false

private theorem eq_zero_of_isZ {c : Int} (h : isZ c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => exact Bool.noConfusion h
  | negSucc _ => exact Bool.noConfusion h

private def nfAddTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] =>
    match isZ c with
    | true => []
    | false => [(m, c)]
  | (m', c') :: rest =>
    match monCmp m m' with
    | Ordering.lt =>
      match isZ c with
      | true => (m', c') :: rest
      | false => (m, c) :: (m', c') :: rest
    | Ordering.gt => (m', c') :: nfAddTerm m c rest
    | Ordering.eq =>
      match isZ (c + c') with
      | true => rest
      | false => (m', c + c') :: rest

private def nfAddTermOrd (ord : Ordering) (m : List Nat) (c : Int)
    (m' : List Nat) (c' : Int) (rest : List (List Nat × Int)) : List (List Nat × Int) :=
  match ord with
  | Ordering.lt =>
    match isZ c with
    | true => (m', c') :: rest
    | false => (m, c) :: (m', c') :: rest
  | Ordering.gt => (m', c') :: nfAddTerm m c rest
  | Ordering.eq =>
    match isZ (c + c') with
    | true => rest
    | false => (m', c + c') :: rest

private def nfAdd : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], ys => ys
  | (m, c) :: xs, ys => nfAddTerm m c (nfAdd xs ys)

private def nfNeg : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: xs => (m, -c) :: nfNeg xs

private def nfScaleTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: xs => nfAddTerm (monMul m m') (c * c') (nfScaleTerm m c xs)

private def nfMul : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: xs, ys => nfAdd (nfScaleTerm m c ys) (nfMul xs ys)

private def peNorm : PE → List (List Nat × Int)
  | PE.c k =>
    match isZ k with
    | true => []
    | false => [([], k)]
  | PE.v i => [([i], 1)]
  | PE.add a b => nfAdd (peNorm a) (peNorm b)
  | PE.neg a => nfNeg (peNorm a)
  | PE.mul a b => nfMul (peNorm a) (peNorm b)

private theorem monEval_ins (env : Nat → Int) (i : Nat) (m : List Nat) :
    monEval env (monIns i m) = env i * monEval env m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    unfold monIns
    cases natLeBool i j
    · change env j * monEval env (monIns i js) = env i * (env j * monEval env js)
      rw [ih, int_mul_left_comm]
    · rfl

private theorem monEval_mul (env : Nat → Int) (m1 m2 : List Nat) :
    monEval env (monMul m1 m2) = monEval env m1 * monEval env m2 := by
  induction m1 with
  | nil =>
    change monEval env m2 = (1 : Int) * monEval env m2
    rw [int_one_mul]
  | cons x xs ih =>
    change monEval env (monIns x (monMul xs m2)) = (env x * monEval env xs) * monEval env m2
    rw [monEval_ins, ih, int_mul_assoc]

private theorem monCmp_eq_imp {m1 m2 : List Nat} (h : monCmp m1 m2 = Ordering.eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => exact Ordering.noConfusion h
  | cons x xs ih =>
    cases m2 with
    | nil => exact Ordering.noConfusion h
    | cons y ys =>
      unfold monCmp at h
      cases hxy : natCmp x y with
      | lt => rw [hxy] at h; exact Ordering.noConfusion h
      | gt => rw [hxy] at h; exact Ordering.noConfusion h
      | eq =>
        rw [hxy] at h
        rw [natCmp_eq_imp hxy, ih h]

private theorem nfEval_addTerm_match (env : Nat → Int) (m : List Nat) (c : Int)
    (m' : List Nat) (c' : Int) (tl : List (List Nat × Int))
    (ih : nfEval env (nfAddTerm m c tl) = c * monEval env m + nfEval env tl)
    (ord : Ordering) (hord : monCmp m m' = ord) :
    nfEval env (nfAddTermOrd ord m c m' c' tl) =
      c * monEval env m + (c' * monEval env m' + nfEval env tl) := by
  cases ord with
  | lt =>
    unfold nfAddTermOrd
    cases h0 : isZ c
    · rfl
    · have hc : c = 0 := eq_zero_of_isZ h0
      change c' * monEval env m' + nfEval env tl = c * monEval env m + (c' * monEval env m' + nfEval env tl)
      rw [hc, int_zero_mul, int_zero_add]
  | eq =>
    unfold nfAddTermOrd
    have hmeq : m = m' := monCmp_eq_imp hord
    cases h0 : isZ (c + c')
    · change (c + c') * monEval env m' + nfEval env tl = c * monEval env m + (c' * monEval env m' + nfEval env tl)
      rw [hmeq, int_add_mul, int_add_assoc]
    · have hs : c + c' = 0 := eq_zero_of_isZ h0
      change nfEval env tl = c * monEval env m + (c' * monEval env m' + nfEval env tl)
      rw [hmeq, ← int_add_assoc, ← int_add_mul, hs, int_zero_mul, int_zero_add]
  | gt =>
    unfold nfAddTermOrd
    change c' * monEval env m' + nfEval env (nfAddTerm m c tl) =
      c * monEval env m + (c' * monEval env m' + nfEval env tl)
    rw [ih, int_add_left_comm]

private theorem nfEval_addTerm (env : Nat → Int) (m : List Nat) (c : Int) (xs : List (List Nat × Int)) :
    nfEval env (nfAddTerm m c xs) = c * monEval env m + nfEval env xs := by
  induction xs with
  | nil =>
    unfold nfAddTerm
    cases h : isZ c
    · rfl
    · have hc : c = 0 := eq_zero_of_isZ h
      change (0 : Int) = c * monEval env m + 0
      rw [hc, int_zero_mul, int_add_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    exact nfEval_addTerm_match env m c m' c' tl ih (monCmp m m') rfl

private theorem nfEval_add (env : Nat → Int) (xs ys : List (List Nat × Int)) :
    nfEval env (nfAdd xs ys) = nfEval env xs + nfEval env ys := by
  induction xs with
  | nil =>
    change nfEval env ys = 0 + nfEval env ys
    rw [int_zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change nfEval env (nfAddTerm m c (nfAdd tl ys)) = (c * monEval env m + nfEval env tl) + nfEval env ys
    rw [nfEval_addTerm, ih, int_add_assoc]

private theorem nfEval_neg (env : Nat → Int) (xs : List (List Nat × Int)) :
    nfEval env (nfNeg xs) = -(nfEval env xs) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change (-c) * monEval env m + nfEval env (nfNeg tl) = -(c * monEval env m + nfEval env tl)
    rw [ih, int_neg_mul, int_neg_add]

private theorem nfEval_scaleTerm (env : Nat → Int) (m : List Nat) (c : Int) (ys : List (List Nat × Int)) :
    nfEval env (nfScaleTerm m c ys) = (c * monEval env m) * nfEval env ys := by
  induction ys with
  | nil =>
    change (0 : Int) = (c * monEval env m) * 0
    rw [int_mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    change nfEval env (nfAddTerm (monMul m m') (c * c') (nfScaleTerm m c tl)) =
      (c * monEval env m) * (c' * monEval env m' + nfEval env tl)
    rw [nfEval_addTerm, ih, monEval_mul, int_mul_add]
    apply congrArg (· + (c * monEval env m) * nfEval env tl)
    rw [int_mul_assoc, int_mul_assoc]
    apply congrArg (c * ·)
    rw [← int_mul_assoc c', int_mul_comm c' (monEval env m), int_mul_assoc]

private theorem nfEval_mul (env : Nat → Int) (xs ys : List (List Nat × Int)) :
    nfEval env (nfMul xs ys) = nfEval env xs * nfEval env ys := by
  induction xs with
  | nil =>
    change (0 : Int) = 0 * nfEval env ys
    rw [int_zero_mul]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change nfEval env (nfAdd (nfScaleTerm m c ys) (nfMul tl ys)) =
      (c * monEval env m + nfEval env tl) * nfEval env ys
    rw [nfEval_add, nfEval_scaleTerm, ih, int_add_mul]

private theorem nfEval_peNorm (env : Nat → Int) (e : PE) :
    nfEval env (peNorm e) = peEval env e := by
  induction e with
  | c k =>
    unfold peNorm
    cases h0 : isZ k
    · change k * 1 + 0 = k
      rw [int_mul_one, int_add_zero]
    · have hk : k = 0 := eq_zero_of_isZ h0
      change (0 : Int) = k
      exact hk.symm
  | v i =>
    change (1 : Int) * (env i * 1) + 0 = env i
    rw [int_one_mul, int_mul_one, int_add_zero]
  | add a b iha ihb =>
    change nfEval env (nfAdd (peNorm a) (peNorm b)) = peEval env a + peEval env b
    rw [nfEval_add, iha, ihb]
  | neg a iha =>
    change nfEval env (nfNeg (peNorm a)) = -(peEval env a)
    rw [nfEval_neg, iha]
  | mul a b iha ihb =>
    change nfEval env (nfMul (peNorm a) (peNorm b)) = peEval env a * peEval env b
    rw [nfEval_mul, iha, ihb]

private theorem pe_eq_of_norm (env : Nat → Int) (a b : PE) (h : peNorm a = peNorm b) :
    peEval env a = peEval env b := by
  rw [← nfEval_peNorm env a, ← nfEval_peNorm env b, h]

private theorem list_all_append {α : Type} (xs ys : List α) (f : α → Bool)
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    change (f a && rest.all f) = true at hx
    change (f a && (rest ++ ys).all f) = true
    cases hfa : f a with
    | false => rw [hfa] at hx; cases hx
    | true =>
      rw [hfa] at hx
      exact ih hx

private theorem list_all_chunks6 {α : Type} (a b c d e g : List α) (f : α → Bool)
    (h1 : a.all f = true) (h2 : b.all f = true) (h3 : c.all f = true)
    (h4 : d.all f = true) (h5 : e.all f = true) (h6 : g.all f = true) :
    ((a ++ b) ++ (((c ++ d) ++ e) ++ g)).all f = true :=
  list_all_append _ _ f (list_all_append _ _ f h1 h2)
    (list_all_append _ _ f (list_all_append _ _ f (list_all_append _ _ f h3 h4) h5) h6)

-- ===========================================================================
-- Section 1: Classical Summation & Laurent Ring Algebra (6 Theorems)
-- ===========================================================================

def sumFirst : Nat → Nat
  | 0 => 0
  | n + 1 => sumFirst n + (n + 1)

private theorem two_mul_sumFirst (m : Nat) : 2 * sumFirst m = (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change 2 * (sumFirst k + (k + 1)) = (k + 2) * (k + 1)
    rw [Nat.mul_add, ih]
    calc
      (k + 1) * k + 2 * (k + 1)
        = (k + 1) * k + (k + 1) * 2 := by rw [Nat.mul_comm 2 (k + 1)]
      _ = (k + 1) * (k + 2) := (Nat.mul_add (k + 1) k 2).symm
      _ = (k + 2) * (k + 1) := Nat.mul_comm (k + 1) (k + 2)

def sumLinear : Nat → Nat
  | 0 => 0
  | n + 1 => sumLinear n + (n + 1)

private theorem sumLinear_eq_sumFirst (n : Nat) : sumLinear n = sumFirst n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumLinear k + (k + 1) = sumFirst k + (k + 1)
    rw [ih]

def sumCubes : Nat → Nat
  | 0 => 0
  | n + 1 => sumCubes n + (n + 1) * (n + 1) * (n + 1)

def sumFourth : Nat → Nat
  | 0 => 0
  | n + 1 => sumFourth n + (n + 1) * (n + 1) * (n + 1) * (n + 1)

def sumPrefixCubes : Nat → Nat
  | 0 => 0
  | n + 1 => sumPrefixCubes n + sumCubes (n + 1)

theorem al_karaji_sum_cubes_eq_sum_sq (n : Nat) :
    sumCubes n = sumLinear n * sumLinear n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumCubes k + (k + 1) * (k + 1) * (k + 1) = (sumLinear k + (k + 1)) * (sumLinear k + (k + 1))
    rw [ih]
    have hlin : 2 * sumLinear k = (k + 1) * k := by
      rw [sumLinear_eq_sumFirst]
      exact two_mul_sumFirst k
    have hexp : (sumLinear k + (k + 1)) * (sumLinear k + (k + 1)) =
        sumLinear k * sumLinear k + (2 * sumLinear k * (k + 1) + (k + 1) * (k + 1)) := by
      rw [nat_add_mul (sumLinear k) (k + 1) (sumLinear k + (k + 1))]
      rw [Nat.mul_add (sumLinear k) (sumLinear k) (k + 1), Nat.mul_add (k + 1) (sumLinear k) (k + 1)]
      rw [Nat.mul_comm (k + 1) (sumLinear k)]
      rw [Nat.add_assoc (sumLinear k * sumLinear k) (sumLinear k * (k + 1)) (sumLinear k * (k + 1) + (k + 1) * (k + 1))]
      rw [← Nat.add_assoc (sumLinear k * (k + 1)) (sumLinear k * (k + 1)) ((k + 1) * (k + 1))]
      rw [← Nat.two_mul (sumLinear k * (k + 1)), nat_mul_assoc 2 (sumLinear k) (k + 1)]
    rw [hexp, hlin]
    have hk3 : (k + 1) * k * (k + 1) + (k + 1) * (k + 1) = (k + 1) * (k + 1) * (k + 1) := by
      have hm1 : (k + 1) * k * (k + 1) = (k + 1) * (k + 1) * k :=
        nat_mul_right_comm (k + 1) k (k + 1)
      rw [hm1]
      calc
        (k + 1) * (k + 1) * k + (k + 1) * (k + 1)
          = (k + 1) * (k + 1) * k + (k + 1) * (k + 1) * 1 := by rw [Nat.mul_one]
        _ = (k + 1) * (k + 1) * (k + 1) := (Nat.mul_add ((k + 1) * (k + 1)) k 1).symm
    rw [hk3]

theorem al_karaji_sum_cubes_cleared_universal (n : Nat) :
    4 * sumCubes n = n * n * (n + 1) * (n + 1) := by
  rw [al_karaji_sum_cubes_eq_sum_sq]
  have hlin : 2 * sumLinear n = (n + 1) * n := by
    rw [sumLinear_eq_sumFirst]
    exact two_mul_sumFirst n
  have h4s : 4 * (sumLinear n * sumLinear n) = (2 * sumLinear n) * (2 * sumLinear n) := by
    have h22 : 4 = 2 * 2 := rfl
    rw [h22, nat_mul_4]
  have hnn : ((n + 1) * n) * ((n + 1) * n) = n * n * (n + 1) * (n + 1) := by
    rw [Nat.mul_comm (n + 1) n, nat_mul_4, nat_mul_assoc (n * n) (n + 1) (n + 1)]
  rw [h4s, hlin, hnn]

-- Al-Samaw'al Laurent polynomial multiplication over Z-indexed tables
def laurentMonoMul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1, x.2 + y.2)

theorem al_samawal_laurent_monomial_index_law :
    (∀ x y z : Int × Int, laurentMonoMul (laurentMonoMul x y) z = laurentMonoMul x (laurentMonoMul y z)) ∧
    (∀ x y : Int × Int, laurentMonoMul x y = laurentMonoMul y x) ∧
    (∀ x : Int × Int, laurentMonoMul x (1, 0) = x) ∧
    (∀ m : Int, laurentMonoMul (1, m) (1, -m) = (1, 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    change (x.1 * y.1 * z.1, x.2 + y.2 + z.2) = (x.1 * (y.1 * z.1), x.2 + (y.2 + z.2))
    rw [int_mul_assoc, int_add_assoc]
  · intro x y
    change (x.1 * y.1, x.2 + y.2) = (y.1 * x.1, y.2 + x.2)
    rw [int_mul_comm, int_add_comm]
  · intro x
    change (x.1 * 1, x.2 + 0) = x
    rw [int_mul_one, int_add_zero]
  · intro m
    change (1 * 1, m + -m) = (1, 0)
    rw [int_mul_one, int_add_right_neg]

def laurentEval (p : List (Int × Int)) (k : Int) : Int :=
  match p with
  | [] => 0
  | (c, e) :: rest => (if intBeq e k then c else 0) + laurentEval rest k

def laurentMulRow (a : Int) (m : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (b, n) :: rest => (a * b, m + n) :: laurentMulRow a m rest

def laurentTableMul : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | (a, m) :: rest, q => laurentMulRow a m q ++ laurentTableMul rest q

def laurentConvCoeff (p q : List (Int × Int)) (k : Int) : Int :=
  match p with
  | [] => 0
  | (a, m) :: rest =>
    a * laurentEval q (k - m) + laurentConvCoeff rest q k

private theorem laurentEval_append (p q : List (Int × Int)) (k : Int) :
    laurentEval (p ++ q) k = laurentEval p k + laurentEval q k := by
  induction p with
  | nil =>
    change laurentEval q k = 0 + laurentEval q k
    rw [int_zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨c, e⟩
    change (if intBeq e k then c else 0) + laurentEval (tl ++ q) k =
      ((if intBeq e k then c else 0) + laurentEval tl k) + laurentEval q k
    rw [ih, int_add_assoc]

private theorem intBeq_shift (m n k : Int) : intBeq (m + n) k = intBeq n (k - m) := by
  cases h1 : intBeq (m + n) k with
  | true =>
    have hk : m + n = k := int_eq_of_intBeq_true h1
    have hkm : n = k - m := int_eq_sub_of_add_eq (by rw [int_add_comm]; exact hk)
    rw [hkm]
    exact (intBeq_refl (k - m)).symm
  | false =>
    cases h2 : intBeq n (k - m) with
    | true =>
      have hn : n = k - m := int_eq_of_intBeq_true h2
      have hmk : m + n = k := by
        rw [hn, int_add_comm, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]
      rw [hmk] at h1
      have htr : intBeq k k = true := intBeq_refl k
      rw [htr] at h1
      cases h1
    | false => rfl

private theorem laurentEval_mulRow (a m : Int) (q : List (Int × Int)) (k : Int) :
    laurentEval (laurentMulRow a m q) k = a * laurentEval q (k - m) := by
  induction q with
  | nil =>
    change 0 = a * 0
    rw [Int.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨b, n⟩
    change (if intBeq (m + n) k then a * b else 0) + laurentEval (laurentMulRow a m tl) k =
      a * ((if intBeq n (k - m) then b else 0) + laurentEval tl (k - m))
    rw [ih, int_mul_add, intBeq_shift]
    cases hcond : intBeq n (k - m) with
    | true =>
      change a * b + a * laurentEval tl (k - m) = a * b + a * laurentEval tl (k - m)
      rfl
    | false =>
      change 0 + a * laurentEval tl (k - m) = a * 0 + a * laurentEval tl (k - m)
      rw [Int.mul_zero]

theorem al_samawal_laurent_table_mul_exact :
    (∀ (p q : List (Int × Int)) (k : Int),
      laurentEval (laurentTableMul p q) k = laurentConvCoeff p q k) ∧
    (let P : List (Int × Int) := [(2, 2), (3, 1), (4, -1)]
     let Q : List (Int × Int) := [(5, 1), (-1, -2)]
     let prod := laurentTableMul P Q
     laurentEval prod 3 = 10 ∧
     laurentEval prod 2 = 15 ∧
     laurentEval prod 0 = 18 ∧
     laurentEval prod (-1) = -3 ∧
     laurentEval prod (-3) = -4) := by
  constructor
  · intro p q k
    induction p with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, m⟩
      change laurentEval (laurentMulRow a m q ++ laurentTableMul tl q) k =
        a * laurentEval q (k - m) + laurentConvCoeff tl q k
      rw [laurentEval_append, laurentEval_mulRow, ih]
  · decide

-- Ibn al-Haytham summation-by-parts & exact sum of fourth powers (denom = 30)
theorem ibn_al_haytham_cube_to_fourth_identity (n : Nat) :
    (n + 1) * sumCubes n = sumFourth n + sumPrefixCubes n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (k + 2) * (sumCubes k + (k + 1) * (k + 1) * (k + 1)) =
      (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
      (sumPrefixCubes k + (sumCubes k + (k + 1) * (k + 1) * (k + 1)))
    have hk4 : (k + 1) * ((k + 1) * (k + 1) * (k + 1)) = (k + 1) * (k + 1) * (k + 1) * (k + 1) := by
      rw [← nat_mul_assoc, ← nat_mul_assoc]
    calc
      (k + 2) * (sumCubes k + (k + 1) * (k + 1) * (k + 1))
        = (k + 2) * sumCubes k + (k + 2) * ((k + 1) * (k + 1) * (k + 1)) := Nat.mul_add _ _ _
      _ = ((k + 1) * sumCubes k + sumCubes k) +
          ((k + 1) * ((k + 1) * (k + 1) * (k + 1)) + (k + 1) * (k + 1) * (k + 1)) := by
            rw [nat_add_mul (k + 1) 1 (sumCubes k), Nat.one_mul]
            rw [nat_add_mul (k + 1) 1 _, Nat.one_mul]
      _ = (sumFourth k + sumPrefixCubes k) + sumCubes k +
          ((k + 1) * (k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) * (k + 1)) := by
            rw [ih, hk4]
      _ = (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
          (sumPrefixCubes k + (sumCubes k + (k + 1) * (k + 1) * (k + 1))) := by
            rw [Nat.add_assoc (sumFourth k) (sumPrefixCubes k) (sumCubes k)]
            rw [nat_add_4 (sumFourth k) (sumPrefixCubes k + sumCubes k)
              ((k + 1) * (k + 1) * (k + 1) * (k + 1)) ((k + 1) * (k + 1) * (k + 1))]
            rw [Nat.add_assoc (sumPrefixCubes k) (sumCubes k)]

private theorem poly4_add (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 k : Nat) :
    (a4 * (k * k * k * k) + a3 * (k * k * k) + a2 * (k * k) + a1 * k + a0) +
      (b4 * (k * k * k * k) + b3 * (k * k * k) + b2 * (k * k) + b1 * k + b0) =
    (a4 + b4) * (k * k * k * k) + (a3 + b3) * (k * k * k) + (a2 + b2) * (k * k) +
      (a1 + b1) * k + (a0 + b0) := by
  let qd := k * k * k * k
  let cb := k * k * k
  let sq := k * k
  change ((((a4 * qd + a3 * cb) + a2 * sq) + a1 * k) + a0) +
      ((((b4 * qd + b3 * cb) + b2 * sq) + b1 * k) + b0) =
    ((((a4 + b4) * qd + (a3 + b3) * cb) + (a2 + b2) * sq) + (a1 + b1) * k) + (a0 + b0)
  rw [nat_add_4 _ a0 _ b0]
  rw [nat_add_4 _ (a1 * k) _ (b1 * k)]
  rw [nat_add_4 _ (a2 * sq) _ (b2 * sq)]
  rw [nat_add_4 (a4 * qd) (a3 * cb) (b4 * qd) (b3 * cb)]
  rw [← nat_add_mul a4 b4 qd, ← nat_add_mul a3 b3 cb, ← nat_add_mul a2 b2 sq, ← nat_add_mul a1 b1 k]

private theorem ibn_al_haytham_nat_cleared (n : Nat) :
    30 * sumFourth n + n * (n + 1) * (2 * n + 1) =
      3 * n * (n + 1) * (2 * n + 1) * n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 30 * (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
        (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) =
      3 * (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) * (k + 1) * (k + 1 + 1)
    apply nat_add_right_cancel (m := k * (k + 1) * (2 * k + 1))
    have h2k : 2 * (k + 1) + 1 = 2 * k + 3 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have hk1 : k + 1 + 1 = k + 2 := rfl
    have hL1 : (30 * (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
        (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)) + k * (k + 1) * (2 * k + 1) =
        (30 * sumFourth k + k * (k + 1) * (2 * k + 1)) +
        (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1)) + (k + 2) * (2 * k + 3)) := by
      rw [h2k, hk1, Nat.mul_add 30]
      have h30 : 30 * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) =
          (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1))) := by
        rw [Nat.mul_comm ((k + 1) * (k + 1) * (k + 1)) (k + 1), nat_mul_left_comm 30 (k + 1)]
      have h23 : (k + 1) * (k + 2) * (2 * k + 3) = (k + 1) * ((k + 2) * (2 * k + 3)) :=
        nat_mul_assoc (k + 1) (k + 2) (2 * k + 3)
      rw [h30, h23]
      rw [nat_add_right_comm (30 * sumFourth k + (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1))))
        ((k + 1) * ((k + 2) * (2 * k + 3))) (k * (k + 1) * (2 * k + 1))]
      rw [nat_add_right_comm (30 * sumFourth k) ((k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1))))
        (k * (k + 1) * (2 * k + 1))]
      rw [Nat.add_assoc (30 * sumFourth k + k * (k + 1) * (2 * k + 1))]
      rw [← Nat.mul_add (k + 1)]
    have hR1 : 3 * (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) * (k + 1) * (k + 1 + 1) +
        k * (k + 1) * (2 * k + 1) =
        (k + 1) * (3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3) + k * (2 * k + 1)) := by
      rw [h2k, hk1]
      have hterm1 : 3 * (k + 1) * (k + 2) * (2 * k + 3) * (k + 1) * (k + 2) =
          (k + 1) * (3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3)) := by
        rw [nat_mul_right_comm (3 * (k + 1) * (k + 2) * (2 * k + 3)) (k + 1) (k + 2)]
        rw [nat_mul_right_comm (3 * (k + 1) * (k + 2)) (2 * k + 3) (k + 2)]
        rw [Nat.mul_comm (3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3)) (k + 1)]
      have hterm2 : k * (k + 1) * (2 * k + 1) = (k + 1) * (k * (2 * k + 1)) := by
        rw [Nat.mul_comm k (k + 1), nat_mul_assoc]
      rw [hterm1, hterm2, ← Nat.mul_add (k + 1)]
    rw [hL1, hR1, ih]
    have hL2 : 3 * k * (k + 1) * (2 * k + 1) * k * (k + 1) +
        (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1)) + (k + 2) * (2 * k + 3)) =
        (k + 1) * (3 * k * k * (k + 1) * (2 * k + 1) +
          30 * ((k + 1) * (k + 1) * (k + 1)) + (k + 2) * (2 * k + 3)) := by
      have h1 : 3 * k * (k + 1) * (2 * k + 1) * k * (k + 1) =
          (k + 1) * (3 * k * k * (k + 1) * (2 * k + 1)) := by
        rw [Nat.mul_comm (3 * k * (k + 1) * (2 * k + 1) * k) (k + 1)]
        apply congrArg (fun x => (k + 1) * x)
        rw [nat_mul_assoc (3 * k) (k + 1) (2 * k + 1), nat_mul_right_comm (3 * k) ((k + 1) * (2 * k + 1)) k]
        rw [nat_mul_assoc (3 * k * k) (k + 1) (2 * k + 1)]
      rw [h1, ← Nat.mul_add (k + 1), Nat.add_assoc (3 * k * k * (k + 1) * (2 * k + 1))]
    rw [hL2]
    apply congrArg (fun x => (k + 1) * x)
    have p1 : 3 * k * k * (k + 1) * (2 * k + 1) =
        6 * (k * k * k * k) + 9 * (k * k * k) + 3 * (k * k) + 0 * k + 0 := by
      have hp : k * k * (k + 1) * (2 * k + 1) = 2 * (k * k * k * k) + 3 * (k * k * k) + k * k := by
        rw [Nat.mul_add (k * k) k 1, Nat.mul_one]
        rw [nat_add_mul (k * k * k) (k * k) (2 * k + 1)]
        rw [Nat.mul_add (k * k * k) (2 * k) 1, Nat.mul_one]
        rw [Nat.mul_add (k * k) (2 * k) 1, Nat.mul_one]
        have t1 : (k * k * k) * (2 * k) = 2 * (k * k * k * k) := by
          rw [nat_mul_left_comm (k * k * k) 2 k, nat_mul_assoc k k k]
        have t2 : (k * k) * (2 * k) = 2 * (k * k * k) := by
          rw [nat_mul_left_comm (k * k) 2 k]
        have h3 : 3 = 1 + 2 := rfl
        rw [t1, t2, h3, nat_add_mul, Nat.one_mul]
        rw [nat_add_right_comm (2 * (k * k * k * k)) (k * k * k) (2 * (k * k * k) + k * k)]
        rw [Nat.add_assoc (2 * (k * k * k * k)) (2 * (k * k * k) + k * k) (k * k * k)]
        rw [nat_add_right_comm (2 * (k * k * k)) (k * k) (k * k * k)]
        rw [Nat.add_comm (2 * (k * k * k)) (k * k * k), ← Nat.add_assoc (2 * (k * k * k * k))]
      have hre : 3 * k * k * (k + 1) * (2 * k + 1) = 3 * (k * k * (k + 1) * (2 * k + 1)) := by
        rw [nat_mul_assoc 3 k k, nat_mul_assoc 3 (k * k) (k + 1), nat_mul_assoc 3 (k * k * (k + 1)) (2 * k + 1)]
      rw [hre, hp, Nat.mul_add, Nat.mul_add]
      have m6 : 3 * (2 * (k * k * k * k)) = 6 * (k * k * k * k) := by rw [← nat_mul_assoc]
      have m9 : 3 * (3 * (k * k * k)) = 9 * (k * k * k) := by rw [← nat_mul_assoc]
      rw [m6, m9]
      change 6 * (k * k * k * k) + 9 * (k * k * k) + 3 * (k * k) =
        6 * (k * k * k * k) + 9 * (k * k * k) + 3 * (k * k) + 0 * k + 0
      rw [Nat.zero_mul, Nat.add_zero]
    have p2 : 30 * ((k + 1) * (k + 1) * (k + 1)) =
        0 * (k * k * k * k) + 30 * (k * k * k) + 90 * (k * k) + 90 * k + 30 := by
      have hc : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
        have hsq2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [nat_add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          rw [Nat.add_assoc (k * k) k (k + 1), ← Nat.add_assoc k k 1, ← Nat.two_mul, ← Nat.add_assoc]
        rw [hsq2, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        rw [Nat.one_mul, Nat.mul_one, Nat.mul_one, Nat.mul_one]
        have h2k2 : 2 * k * k = 2 * (k * k) := nat_mul_assoc 2 k k
        have h3k2 : k * k + 2 * (k * k) = 3 * (k * k) := by
          have h3 : 3 = 1 + 2 := rfl
          rw [h3, nat_add_mul, Nat.one_mul]
        have h3k : 2 * k + k = 3 * k := by
          have h3 : 3 = 2 + 1 := rfl
          rw [h3, nat_add_mul, Nat.one_mul]
        rw [h2k2]
        calc
          ((k * k * k + k * k) + (2 * (k * k) + 2 * k)) + (k + 1)
            = k * k * k + (k * k + 2 * (k * k)) + (2 * k + k) + 1 := by
                rw [Nat.add_assoc (k * k * k) (k * k) (2 * (k * k) + 2 * k)]
                rw [← Nat.add_assoc (k * k) (2 * (k * k)) (2 * k)]
                rw [← Nat.add_assoc (k * k * k) ((k * k) + 2 * (k * k)) (2 * k)]
                rw [Nat.add_assoc _ (2 * k) (k + 1), ← Nat.add_assoc (2 * k) k 1, ← Nat.add_assoc]
          _ = k * k * k + 3 * (k * k) + 3 * k + 1 := by rw [h3k2, h3k]
      rw [hc, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
      have h90 : 30 * (3 * (k * k)) = 90 * (k * k) := by rw [← nat_mul_assoc]
      have h90k : 30 * (3 * k) = 90 * k := by rw [← nat_mul_assoc]
      rw [h90, h90k]
    have p3 : (k + 2) * (2 * k + 3) =
        0 * (k * k * k * k) + 0 * (k * k * k) + 2 * (k * k) + 7 * k + 6 := by
      change (k + 2) * (2 * k + 3) = ((0 * (k * k * k * k) + 0 * (k * k * k)) + 2 * (k * k)) + 7 * k + 6
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
      rw [nat_add_mul, Nat.mul_add, Nat.mul_add]
      have t1 : k * (2 * k) = 2 * (k * k) := nat_mul_left_comm k 2 k
      have t2 : k * 3 = 3 * k := Nat.mul_comm k 3
      have t3 : 2 * (2 * k) = 4 * k := by rw [← nat_mul_assoc]
      have t4 : 2 * 3 = 6 := rfl
      have h7 : 7 = 3 + 4 := rfl
      rw [t1, t2, t3, t4, h7, nat_add_mul]
      rw [Nat.add_assoc (2 * (k * k)) (3 * k) (4 * k + 6), ← Nat.add_assoc (3 * k) (4 * k) 6]
      rw [← Nat.add_assoc (2 * (k * k)) (3 * k + 4 * k) 6]
    have p4 : 3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3) =
        6 * (k * k * k * k) + 39 * (k * k * k) + 93 * (k * k) + 96 * k + 36 := by
      have ha : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
        rw [nat_add_mul, Nat.mul_add, Nat.mul_add]
        have hk2 : k * 2 = 2 * k := Nat.mul_comm k 2
        have h22 : 2 * 2 = 4 := rfl
        have h4 : 4 = 2 + 2 := rfl
        rw [hk2, h22, Nat.add_assoc (k * k) (2 * k) (2 * k + 4), ← Nat.add_assoc (2 * k) (2 * k) 4]
        rw [← nat_add_mul 2 2 k, ← h4, ← Nat.add_assoc]
      have hb : (k + 1) * (2 * k + 3) = 2 * (k * k) + 5 * k + 3 := by
        rw [nat_add_mul, Nat.mul_add, Nat.one_mul]
        have t1 : k * (2 * k) = 2 * (k * k) := nat_mul_left_comm k 2 k
        have t2 : k * 3 = 3 * k := Nat.mul_comm k 3
        have h5 : 5 = 3 + 2 := rfl
        rw [t1, t2, h5, nat_add_mul, Nat.add_assoc (2 * (k * k)) (3 * k) (2 * k + 3)]
        rw [← Nat.add_assoc (3 * k) (2 * k) 3, ← Nat.add_assoc (2 * (k * k))]
      have hre : 3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3) =
          3 * (((k + 1) * (2 * k + 3)) * ((k + 2) * (k + 2))) := by
        rw [nat_mul_assoc 3 (k + 1) (k + 2), nat_mul_assoc (3 * ((k + 1) * (k + 2))) (k + 2) (2 * k + 3)]
        rw [nat_mul_assoc 3 ((k + 1) * (k + 2)) ((k + 2) * (2 * k + 3))]
        apply congrArg (fun x => 3 * x)
        rw [nat_mul_assoc (k + 1) (k + 2) ((k + 2) * (2 * k + 3))]
        rw [Nat.mul_comm (k + 2) ((k + 2) * (2 * k + 3))]
        rw [nat_mul_assoc (k + 2) (2 * k + 3) (k + 2)]
        rw [nat_mul_left_comm (k + 2) (2 * k + 3) (k + 2)]
        rw [← nat_mul_assoc (k + 1) (2 * k + 3) ((k + 2) * (k + 2))]
      rw [hre, ha, hb]
      rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have m1 : 3 * (2 * (k * k) * (k * k)) = 6 * (k * k * k * k) := by
        rw [nat_mul_assoc 2 (k * k) (k * k), ← nat_mul_assoc 3 2 ((k * k) * (k * k))]
        rw [← nat_mul_assoc (k * k) k k]
      have m2 : 3 * (2 * (k * k) * (4 * k)) = 24 * (k * k * k) := by
        rw [nat_mul_assoc 2 (k * k) (4 * k), Nat.mul_comm (k * k) (4 * k)]
        rw [nat_mul_assoc 4 k (k * k), ← nat_mul_assoc 2 4 (k * (k * k))]
        rw [← nat_mul_assoc 3 (2 * 4) (k * (k * k)), ← nat_mul_assoc k k k]
      have m3 : 3 * (2 * (k * k) * 4) = 24 * (k * k) := by
        rw [Nat.mul_comm (2 * (k * k)) 4, ← nat_mul_assoc 4 2 (k * k), ← nat_mul_assoc 3 (4 * 2) (k * k)]
      have m4 : 3 * (5 * k * (k * k)) = 15 * (k * k * k) := by
        rw [nat_mul_assoc 5 k (k * k), ← nat_mul_assoc 3 5 (k * (k * k)), ← nat_mul_assoc k k k]
      have m5 : 3 * (5 * k * (4 * k)) = 60 * (k * k) := by
        rw [nat_mul_assoc 5 k (4 * k), nat_mul_left_comm k 4 k]
        rw [← nat_mul_assoc 5 4 (k * k), ← nat_mul_assoc 3 (5 * 4) (k * k)]
      have m6 : 3 * (5 * k * 4) = 60 * k := by
        rw [Nat.mul_comm (5 * k) 4, ← nat_mul_assoc 4 5 k, ← nat_mul_assoc 3 (4 * 5) k]
      have m7 : 3 * (3 * (k * k)) = 9 * (k * k) := by rw [← nat_mul_assoc]
      have m8 : 3 * (3 * (4 * k)) = 36 * k := by
        rw [← nat_mul_assoc 3 4 k, ← nat_mul_assoc 3 (3 * 4) k]
      have m9 : 3 * (3 * 4) = 36 := rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8, m9]
      let qd := k * k * k * k
      let cb := k * k * k
      let sq := k * k
      have c39 : 39 = 15 + 24 := rfl
      have c93 : 93 = 24 + 60 + 9 := rfl
      have c96 : 96 = 60 + 36 := rfl
      change ((6 * qd + 24 * cb + 24 * sq) + (15 * cb + 60 * sq + 60 * k)) + (9 * sq + 36 * k + 36) =
        6 * qd + 39 * cb + 93 * sq + 96 * k + 36
      rw [nat_add_4 (6 * qd + 24 * cb) (24 * sq) (15 * cb + 60 * sq) (60 * k)]
      rw [Nat.add_assoc (6 * qd) (24 * cb) (15 * cb + 60 * sq)]
      rw [← Nat.add_assoc (24 * cb) (15 * cb) (60 * sq)]
      rw [Nat.add_comm (24 * cb) (15 * cb), ← nat_add_mul 15 24 cb, ← c39]
      rw [← Nat.add_assoc (6 * qd) (39 * cb) (60 * sq)]
      rw [Nat.add_assoc (6 * qd + 39 * cb) (60 * sq) (24 * sq + 60 * k)]
      rw [← Nat.add_assoc (60 * sq) (24 * sq) (60 * k)]
      rw [Nat.add_comm (60 * sq) (24 * sq), ← nat_add_mul 24 60 sq]
      rw [← Nat.add_assoc (6 * qd + 39 * cb) ((24 + 60) * sq) (60 * k)]
      rw [Nat.add_assoc (6 * qd + 39 * cb + (24 + 60) * sq) (60 * k) (9 * sq + 36 * k + 36)]
      rw [Nat.add_assoc (9 * sq) (36 * k) 36]
      rw [nat_add_left_comm (60 * k) (9 * sq) (36 * k + 36)]
      rw [← Nat.add_assoc (6 * qd + 39 * cb + (24 + 60) * sq) (9 * sq) (60 * k + (36 * k + 36))]
      rw [Nat.add_assoc (6 * qd + 39 * cb) ((24 + 60) * sq) (9 * sq)]
      rw [← nat_add_mul (24 + 60) 9 sq, ← c93]
      rw [← Nat.add_assoc (60 * k) (36 * k) 36, ← nat_add_mul 60 36 k, ← c96]
      rw [← Nat.add_assoc (6 * qd + 39 * cb + 93 * sq) (96 * k) 36]
    have p5 : k * (2 * k + 1) =
        0 * (k * k * k * k) + 0 * (k * k * k) + 2 * (k * k) + 1 * k + 0 := by
      change k * (2 * k + 1) = ((0 * (k * k * k * k) + 0 * (k * k * k)) + 2 * (k * k)) + 1 * k + 0
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
      rw [Nat.mul_add, Nat.mul_one, Nat.one_mul, nat_mul_left_comm k 2 k, Nat.add_zero]
    rw [p1, p2, p3, p4, p5]
    rw [poly4_add 6 9 3 0 0 0 30 90 90 30 k]
    rw [poly4_add (6 + 0) (9 + 30) (3 + 90) (0 + 90) (0 + 30) 0 0 2 7 6 k]
    rw [poly4_add 6 39 93 96 36 0 0 2 1 0 k]

theorem ibn_al_haytham_sum_fourth_powers_universal (n : Nat) :
    (ibnHaythamScaleDenom * sumFourth n + n * (n + 1) * (2 * n + 1) =
      3 * n * (n + 1) * (2 * n + 1) * n * (n + 1)) ∧
    (30 * Int.ofNat (sumFourth n) =
      Int.ofNat n * Int.ofNat (n + 1) * Int.ofNat (2 * n + 1) *
        (3 * Int.ofNat n * Int.ofNat n + 3 * Int.ofNat n - 1)) := by
  have hnat := ibn_al_haytham_nat_cleared n
  refine ⟨hnat, ?_⟩
  have hcast : Int.ofNat (30 * sumFourth n + n * (n + 1) * (2 * n + 1)) =
      Int.ofNat (3 * n * (n + 1) * (2 * n + 1) * n * (n + 1)) := by rw [hnat]
  have hcast2 : 30 * Int.ofNat (sumFourth n) + Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) =
      3 * Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) * Int.ofNat n * (Int.ofNat n + 1) := hcast
  have hsub := int_eq_sub_of_add_eq hcast2
  change 30 * Int.ofNat (sumFourth n) =
      Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) *
        (3 * Int.ofNat n * Int.ofNat n + 3 * Int.ofNat n - 1)
  rw [hsub]
  generalize Int.ofNat n = x
  have hmul : (3 : Int) * x * (x + 1) * (2 * x + 1) * x * (x + 1) - x * (x + 1) * (2 * x + 1) =
      x * (x + 1) * (2 * x + 1) * (3 * x * (x + 1) - 1) := by
    rw [int_mul_sub, int_mul_one]
    have hre : x * (x + 1) * (2 * x + 1) * (3 * x * (x + 1)) =
        3 * x * (x + 1) * (2 * x + 1) * x * (x + 1) := by
      let P : Int := x * (x + 1) * (2 * x + 1)
      rw [int_mul_assoc 3 x (x + 1), int_mul_assoc 3 (x * (x + 1)) (2 * x + 1)]
      change P * (3 * (x * (x + 1))) = 3 * P * x * (x + 1)
      rw [int_mul_comm P (3 * (x * (x + 1)))]
      rw [int_mul_assoc 3 (x * (x + 1)) P, int_mul_comm (x * (x + 1)) P]
      rw [← int_mul_assoc 3 P (x * (x + 1)), ← int_mul_assoc (3 * P) x (x + 1)]
    rw [hre]
  have h3x : (3 : Int) * x * (x + 1) = 3 * x * x + 3 * x := by
    rw [int_mul_add, int_mul_one]
  rw [hmul, h3x]

-- ===========================================================================
-- Section 2: Al-Biruni Stereographic S^2 & Diagonal Obstruction (3 Theorems)
-- ===========================================================================

structure Vec3Z where
  x : Int
  y : Int
  z : Int

def stereoDen (u v d : Int) : Int := u * u + v * v + d * d

private def stU := pv 0
private def stV := pv 1
private def stD := pv 2
private def stSphereL :=
  paddE (paddE (pmulE (pmulE (pmulE (pk 2) stU) stD) (pmulE (pmulE (pk 2) stU) stD))
               (pmulE (pmulE (pmulE (pk 2) stV) stD) (pmulE (pmulE (pk 2) stV) stD)))
        (pmulE (psubE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD))
               (psubE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD)))
private def stDenE := paddE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD)

def asturlabSpherePt (u v d : Int) : Vec3Z :=
  ⟨2 * u * d, 2 * v * d, d * d - u * u - v * v⟩

private def astZL := psubE (psubE (pmulE stD stD) (pmulE stU stU)) (pmulE stV stV)
private def astSphL :=
  paddE (paddE (pmulE (pmulE (pmulE (pk 2) stU) stD) (pmulE (pmulE (pk 2) stU) stD))
               (pmulE (pmulE (pmulE (pk 2) stV) stD) (pmulE (pmulE (pk 2) stV) stD)))
        (pmulE astZL astZL)
private def astEquL := psubE (pmulE stD stD) (paddE (pmulE stU stU) (pmulE stV stV))

-- Theorem 20: Al-Biruni Kitab al-Isti'ab south-pole astrolabe S^2 invariant, cross-ratio r^2=(1-z)/(1+z), & Tahdid dip secant bound
theorem biruni_asturlab_stereographic_sphere_invariant (u v d R h : Int)
    (hd : d ≠ 0) (hR : 0 < R) (hh : 0 < h) :
    (asturlabSpherePt u v d).x * (asturlabSpherePt u v d).x +
      (asturlabSpherePt u v d).y * (asturlabSpherePt u v d).y +
      (asturlabSpherePt u v d).z * (asturlabSpherePt u v d).z =
      stereoDen u v d * stereoDen u v d ∧
    0 < stereoDen u v d + (asturlabSpherePt u v d).z ∧
    (u * u + v * v) * (stereoDen u v d + (asturlabSpherePt u v d).z) =
      (d * d) * (stereoDen u v d - (asturlabSpherePt u v d).z) ∧
    (u * u + v * v = d * d → (asturlabSpherePt u v d).z = 0) ∧
    (u * u + v * v < d * d → 0 < (asturlabSpherePt u v d).z) ∧
    ((R + h) * (R + h) - R * R = h * (2 * R + h)) ∧
    2 * R * h < (R + h) * (R + h) - R * R ∧
    R * R < (R + h) * (R + h) ∧
    0 < biruniTokens := by
  let envB : Nat → Int := fun i => match i with | 0 => u | 1 => v | 2 => d | _ + 3 => 0
  have hsph : (asturlabSpherePt u v d).x * (asturlabSpherePt u v d).x +
      (asturlabSpherePt u v d).y * (asturlabSpherePt u v d).y +
      (asturlabSpherePt u v d).z * (asturlabSpherePt u v d).z =
      stereoDen u v d * stereoDen u v d := by
    unfold asturlabSpherePt stereoDen
    exact ring_id envB astSphL (pmulE stDenE stDenE) rfl
  have hden_add : stereoDen u v d + (asturlabSpherePt u v d).z = 2 * (d * d) := by
    unfold stereoDen asturlabSpherePt
    exact ring_id envB (paddE stDenE astZL) (pmulE (pk 2) (pmulE stD stD)) rfl
  have hden_add_pos : 0 < stereoDen u v d + (asturlabSpherePt u v d).z := by
    rw [hden_add]
    exact int_mul_pos (int_lt_of_sub_succ (k := 1) rfl) (int_sq_pos_of_ne_zero hd)
  have hcross : (u * u + v * v) * (stereoDen u v d + (asturlabSpherePt u v d).z) =
      (d * d) * (stereoDen u v d - (asturlabSpherePt u v d).z) := by
    unfold stereoDen asturlabSpherePt
    exact ring_id envB
      (pmulE (paddE (pmulE stU stU) (pmulE stV stV)) (paddE stDenE astZL))
      (pmulE (pmulE stD stD) (psubE stDenE astZL)) rfl
  have hzre : (asturlabSpherePt u v d).z = d * d - (u * u + v * v) := by
    unfold asturlabSpherePt
    exact ring_id envB astZL astEquL rfl
  have heq : u * u + v * v = d * d → (asturlabSpherePt u v d).z = 0 := by
    intro hbal; rw [hzre, hbal, int_sub_eq_add_neg, int_add_right_neg]
  have hnorth : u * u + v * v < d * d → 0 < (asturlabSpherePt u v d).z := by
    intro hlt; rw [hzre]; exact int_sub_pos_of_lt hlt
  let envH : Nat → Int := fun i => match i with | 0 => R | 1 => h | _ + 2 => 0
  have hdip : (R + h) * (R + h) - R * R = h * (2 * R + h) :=
    ring_id envH (psubE (pmulE (paddE (pv 0) (pv 1)) (paddE (pv 0) (pv 1))) (pmulE (pv 0) (pv 0)))
                 (pmulE (pv 1) (paddE (pmulE (pk 2) (pv 0)) (pv 1))) rfl
  have hdipgt : 2 * R * h < (R + h) * (R + h) - R * R := by
    apply int_lt_of_sub_pos
    have hdiff : ((R + h) * (R + h) - R * R) - 2 * R * h = h * h :=
      ring_id envH (psubE (psubE (pmulE (paddE (pv 0) (pv 1)) (paddE (pv 0) (pv 1))) (pmulE (pv 0) (pv 0)))
                          (pmulE (pmulE (pk 2) (pv 0)) (pv 1)))
                   (pmulE (pv 1) (pv 1)) rfl
    rw [hdiff]
    exact int_mul_pos hh hh
  have hR_lt : R * R < (R + h) * (R + h) := by
    apply int_lt_of_sub_pos
    rw [hdip]
    have h2R : 0 < 2 * R := int_mul_pos (int_lt_of_sub_succ (k := 1) rfl) hR
    have h2Rh : 0 < 2 * R + h := by
      have hz0 : (0 : Int) ≤ h := by
        rcases int_lt_elim hh with ⟨k, hk⟩
        apply int_le_of_sub_ofNat (k := k + 1)
        exact hk
      have hs := int_add_lt_of_lt_of_le h2R hz0
      rw [int_add_zero] at hs
      exact hs
    exact int_mul_pos hh h2Rh
  exact ⟨hsph, hden_add_pos, hcross, heq, hnorth, hdip, hdipgt, hR_lt, Nat.zero_lt_succ 15906⟩

private def cirA := pv 0
private def cirB := pv 1
private def cirC := pv 2
private def cirD := pv 3
private def cirU := pv 4
private def cirV := pv 5
private def cirR2 := paddE (pmulE cirU cirU) (pmulE cirV cirV)
private def cirDen := paddE (paddE (pk 1) (pmulE cirU cirU)) (pmulE cirV cirV)
private def cirPlaneLHS :=
  psubE (pmulE cirD cirDen)
        (paddE (paddE (pmulE cirA (pmulE (pk 2) cirU)) (pmulE cirB (pmulE (pk 2) cirV)))
               (pmulE cirC (psubE (pk 1) cirR2)))
private def cirQuad :=
  paddE (psubE (psubE (pmulE (paddE cirC cirD) cirR2) (pmulE (pmulE (pk 2) cirA) cirU))
               (pmulE (pmulE (pk 2) cirB) cirV))
        (psubE cirD cirC)
private def cirCompleteL :=
  paddE (pmulE (psubE (pmulE (paddE cirC cirD) cirU) cirA) (psubE (pmulE (paddE cirC cirD) cirU) cirA))
        (pmulE (psubE (pmulE (paddE cirC cirD) cirV) cirB) (psubE (pmulE (paddE cirC cirD) cirV) cirB))
private def cirCompleteR :=
  paddE (pmulE (paddE cirC cirD) cirQuad)
        (psubE (paddE (paddE (pmulE cirA cirA) (pmulE cirB cirB)) (pmulE cirC cirC)) (pmulE cirD cirD))

-- Theorem 21: Al-Biruni stereographic circle/line preservation & planar rim conformal collapse
theorem biruni_stereographic_circle_line_and_rim_blowup (A B C D u v R : Int) :
    (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
      D * (1 + u * u + v * v) - (A * (2 * u) + B * (2 * v) + C * (1 - (u * u + v * v))) ∧
    ((C + D) * u - A) * ((C + D) * u - A) + ((C + D) * v - B) * ((C + D) * v - B) =
      (C + D) * ((C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C)) +
        (A * A + B * B + C * C - D * D) ∧
    (C + D = 0 → (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
      -(2 * A * u + 2 * B * v + 2 * C)) ∧
    (R * R ≤ u * u + v * v → (1 + R * R) * (1 + R * R) ≤ (1 + u * u + v * v) * (1 + u * u + v * v)) := by
  let envC : Nat → Int := fun i =>
    match i with | 0 => A | 1 => B | 2 => C | 3 => D | 4 => u | 5 => v | _ + 6 => 0
  have h1 : (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
      D * (1 + u * u + v * v) - (A * (2 * u) + B * (2 * v) + C * (1 - (u * u + v * v))) :=
    ring_id envC cirQuad cirPlaneLHS rfl
  have h2 : ((C + D) * u - A) * ((C + D) * u - A) + ((C + D) * v - B) * ((C + D) * v - B) =
      (C + D) * ((C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C)) +
        (A * A + B * B + C * C - D * D) :=
    ring_id envC cirCompleteL cirCompleteR rfl
  have hline : C + D = 0 →
      (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
        -(2 * A * u + 2 * B * v + 2 * C) := by
    intro hcd
    rw [hcd, int_zero_mul]
    have hdmc : D = -C := by
      have t := congrArg (· - C) hcd
      have r : C + D - C = D := ring_id envC (psubE (paddE cirC cirD) cirC) cirD rfl
      have r2 : 0 - C = -C := int_zero_sub C
      rw [r, r2] at t; exact t
    rw [hdmc]
    exact ring_id envC
      (paddE (psubE (psubE (pk 0) (pmulE (pmulE (pk 2) cirA) cirU)) (pmulE (pmulE (pk 2) cirB) cirV))
             (psubE (pnegE cirC) cirC))
      (pnegE (paddE (paddE (pmulE (pmulE (pk 2) cirA) cirU) (pmulE (pmulE (pk 2) cirB) cirV)) (pmulE (pk 2) cirC))) rfl
  have hrim : R * R ≤ u * u + v * v → (1 + R * R) * (1 + R * R) ≤ (1 + u * u + v * v) * (1 + u * u + v * v) := by
    intro hle
    have h1le : 1 + R * R ≤ 1 + u * u + v * v := by
      rcases int_le_elim hle with ⟨k, hk⟩
      apply int_le_of_sub_ofNat (k := k)
      let envR : Nat → Int := fun i => match i with | 0 => R * R | 1 => u * u + v * v | _ + 2 => 0
      have hr2 : (1 + (u * u + v * v)) - (1 + R * R) = (u * u + v * v) - R * R :=
        ring_id envR (psubE (paddE (pk 1) (pv 1)) (paddE (pk 1) (pv 0))) (psubE (pv 1) (pv 0)) rfl
      rw [int_add_assoc 1 (u * u) (v * v), hr2, hk]
    have ha_nn : 0 ≤ 1 + R * R := by
      rcases int_le_elim (int_sq_nonneg R) with ⟨k, hk⟩
      apply int_le_of_sub_ofNat (k := 1 + k)
      rw [int_sub_zero] at hk
      rw [int_sub_zero]
      have hrr : R * R = Int.ofNat k := hk
      rw [hrr]
      rfl
    have hb_nn : 0 ≤ 1 + u * u + v * v := by
      rcases int_le_elim (int_add_nonneg (int_sq_nonneg u) (int_sq_nonneg v)) with ⟨k, hk⟩
      apply int_le_of_sub_ofNat (k := 1 + k)
      rw [int_sub_zero] at hk
      rw [int_sub_zero, int_add_assoc, hk]
      rfl
    rcases int_le_elim h1le with ⟨kd, hkd⟩
    rcases int_le_elim (int_add_nonneg hb_nn ha_nn) with ⟨ks, hks⟩
    rw [int_sub_zero] at hks
    apply int_le_of_sub_ofNat (k := kd * ks)
    let envS : Nat → Int := fun i => match i with | 0 => 1 + R * R | 1 => 1 + u * u + v * v | _ + 2 => 0
    have hfac : (1 + u * u + v * v) * (1 + u * u + v * v) - (1 + R * R) * (1 + R * R) =
        ((1 + u * u + v * v) - (1 + R * R)) * ((1 + u * u + v * v) + (1 + R * R)) :=
      ring_id envS (psubE (pmulE (pv 1) (pv 1)) (pmulE (pv 0) (pv 0)))
        (pmulE (psubE (pv 1) (pv 0)) (paddE (pv 1) (pv 0))) rfl
    rw [hfac, hkd, hks]
    rfl
  exact ⟨h1, h2, hline, hrim⟩

-- 2-adic infinite descent for Ibn Sina vs Al-Biruni diagonal c^2 = 2 a^2 impossibility
private theorem nat_div2_or_odd (x : Nat) : ∃ q : Nat, x = 2 * q ∨ x = 2 * q + 1 := by
  induction x with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    rcases ih with ⟨q, hq | hq⟩
    · exact ⟨q, Or.inr (by rw [hq])⟩
    · refine ⟨q + 1, Or.inl ?_⟩
      rw [hq]; change 2 * q + 2 = 2 * (q + 1)
      rw [Nat.mul_add, Nat.mul_one]

private def natIsEven : Nat → Bool
  | 0 => true
  | .succ 0 => false
  | .succ (.succ n) => natIsEven n

private theorem natIsEven_two_mul (n : Nat) : natIsEven (2 * n) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hs : 2 * (k + 1) = (2 * k) + 2 := by rw [Nat.mul_add, Nat.mul_one]
    rw [hs]
    exact ih

private theorem natIsEven_two_mul_add_one (n : Nat) : natIsEven (2 * n + 1) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hs : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc]
    rw [hs]
    exact ih

private theorem nat_two_mul_sq_ne_odd (a q : Nat) : 2 * (a * a) ≠ 2 * (2 * q * q + 2 * q) + 1 := by
  intro h
  have hev := congrArg natIsEven h
  rw [natIsEven_two_mul, natIsEven_two_mul_add_one] at hev
  cases hev

private theorem nat_mul_two_cancel_left {x y : Nat} (h : 2 * x = 2 * y) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ k => cases h
  | succ m ih =>
    cases y with
    | zero => cases h
    | succ k => exact congrArg Nat.succ (ih (Nat.succ.inj (Nat.succ.inj h)))

private theorem nat_sq_eq_double_descent : ∀ n c a : Nat, c + a ≤ n → c * c = 2 * (a * a) → a = 0 ∧ c = 0 := by
  intro n
  induction n with
  | zero =>
    intro c a hle _
    cases c with
    | zero =>
      cases a with
      | zero => exact ⟨rfl, rfl⟩
      | succ m => rw [Nat.zero_add] at hle; cases hle
    | succ m =>
      change (m + 1) + a ≤ 0 at hle
      rw [nat_succ_add] at hle
      cases hle
  | succ k ih =>
    intro c a hle heq
    rcases nat_div2_or_odd c with ⟨q, hq | hq⟩
    · cases q with
      | zero =>
        rw [hq] at heq
        have ha2 : a * a = 0 := (nat_mul_two_cancel_left (x := a * a) (y := 0) heq.symm)
        cases a with
        | zero => exact ⟨rfl, hq⟩
        | succ m =>
          have hp := nat_mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ m)
          rw [ha2] at hp; cases hp
      | succ r =>
        have hqlt : (r + 1) < c := by
          rw [hq]
          have h2 : 2 * (r + 1) = (r + 1) + (r + 1) := by
            rw [Nat.succ_mul, Nat.one_mul]
          rw [h2]
          change (r + 1) + 1 ≤ (r + 1) + (r + 1)
          exact Nat.add_le_add_left (Nat.zero_lt_succ r) (r + 1)
        have hsumlt : (r + 1) + a ≤ k := by
          have t := Nat.add_le_add_right hqlt a
          change ((r + 1) + 1) + a ≤ c + a at t
          rw [nat_succ_add] at t
          exact Nat.le_of_succ_le_succ (Nat.le_trans t hle)
        have h4q : c * c = 2 * (2 * ((r + 1) * (r + 1))) := by
          rw [hq]
          let eN : Nat → Int := fun _ => Int.ofNat (r + 1)
          exact Int.ofNat.inj (ring_id eN
            (pmulE (pmulE (pk 2) (pv 0)) (pmulE (pk 2) (pv 0)))
            (pmulE (pk 2) (pmulE (pk 2) (pmulE (pv 0) (pv 0)))) rfl)
        rw [h4q] at heq
        have ha2 : a * a = 2 * ((r + 1) * (r + 1)) := (nat_mul_two_cancel_left heq).symm
        rcases ih a (r + 1) (by rw [Nat.add_comm]; exact hsumlt) ha2 with ⟨hr0, _⟩
        cases hr0
    · exfalso
      have hc2 : c * c = 2 * (2 * q * q + 2 * q) + 1 := by
        rw [hq]
        let eN : Nat → Int := fun _ => Int.ofNat q
        exact Int.ofNat.inj (ring_id eN
          (pmulE (paddE (pmulE (pk 2) (pv 0)) (pk 1)) (paddE (pmulE (pk 2) (pv 0)) (pk 1)))
          (paddE (pmulE (pk 2) (paddE (pmulE (pmulE (pk 2) (pv 0)) (pv 0)) (pmulE (pk 2) (pv 0)))) (pk 1)) rfl)
      rw [hc2] at heq
      exact nat_two_mul_sq_ne_odd a q heq.symm

-- Theorem 22: Ibn Sina vs Al-Biruni flat Z^2 diagonal sqrt(2) rational obstruction vs 3-4-5 circle triple
theorem biruni_ibn_sina_flat_diagonal_2_to_1_obstruction (a c : Nat) :
    (c * c = 2 * (a * a) → a = 0 ∧ c = 0) ∧
    (∀ x y : Int, y * y = 2 * (x * x) → x = 0 ∧ y = 0) ∧
    (3 : Nat) * 3 + 4 * 4 = 5 * 5 ∧
    (5 : Nat) * 5 + 12 * 12 = 13 * 13 := by
  have hnat : c * c = 2 * (a * a) → a = 0 ∧ c = 0 :=
    fun h => nat_sq_eq_double_descent (c + a) c a (Nat.le.refl) h
  have hint : ∀ x y : Int, y * y = 2 * (x * x) → x = 0 ∧ y = 0 := by
    intro x y h
    have natSq : ∀ z : Int, ∃ n : Nat, z * z = Int.ofNat (n * n) ∧ (n = 0 → z = 0) := by
      intro z
      cases z with
      | ofNat m => exact ⟨m, rfl, fun hm => by rw [hm]; rfl⟩
      | negSucc m =>
        refine ⟨m + 1, ?_, fun hm => by cases hm⟩
        have hn : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
        rw [hn, int_neg_mul, int_mul_neg, int_neg_neg]; rfl
    rcases natSq x with ⟨nx, hx1, hx0⟩
    rcases natSq y with ⟨ny, hy1, hy0⟩
    rw [hx1, hy1] at h
    have hne : ny * ny = 2 * (nx * nx) := Int.ofNat.inj h
    rcases nat_sq_eq_double_descent (ny + nx) ny nx (Nat.le.refl) hne with ⟨hnx, hny⟩
    exact ⟨hx0 hnx, hy0 hny⟩
  exact ⟨hnat, hint, rfl, rfl⟩

-- ===========================================================================
-- Section 3: Girih Ring, Rational Chords & Al-Tusi Couple (3 Theorems)
-- ===========================================================================

structure ZPhi where
  a : Int
  b : Int

def ZPhi.zero : ZPhi := { a := 0, b := 0 }
def ZPhi.one : ZPhi := { a := 1, b := 0 }
def ZPhi.two : ZPhi := { a := 2, b := 0 }
def ZPhi.phi : ZPhi := { a := 0, b := 1 }
def ZPhi.phiInv : ZPhi := { a := -1, b := 1 }

def ZPhi.add (u v : ZPhi) : ZPhi :=
  { a := u.a + v.a, b := u.b + v.b }

def ZPhi.neg (u : ZPhi) : ZPhi :=
  { a := -u.a, b := -u.b }

def ZPhi.sub (u v : ZPhi) : ZPhi :=
  { a := u.a - v.a, b := u.b - v.b }

def ZPhi.mul (u v : ZPhi) : ZPhi :=
  { a := u.a * v.a + u.b * v.b
    b := u.a * v.b + u.b * v.a + u.b * v.b }

def ZPhi.scale (k : Int) (u : ZPhi) : ZPhi :=
  { a := k * u.a, b := k * u.b }

structure Q4ZPhi where
  w : ZPhi
  x : ZPhi
  y : ZPhi
  z : ZPhi

def signs2 : List Int := [-1, 1]

def v120StratumAxis : List Q4ZPhi :=
  let s2 := fun (s : Int) => ({ a := 2 * s, b := 0 } : ZPhi)
  let z := ZPhi.zero
  [ { w := s2 1, x := z, y := z, z := z }
  , { w := s2 (-1), x := z, y := z, z := z }
  , { w := z, x := s2 1, y := z, z := z }
  , { w := z, x := s2 (-1), y := z, z := z }
  , { w := z, x := z, y := s2 1, z := z }
  , { w := z, x := z, y := s2 (-1), z := z }
  , { w := z, x := z, y := z, z := s2 1 }
  , { w := z, x := z, y := z, z := s2 (-1) } ]

def v120StratumHypercube : List Q4ZPhi :=
  signs2.flatMap fun sw =>
    signs2.flatMap fun sx =>
      signs2.flatMap fun sy =>
        signs2.map fun sz =>
          { w := { a := sw, b := 0 }
            x := { a := sx, b := 0 }
            y := { a := sy, b := 0 }
            z := { a := sz, b := 0 } }

def evenPermApply (idx : Nat) (a b c d : ZPhi) : Q4ZPhi :=
  match idx with
  | 0  => { w := a, x := b, y := c, z := d }
  | 1  => { w := a, x := c, y := d, z := b }
  | 2  => { w := a, x := d, y := b, z := c }
  | 3  => { w := b, x := a, y := d, z := c }
  | 4  => { w := b, x := c, y := a, z := d }
  | 5  => { w := b, x := d, y := c, z := a }
  | 6  => { w := c, x := a, y := b, z := d }
  | 7  => { w := c, x := b, y := d, z := a }
  | 8  => { w := c, x := d, y := a, z := b }
  | 9  => { w := d, x := a, y := c, z := b }
  | 10 => { w := d, x := b, y := a, z := c }
  | _  => { w := d, x := c, y := b, z := a }

def v120GoldenPerm (pid : Nat) : List Q4ZPhi :=
  signs2.flatMap fun s0 =>
    signs2.flatMap fun s1 =>
      signs2.map fun s2 =>
        evenPermApply pid
          { a := 0, b := s0 }
          { a := s1, b := 0 }
          { a := -s2, b := s2 }
          ZPhi.zero

def v120GoldenA : List Q4ZPhi := [0, 1, 2].flatMap v120GoldenPerm
def v120GoldenB : List Q4ZPhi := [3, 4, 5].flatMap v120GoldenPerm
def v120GoldenC : List Q4ZPhi := [6, 7, 8].flatMap v120GoldenPerm
def v120GoldenD : List Q4ZPhi := [9, 10, 11].flatMap v120GoldenPerm

def v120StratumGolden : List Q4ZPhi :=
  v120GoldenA ++ v120GoldenB ++ v120GoldenC ++ v120GoldenD

def v120Verts : List Q4ZPhi :=
  v120StratumAxis ++ v120StratumHypercube ++ v120StratumGolden

def pl (c : Int) : PExpr := PExpr.lit c
def pa (x y : PExpr) : PExpr := PExpr.add x y
def ps (x y : PExpr) : PExpr := PExpr.sub x y
def pm (x y : PExpr) : PExpr := PExpr.mul x y
def pn (x : PExpr) : PExpr := PExpr.neg x

def e24CA := ps (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4))
def e24SA := pa (pm (pv 2) (pv 3)) (pm (pv 1) (pv 4))
def e24CB := pa (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4))
def e24SB := ps (pm (pv 2) (pv 3)) (pm (pv 1) (pv 4))
def e24NLR := pm (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2)))
                 (pa (pm (pv 3) (pv 3)) (pm (pv 4) (pv 4)))
def e24LhsA := pa (pm e24CA e24CA) (pm e24SA e24SA)
def e24LhsB := pa (pm e24CB e24CB) (pm e24SB e24SB)

-- Theorem 22: Girih decagonal strapwork ring (1/2)Z[phi] Chebyshev closure & V120 coordinate bridge
theorem heritage_girih_half_zphi_closure_and_v120_bridge :
    let c0 : ZPhi := { a := 2, b := 0 }
    let c1 : ZPhi := { a := 0, b := 1 }
    let c2 : ZPhi := { a := -1, b := 1 }
    let c3 : ZPhi := { a := 1, b := -1 }
    let c4 : ZPhi := { a := 0, b := -1 }
    let c5 : ZPhi := { a := -2, b := 0 }
    ZPhi.mul c1 c1 = ZPhi.add c2 c0 ∧
    ZPhi.mul c1 c2 = ZPhi.add c3 c1 ∧
    ZPhi.mul c1 c3 = ZPhi.add c4 c2 ∧
    ZPhi.mul c1 c4 = ZPhi.add c5 c3 ∧
    v120Verts.all (fun v =>
      let ok := fun (z : ZPhi) =>
        (intCmp z.a (-2) || intCmp z.a (-1) || intCmp z.a 0 ||
         intCmp z.a 1 || intCmp z.a 2) &&
        (intCmp z.b (-1) || intCmp z.b 0 || intCmp z.b 1)
      ok v.w && ok v.x && ok v.y && ok v.z) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact list_all_chunks6 v120StratumAxis v120StratumHypercube
    v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl

-- Theorem 23: Jamshid al-Kashi (1427 CE) rationalized chord-doubling & cubic fixed-point contraction (1/225 sexagesimal & 1/625)
theorem heritage_kashi_rational_chord_and_cubic_contraction (R c s x y B : Int)
    (hcirc : c * c + s * s = R * R)
    (hx : x * x ≤ B * B) (hy : y * y ≤ B * B) :
    (2 * R * R - 2 * R * c) * (2 * R * R + 2 * R * c) = (2 * R * s) * (2 * R * s) ∧
    (4 * x * x * x - 4 * y * y * y) = 4 * (x - y) * (x * x + x * y + y * y) ∧
    2 * (x * x + x * y + y * y) ≤ 6 * (B * B) ∧
    kashiContractionDen * (4 * 3 * kashiBoundB * kashiBoundB) = 3 * kashiSexagesimalR * kashiSexagesimalR ∧
    625 * (4 * 3 * 1 * 1) = 3 * 50 * 50 := by
  let env : Nat → Int := fun | 0 => R | 1 => c | 2 => s | 3 => x | 4 => y | _ => B
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · have h1 : (2 * R * R - 2 * R * c) * (2 * R * R + 2 * R * c) =
              4 * R * R * (R * R - c * c) :=
      poly_eq env
        (pm (ps (pm (pm (pl 2) (pv 0)) (pv 0)) (pm (pm (pl 2) (pv 0)) (pv 1)))
            (pa (pm (pm (pl 2) (pv 0)) (pv 0)) (pm (pm (pl 2) (pv 0)) (pv 1))))
        (pm (pm (pm (pl 4) (pv 0)) (pv 0)) (ps (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1)))) rfl
    have h2 : R * R - c * c = s * s := by
      rw [← hcirc]
      exact poly_eq env
        (ps (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2))) (pm (pv 1) (pv 1)))
        (pm (pv 2) (pv 2)) rfl
    rw [h1, h2]
    exact poly_eq env
      (pm (pm (pm (pl 4) (pv 0)) (pv 0)) (pm (pv 2) (pv 2)))
      (pm (pm (pm (pl 2) (pv 0)) (pv 2)) (pm (pm (pl 2) (pv 0)) (pv 2))) rfl
  · exact poly_eq env
      (ps (pm (pm (pm (pl 4) (pv 3)) (pv 3)) (pv 3))
          (pm (pm (pm (pl 4) (pv 4)) (pv 4)) (pv 4)))
      (pm (pm (pl 4) (ps (pv 3) (pv 4)))
          (pa (pa (pm (pv 3) (pv 3)) (pm (pv 3) (pv 4))) (pm (pv 4) (pv 4)))) rfl
  · apply int_le_of_sub_nonneg
    have hdecomp : 6 * (B * B) - 2 * (x * x + x * y + y * y) =
        3 * (B * B - x * x) + 3 * (B * B - y * y) + (x - y) * (x - y) :=
      poly_eq env
        (ps (pm (pl 6) (pm (pv 5) (pv 5)))
            (pm (pl 2) (pa (pa (pm (pv 3) (pv 3)) (pm (pv 3) (pv 4))) (pm (pv 4) (pv 4)))))
        (pa (pa (pm (pl 3) (ps (pm (pv 5) (pv 5)) (pm (pv 3) (pv 3))))
                (pm (pl 3) (ps (pm (pv 5) (pv 5)) (pm (pv 4) (pv 4)))))
            (pm (ps (pv 3) (pv 4)) (ps (pv 3) (pv 4)))) rfl
    rw [hdecomp]
    have hx_nn : 0 ≤ B * B - x * x := by
      rcases int_le_elim hx with ⟨k, hk⟩
      exact int_le_of_sub_ofNat (k := k)
        (by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; exact hk)
    have hy_nn : 0 ≤ B * B - y * y := by
      rcases int_le_elim hy with ⟨k, hk⟩
      exact int_le_of_sub_ofNat (k := k)
        (by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; exact hk)
    have h3x : 0 ≤ 3 * (B * B - x * x) := by
      rcases int_le_elim hx_nn with ⟨k, hk⟩
      rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk
      rw [hk]
      exact int_le_of_sub_ofNat (k := 3 * k)
        (by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl)
    have h3y : 0 ≤ 3 * (B * B - y * y) := by
      rcases int_le_elim hy_nn with ⟨k, hk⟩
      rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk
      rw [hk]
      exact int_le_of_sub_ofNat (k := 3 * k)
        (by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl)
    exact int_add_nonneg (int_add_nonneg h3x h3y) (int_sq_nonneg (x - y))

-- Theorem 24: Nasir al-Din al-Tusi (1261 CE) counter-rotating rolling-circle rectilinear trajectory & SO(2)xSO(2) -> SU(2)_L x SU(2)_R isoclinic split
theorem heritage_tusi_couple_sum_difference_and_isoclinic_bridge (R cL sL cR sR : Int) :
    let xTusi := R * cL + R * cL
    let yTusi := R * sL + R * (-sL)
    let cA := cL * cR - sL * sR
    let sA := sL * cR + cL * sR
    let cB := cL * cR + sL * sR
    let sB := sL * cR - cL * sR
    (yTusi = 0) ∧
    (xTusi * xTusi + yTusi * yTusi + (2 * R * sL) * (2 * R * sL) =
      4 * (R * R) * (cL * cL + sL * sL)) ∧
    (xTusi * xTusi ≤ 4 * (R * R) * (cL * cL + sL * sL)) ∧
    cA * cA + sA * sA = (cL * cL + sL * sL) * (cR * cR + sR * sR) ∧
    cB * cB + sB * sB = (cL * cL + sL * sL) * (cR * cR + sR * sR) ∧
    cA + cB = 2 * cL * cR ∧
    cB - cA = 2 * sL * sR ∧
    sA + sB = 2 * sL * cR ∧
    sA - sB = 2 * cL * sR := by
  let env : Nat → Int := fun | 0 => R | 1 => cL | 2 => sL | 3 => cR | _ => sR
  have hy0 : R * sL + R * (-sL) = 0 :=
    poly_eq env (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pn (pv 2)))) (pl 0) rfl
  have hrect : (R * cL + R * cL) * (R * cL + R * cL) +
      (R * sL + R * (-sL)) * (R * sL + R * (-sL)) + (2 * R * sL) * (2 * R * sL) =
      4 * (R * R) * (cL * cL + sL * sL) :=
    poly_eq env
      (pa (pa (pm (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))) (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))))
              (pm (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pn (pv 2)))) (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pn (pv 2))))))
          (pm (pm (pm (pl 2) (pv 0)) (pv 2)) (pm (pm (pl 2) (pv 0)) (pv 2))))
      (pm (pm (pl 4) (pm (pv 0) (pv 0))) (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2)))) rfl
  refine ⟨hy0, hrect, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply int_le_of_sub_nonneg
    have hdiff : 4 * (R * R) * (cL * cL + sL * sL) - (R * cL + R * cL) * (R * cL + R * cL) =
        (2 * R * sL) * (2 * R * sL) :=
      poly_eq env
        (ps (pm (pm (pl 4) (pm (pv 0) (pv 0))) (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2))))
            (pm (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))) (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1)))))
        (pm (pm (pm (pl 2) (pv 0)) (pv 2)) (pm (pm (pl 2) (pv 0)) (pv 2))) rfl
    rw [hdiff]
    exact int_sq_nonneg (2 * R * sL)
  · exact poly_eq env e24LhsA e24NLR rfl
  · exact poly_eq env e24LhsB e24NLR rfl
  · exact poly_eq env (pa e24CA e24CB) (pm (pm (pl 2) (pv 1)) (pv 3)) rfl
  · exact poly_eq env (ps e24CB e24CA) (pm (pm (pl 2) (pv 2)) (pv 4)) rfl
  · exact poly_eq env (pa e24SA e24SB) (pm (pm (pl 2) (pv 2)) (pv 3)) rfl
  · exact poly_eq env (ps e24SA e24SB) (pm (pm (pl 2) (pv 1)) (pv 4)) rfl

-- ===========================================================================
-- Section 4: Al-Khwarizmi Group Completion & Base-60 Carry (3 Theorems)
-- ===========================================================================

def zAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => zAt xs k

def zadd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zadd xs ys

def zneg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: zneg xs

def zsub (xs ys : List Int) : List Int := zadd xs (zneg ys)

private theorem zAt_zadd (xs ys : List Int) (k : Nat) : zAt (zadd xs ys) k = zAt xs k + zAt ys k := by
  induction xs generalizing ys k with
  | nil =>
    change zAt ys k = 0 + zAt ys k
    rw [int_zero_add]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change zAt (x :: xs) k = zAt (x :: xs) k + 0
      rw [int_add_zero]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

private theorem zAt_zneg (xs : List Int) (k : Nat) : zAt (zneg xs) k = -(zAt xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

def natDivModAux : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, a, _, q => (q, a)
  | f + 1, a, b, q =>
    match decide (b ≤ a) with
    | true => natDivModAux f (a - b) b (q + 1)
    | false => (q, a)

def natDivMod (a b : Nat) : Nat × Nat := natDivModAux (a + 1) a b 0

private theorem natDivModAux_spec :
    ∀ f a b q : Nat, 0 < b → a < f →
      let qr := natDivModAux f a b q
      qr.1 * b + qr.2 = q * b + a ∧ qr.2 < b := by
  intro f
  induction f with
  | zero =>
    intro a _ _ _ haf
    exact absurd haf (Nat.not_lt_zero _)
  | succ f ih =>
    intro a b q hb haf
    unfold natDivModAux
    cases hdec : decide (b ≤ a)
    · have hnot : ¬ (b ≤ a) := fun hle => by
        have ht : decide (b ≤ a) = true := decide_eq_true hle
        rw [ht] at hdec
        cases hdec
      exact ⟨rfl, nat_lt_of_not_le hnot⟩
    · have hle : b ≤ a := of_decide_eq_true hdec
      have hlt_sub : a - b < a := nat_sub_lt_of_pos_le hb hle
      have hlt_f : a - b < f := nat_le_trans hlt_sub (Nat.le_of_succ_le_succ haf)
      have hrec := ih (a - b) b (q + 1) hb hlt_f
      refine ⟨?_, hrec.2⟩
      rw [hrec.1, nat_add_mul q 1 b, Nat.one_mul, Nat.add_assoc, nat_add_sub_of_le hle]

-- Theorem 20: Al-Khwarizmi al-Jabr wa-l-Muqabala Group-Completion Equivalence
theorem khwarizmi_al_jabr_muqabala_group_completion_iff
    (a b c d : Nat) (rp rn sp sn : List Int) :
    (ofPair a b = ofPair c d ↔ a + d = c + b) ∧
    ((∀ k : Nat, zAt (zsub rp rn) k = zAt (zsub sp sn) k) ↔
     (∀ k : Nat, zAt (zadd rp sn) k = zAt (zadd sp rn) k)) := by
  refine ⟨⟨ofPair_cross_of_eq, ofPair_eq_of_cross⟩, ?_⟩
  constructor
  · intro h k
    have hk := h k
    rw [zsub, zsub, zAt_zadd, zAt_zadd, zAt_zneg, zAt_zneg] at hk
    have hadd : (zAt rp k + -(zAt rn k)) + (zAt rn k + zAt sn k) =
        (zAt sp k + -(zAt sn k)) + (zAt rn k + zAt sn k) := congrArg (· + (zAt rn k + zAt sn k)) hk
    rw [int_add_assoc (zAt rp k) (-(zAt rn k)) (zAt rn k + zAt sn k),
        ← int_add_assoc (-(zAt rn k)) (zAt rn k) (zAt sn k),
        int_add_left_neg (zAt rn k), int_zero_add] at hadd
    rw [int_add_comm (zAt rn k) (zAt sn k),
        int_add_assoc (zAt sp k) (-(zAt sn k)) (zAt sn k + zAt rn k),
        ← int_add_assoc (-(zAt sn k)) (zAt sn k) (zAt rn k),
        int_add_left_neg (zAt sn k), int_zero_add] at hadd
    rw [zAt_zadd, zAt_zadd]
    exact hadd
  · intro h k
    have hk := h k
    rw [zAt_zadd, zAt_zadd] at hk
    have hL : (zAt rp k + zAt sn k) + (-(zAt rn k) + -(zAt sn k)) = zAt rp k + -(zAt rn k) := by
      rw [int_add_comm (-(zAt rn k)) (-(zAt sn k)),
          int_add_assoc (zAt rp k) (zAt sn k) (-(zAt sn k) + -(zAt rn k)),
          ← int_add_assoc (zAt sn k) (-(zAt sn k)) (-(zAt rn k)),
          int_add_right_neg (zAt sn k), int_zero_add]
    have hR : (zAt sp k + zAt rn k) + (-(zAt rn k) + -(zAt sn k)) = zAt sp k + -(zAt sn k) := by
      rw [int_add_assoc (zAt sp k) (zAt rn k) (-(zAt rn k) + -(zAt sn k)),
          ← int_add_assoc (zAt rn k) (-(zAt rn k)) (-(zAt sn k)),
          int_add_right_neg (zAt rn k), int_zero_add]
    have hadd : (zAt rp k + zAt sn k) + (-(zAt rn k) + -(zAt sn k)) =
        (zAt sp k + zAt rn k) + (-(zAt rn k) + -(zAt sn k)) :=
      congrArg (· + (-(zAt rn k) + -(zAt sn k))) hk
    rw [hL, hR] at hadd
    rw [zsub, zsub, zAt_zadd, zAt_zadd, zAt_zneg, zAt_zneg]
    exact hadd

-- Theorem 21: Jamshid al-Kashi Sexagesimal Positional Carry Exactness
def sexaEvalLSB : List Nat → Nat
  | [] => 0
  | d :: ds => d + kashiSexaBase * sexaEvalLSB ds

def sexaEvalMSB (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => kashiSexaBase * acc + d) 0

def natToSexaAux : Nat → Nat → List Nat
  | 0, _ => []
  | _, 0 => []
  | f + 1, c + 1 =>
    let qr := natDivMod (c + 1) kashiSexaBase
    qr.2 :: natToSexaAux f qr.1

def normSexaAux (c : Nat) : List Nat → List Nat
  | [] => natToSexaAux (c + 1) c
  | d :: ds =>
    let qr := natDivMod (d + c) kashiSexaBase
    qr.2 :: normSexaAux qr.1 ds

def normSexa (ds : List Nat) : List Nat := normSexaAux 0 ds

def allDigitsLt60 : List Nat → Bool
  | [] => true
  | d :: ds => decide (d < kashiSexaBase) && allDigitsLt60 ds

private theorem natDivMod_lt_of_ge2 (c : Nat) : (natDivMod (c + 1) kashiSexaBase).1 < c + 1 := by
  unfold kashiSexaBase
  have hspec := natDivModAux_spec (c + 2) (c + 1) 60 0 (Nat.zero_lt_succ 59) (Nat.le_refl (c + 2))
  rw [Nat.zero_mul, Nat.zero_add] at hspec
  let q := (natDivMod (c + 1) 60).1
  let r := (natDivMod (c + 1) 60).2
  change q < c + 1
  change q * 60 + r = c + 1 ∧ r < 60 at hspec
  cases hq : q with
  | zero => exact Nat.zero_lt_succ c
  | succ q' =>
    have hq_le : q ≤ q * 60 := by
      have h60 : 60 = 1 + 59 := rfl
      rw [h60, Nat.mul_add, Nat.mul_one]
      exact Nat.le_add_right q (q * 59)
    have hq_succ_le : q + 1 ≤ q * 60 := by
      rw [hq]
      change (q' + 1) + 1 ≤ (q' + 1) * 60
      have h2 : q' + 1 + 1 ≤ (q' + 1) * 2 := by
        have ht : 2 = 1 + 1 := rfl
        rw [ht, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_left (Nat.le_add_left 1 q') (q' + 1)
      have h60 : (q' + 1) * 2 ≤ (q' + 1) * 60 := by
        have hdiff : (q' + 1) * 60 = (q' + 1) * 2 + (q' + 1) * 58 := by rw [← Nat.mul_add]
        rw [hdiff]
        exact Nat.le_add_right _ _
      exact nat_le_trans h2 h60
    have h60_le : q * 60 ≤ c + 1 := by
      rw [← hspec.1]
      exact Nat.le_add_right (q * 60) r
    rw [hq] at hq_succ_le h60_le
    change (q' + 1) + 1 ≤ c + 1
    exact nat_le_trans hq_succ_le h60_le

private theorem natToSexaAux_spec :
    ∀ f c : Nat, c < f →
      sexaEvalLSB (natToSexaAux f c) = c ∧ allDigitsLt60 (natToSexaAux f c) = true := by
  intro f
  induction f with
  | zero =>
    intro c hcf
    exact absurd hcf (Nat.not_lt_zero _)
  | succ f ih =>
    intro c hcf
    cases c with
    | zero => exact ⟨rfl, rfl⟩
    | succ c' =>
      change (let qr := natDivMod (c' + 1) kashiSexaBase;
        sexaEvalLSB (qr.2 :: natToSexaAux f qr.1) = c' + 1 ∧
        allDigitsLt60 (qr.2 :: natToSexaAux f qr.1) = true)
      have hdiv : (natDivMod (c' + 1) kashiSexaBase).1 * kashiSexaBase + (natDivMod (c' + 1) kashiSexaBase).2 = c' + 1 ∧
          (natDivMod (c' + 1) kashiSexaBase).2 < kashiSexaBase := by
        have h0 := natDivModAux_spec (c' + 2) (c' + 1) kashiSexaBase 0 (Nat.zero_lt_succ 59) (Nat.le_refl (c' + 2))
        rw [Nat.zero_mul, Nat.zero_add] at h0
        exact h0
      have hlt_c : (natDivMod (c' + 1) kashiSexaBase).1 < c' + 1 := natDivMod_lt_of_ge2 c'
      have hlt_f : (natDivMod (c' + 1) kashiSexaBase).1 < f := nat_le_trans hlt_c (Nat.le_of_succ_le_succ hcf)
      have hrec := ih (natDivMod (c' + 1) kashiSexaBase).1 hlt_f
      refine ⟨?_, ?_⟩
      · change (natDivMod (c' + 1) kashiSexaBase).2 + kashiSexaBase * sexaEvalLSB (natToSexaAux f (natDivMod (c' + 1) kashiSexaBase).1) = c' + 1
        rw [hrec.1, Nat.mul_comm kashiSexaBase _, Nat.add_comm _ ((natDivMod (c' + 1) kashiSexaBase).1 * kashiSexaBase)]
        exact hdiv.1
      · change (decide ((natDivMod (c' + 1) kashiSexaBase).2 < kashiSexaBase) && allDigitsLt60 (natToSexaAux f (natDivMod (c' + 1) kashiSexaBase).1)) = true
        rw [decide_eq_true hdiv.2, hrec.2]
        rfl

private theorem normSexaAux_spec (ds : List Nat) :
    ∀ c : Nat, sexaEvalLSB (normSexaAux c ds) = c + sexaEvalLSB ds ∧ allDigitsLt60 (normSexaAux c ds) = true := by
  induction ds with
  | nil =>
    intro c
    have hs := natToSexaAux_spec (c + 1) c (Nat.le_refl (c + 1))
    rw [← Nat.add_zero c] at hs
    exact hs
  | cons d ds ih =>
    intro c
    change (let qr := natDivMod (d + c) kashiSexaBase;
      sexaEvalLSB (qr.2 :: normSexaAux qr.1 ds) = c + (d + kashiSexaBase * sexaEvalLSB ds) ∧
      allDigitsLt60 (qr.2 :: normSexaAux qr.1 ds) = true)
    have hdiv : (natDivMod (d + c) kashiSexaBase).1 * kashiSexaBase + (natDivMod (d + c) kashiSexaBase).2 = d + c ∧
        (natDivMod (d + c) kashiSexaBase).2 < kashiSexaBase := by
      have h0 := natDivModAux_spec (d + c + 1) (d + c) kashiSexaBase 0 (Nat.zero_lt_succ 59) (Nat.le_refl (d + c + 1))
      rw [Nat.zero_mul, Nat.zero_add] at h0
      exact h0
    have hrec := ih (natDivMod (d + c) kashiSexaBase).1
    refine ⟨?_, ?_⟩
    · change (natDivMod (d + c) kashiSexaBase).2 + kashiSexaBase * sexaEvalLSB (normSexaAux (natDivMod (d + c) kashiSexaBase).1 ds) =
        c + (d + kashiSexaBase * sexaEvalLSB ds)
      rw [hrec.1, Nat.mul_add, Nat.mul_comm kashiSexaBase (natDivMod (d + c) kashiSexaBase).1,
          ← Nat.add_assoc, Nat.add_comm (natDivMod (d + c) kashiSexaBase).2 ((natDivMod (d + c) kashiSexaBase).1 * kashiSexaBase),
          hdiv.1, Nat.add_comm d c, Nat.add_assoc c d (kashiSexaBase * sexaEvalLSB ds)]
    · change (decide ((natDivMod (d + c) kashiSexaBase).2 < kashiSexaBase) && allDigitsLt60 (normSexaAux (natDivMod (d + c) kashiSexaBase).1 ds)) = true
      rw [decide_eq_true hdiv.2, hrec.2]
      rfl

theorem kashi_sexagesimal_positional_carry_exact (ds : List Nat) :
    sexaEvalLSB (normSexa ds) = sexaEvalLSB ds ∧
    allDigitsLt60 (normSexa ds) = true ∧
    sexaEvalMSB kashiSin1Digits = kashiSin1ScaledNum ∧
    normSexa [125, 59] = [5, 1, 1] := by
  have hs := normSexaAux_spec ds 0
  rw [Nat.zero_add] at hs
  exact ⟨hs.1, hs.2, rfl, rfl⟩

-- Theorem 22: Al-Kashi Fixed-Radix Truncation Remainder Wall
private theorem nat_pow_pos_pure {b : Nat} (hb : 0 < b) (k : Nat) : 0 < b ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_succ 0
  | succ k ih =>
    change 0 < (b ^ k) * b
    exact nat_mul_pos ih hb

theorem kashi_fixed_radix_truncation_remainder_wall (val base k : Nat) (hb : 0 < base) :
    let qr1 := natDivMod val base
    let qrk := natDivMod val (base ^ k)
    (qr1.1 * base + qr1.2 = val ∧ qr1.2 < base) ∧
    (qrk.1 * (base ^ k) + qrk.2 = val ∧ qrk.2 < base ^ k) := by
  have h1 := natDivModAux_spec (val + 1) val base 0 hb (Nat.le_refl (val + 1))
  rw [Nat.zero_mul, Nat.zero_add] at h1
  have hkpos : 0 < base ^ k := nat_pow_pos_pure hb k
  have hk := natDivModAux_spec (val + 1) val (base ^ k) 0 hkpos (Nat.le_refl (val + 1))
  rw [Nat.zero_mul, Nat.zero_add] at hk
  exact ⟨h1, hk⟩

-- ===========================================================================
-- Section 5: Ruffini Division, Z[sqrt(2)] Polish & Pyramidal Back-Sub (3 Theorems)
-- ===========================================================================

structure ZSqrt2 where
  a : Int
  b : Int

def z2Add (u v : ZSqrt2) : ZSqrt2 := { a := u.a + v.a, b := u.b + v.b }
def z2Sub (u v : ZSqrt2) : ZSqrt2 := { a := u.a - v.a, b := u.b - v.b }
def z2Mul (u v : ZSqrt2) : ZSqrt2 :=
  { a := u.a * v.a + 2 * (u.b * v.b), b := u.a * v.b + u.b * v.a }
def z2Scale (c : Int) (u : ZSqrt2) : ZSqrt2 := { a := c * u.a, b := c * u.b }

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: polyScale c as

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polyEval : List Int → Int → Int
  | [], _ => 0
  | a :: as, x => a + x * polyEval as x

structure Vec3 where
  v0 : Int
  v1 : Int
  v2 : Int

-- 4.1 Al-Samaw'al Polynomial Table Algebra & Synthetic Ruffini Division over Z
def ruffiniQuot : List Int → Int → List Int
  | [], _ => []
  | _ :: [], _ => []
  | _ :: a :: as, r =>
    let q := ruffiniQuot (a :: as) r
    polyEval (a :: as) r :: q

private theorem polyEval_add (p q : List Int) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil =>
    change polyEval q x = 0 + polyEval q x
    rw [int_zero_add]
  | cons a as ih =>
    cases q with
    | nil =>
      change a + x * polyEval as x = (a + x * polyEval as x) + 0
      rw [int_add_zero]
    | cons b bs =>
      change (a + b) + x * polyEval (polyAdd as bs) x =
             (a + x * polyEval as x) + (b + x * polyEval bs x)
      rw [ih bs, int_mul_add, int_add_4]

private theorem polyEval_scale (c : Int) (p : List Int) (x : Int) :
    polyEval (polyScale c p) x = c * polyEval p x := by
  induction p with
  | nil =>
    change (0 : Int) = c * 0
    rw [int_mul_zero]
  | cons a as ih =>
    change c * a + x * polyEval (polyScale c as) x = c * (a + x * polyEval as x)
    rw [ih, int_mul_add, int_mul_left_comm x c]

private theorem polyEval_mul (p q : List Int) (x : Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil =>
    change (0 : Int) = 0 * polyEval q x
    rw [int_zero_mul]
  | cons a as ih =>
    change polyEval (polyAdd (polyScale a q) (0 :: polyMul as q)) x =
           (a + x * polyEval as x) * polyEval q x
    rw [polyEval_add, polyEval_scale]
    change a * polyEval q x + (0 + x * polyEval (polyMul as q) x) =
           (a + x * polyEval as x) * polyEval q x
    rw [int_zero_add, ih, int_add_mul, int_mul_assoc]

-- Theorem 22: Al-Samaw'al Polynomial Table Homomorphism & Exact Ruffini Division
theorem samawal_poly_table_algebra_and_ruffini_division (p q : List Int) (c x r : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x ∧
    polyEval (polyScale c p) x = c * polyEval p x ∧
    polyEval (polyMul p q) x = polyEval p x * polyEval q x ∧
    polyEval p x = (x - r) * polyEval (ruffiniQuot p r) x + polyEval p r ∧
    -- Concrete al-Bahir exact quotient check: (x - 2)*(3*x^2 + 5*x + 7) + 11 = 3*x^3 - x^2 - 3*x - 3
    (ruffiniQuot [-3, -3, -1, 3] 2 = [7, 5, 3] ∧ polyEval [-3, -3, -1, 3] 2 = 11) := by
  have hruf : polyEval p x = (x - r) * polyEval (ruffiniQuot p r) x + polyEval p r := by
    induction p with
    | nil =>
      change (0 : Int) = (x - r) * 0 + 0
      rw [int_mul_zero, int_add_zero]
    | cons a as ih =>
      cases as with
      | nil =>
        change a + x * 0 = (x - r) * 0 + (a + r * 0)
        rw [int_mul_zero, int_mul_zero, int_mul_zero, int_add_zero, int_zero_add]
      | cons b bs =>
        change a + x * polyEval (b :: bs) x =
               (x - r) * (polyEval (b :: bs) r + x * polyEval (ruffiniQuot (b :: bs) r) x) +
               (a + r * polyEval (b :: bs) r)
        rw [ih]
        let env : Nat → Int := fun k =>
          match k with
          | 0 => a | 1 => x | 2 => r
          | 3 => polyEval (ruffiniQuot (b :: bs) r) x
          | _ => polyEval (b :: bs) r
        let va := PE.v 0; let vx := PE.v 1; let vr := PE.v 2; let vq := PE.v 3; let vp := PE.v 4
        let lhs := PE.add va (PE.mul vx (PE.add (PE.mul (peSub vx vr) vq) vp))
        let rhs := PE.add (PE.mul (peSub vx vr) (PE.add vp (PE.mul vx vq)))
                          (PE.add va (PE.mul vr vp))
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env lhs rhs rfl
  exact ⟨polyEval_add p q x, polyEval_scale c p x, polyEval_mul p q x, hruf, ⟨rfl, rfl⟩⟩

-- 4.2 Al-Kashi Horner Table Equivalence & Cubic Banach / Echelon Polish Contraction
def listRevAcc : List Int → List Int → List Int
  | [], acc => acc
  | a :: as, acc => listRevAcc as (a :: acc)

def listRev (xs : List Int) : List Int := listRevAcc xs []

def hornerEval (acc : Int) : List Int → Int → Int
  | [], _ => acc
  | a :: as, x => hornerEval (acc * x + a) as x

private theorem hornerEval_append (xs ys : List Int) (acc x : Int) :
    hornerEval acc (xs ++ ys) x = hornerEval (hornerEval acc xs x) ys x := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a as ih =>
    change hornerEval (acc * x + a) (as ++ ys) x = hornerEval (hornerEval (acc * x + a) as x) ys x
    exact ih (acc * x + a)

private theorem list_append_assoc (xs ys zs : List Int) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons a as ih => exact congrArg (List.cons a) ih

private theorem listRevAcc_eq (xs acc : List Int) :
    listRevAcc xs acc = listRevAcc xs [] ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a as ih =>
    change listRevAcc as (a :: acc) = listRevAcc as [a] ++ acc
    rw [ih (a :: acc), ih [a], list_append_assoc]
    rfl

def z2Zero : ZSqrt2 := { a := 0, b := 0 }
def z2One : ZSqrt2 := { a := 1, b := 0 }
def z2Sqrt2 : ZSqrt2 := { a := 0, b := 1 }
def z2Neg (u : ZSqrt2) : ZSqrt2 := { a := -u.a, b := -u.b }

def kashiNumZ2 (dz uz : ZSqrt2) : ZSqrt2 :=
  let d2 := z2Mul dz dz
  z2Sub (z2Scale 3 (z2Mul d2 uz)) (z2Mul (z2Mul uz uz) uz)

def kashiDenZ2 (dz : ZSqrt2) : ZSqrt2 :=
  z2Scale 2 (z2Mul (z2Mul dz dz) dz)

def z2Pos (z : ZSqrt2) : Prop :=
  (0 < z.a ∧ 0 ≤ z.b) ∨
  (0 ≤ z.a ∧ 0 < z.b) ∨
  (0 < z.a ∧ z.b < 0 ∧ 2 * (z.b * z.b) < z.a * z.a) ∨
  (z.a < 0 ∧ 0 < z.b ∧ z.a * z.a < 2 * (z.b * z.b))

private theorem z2_add_comm (x y : ZSqrt2) : z2Add x y = z2Add y x := by
  unfold z2Add
  rw [int_add_comm x.a y.a, int_add_comm x.b y.b]

private theorem z2_add_assoc (x y z : ZSqrt2) : z2Add (z2Add x y) z = z2Add x (z2Add y z) := by
  unfold z2Add
  rw [int_add_assoc x.a y.a z.a, int_add_assoc x.b y.b z.b]

private theorem z2_add_left_comm (x y z : ZSqrt2) : z2Add x (z2Add y z) = z2Add y (z2Add x z) := by
  rw [← z2_add_assoc, z2_add_comm x y, z2_add_assoc]

private theorem z2_add_4 (a b c d : ZSqrt2) : z2Add (z2Add a b) (z2Add c d) = z2Add (z2Add a c) (z2Add b d) := by
  rw [z2_add_assoc, z2_add_left_comm b c d, ← z2_add_assoc]

private theorem z2_sub_eq_add_neg (x y : ZSqrt2) : z2Sub x y = z2Add x (z2Neg y) := by
  unfold z2Sub z2Add z2Neg
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg]

private theorem z2_neg_add (x y : ZSqrt2) : z2Neg (z2Add x y) = z2Add (z2Neg x) (z2Neg y) := by
  unfold z2Neg z2Add
  rw [int_neg_add, int_neg_add]

private theorem z2_neg_neg (x : ZSqrt2) : z2Neg (z2Neg x) = x := by
  cases x with
  | mk xa xb =>
    unfold z2Neg
    rw [int_neg_neg, int_neg_neg]

private theorem z2_add_right_neg (x : ZSqrt2) : z2Add x (z2Neg x) = z2Zero := by
  unfold z2Add z2Neg z2Zero
  rw [int_add_right_neg, int_add_right_neg]

private theorem z2_add_zero (x : ZSqrt2) : z2Add x z2Zero = x := by
  cases x with
  | mk xa xb =>
    unfold z2Add z2Zero
    rw [int_add_zero, int_add_zero]

private theorem z2_mul_comm (x y : ZSqrt2) : z2Mul x y = z2Mul y x := by
  unfold z2Mul
  have ha : x.a * y.a + 2 * (x.b * y.b) = y.a * x.a + 2 * (y.b * x.b) := by
    rw [int_mul_comm x.a y.a, int_mul_comm x.b y.b]
  have hb : x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a := by
    rw [int_mul_comm x.a y.b, int_mul_comm x.b y.a, int_add_comm]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_mul_add (x y z : ZSqrt2) : z2Mul x (z2Add y z) = z2Add (z2Mul x y) (z2Mul x z) := by
  unfold z2Mul z2Add
  have ha :
      x.a * (y.a + z.a) + 2 * (x.b * (y.b + z.b)) =
      (x.a * y.a + 2 * (x.b * y.b)) + (x.a * z.a + 2 * (x.b * z.b)) := by
    rw [int_mul_add, int_mul_add, int_mul_add, int_add_4]
  have hb :
      x.a * (y.b + z.b) + x.b * (y.a + z.a) =
      (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a) := by
    rw [int_mul_add, int_mul_add, int_add_4]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_add_mul (x y z : ZSqrt2) : z2Mul (z2Add x y) z = z2Add (z2Mul x z) (z2Mul y z) := by
  rw [z2_mul_comm, z2_mul_add, z2_mul_comm z x, z2_mul_comm z y]

private theorem z2_neg_mul (x y : ZSqrt2) : z2Mul (z2Neg x) y = z2Neg (z2Mul x y) := by
  unfold z2Mul z2Neg
  have ha : (-x.a) * y.a + 2 * ((-x.b) * y.b) = -(x.a * y.a + 2 * (x.b * y.b)) := by
    rw [int_neg_mul, int_neg_mul, int_mul_neg, int_neg_add]
  have hb : (-x.a) * y.b + (-x.b) * y.a = -(x.a * y.b + x.b * y.a) := by
    rw [int_neg_mul, int_neg_mul, int_neg_add]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_mul_neg (x y : ZSqrt2) : z2Mul x (z2Neg y) = z2Neg (z2Mul x y) := by
  rw [z2_mul_comm, z2_neg_mul, z2_mul_comm]

private theorem z2_add_sub_cancel (x y : ZSqrt2) : z2Sub (z2Add x y) y = x := by
  rw [z2_sub_eq_add_neg, z2_add_assoc, z2_add_right_neg, z2_add_zero]

private theorem z2_mul_assoc (x y z : ZSqrt2) : z2Mul (z2Mul x y) z = z2Mul x (z2Mul y z) := by
  unfold z2Mul
  have ha :
      (x.a * y.a + 2 * (x.b * y.b)) * z.a + 2 * ((x.a * y.b + x.b * y.a) * z.b) =
      x.a * (y.a * z.a + 2 * (y.b * z.b)) + 2 * (x.b * (y.a * z.b + y.b * z.a)) := by
    rw [int_add_mul, int_add_mul, int_mul_add, int_mul_add, int_mul_add, int_mul_add]
    repeat rw [int_mul_assoc]
    rw [int_mul_left_comm x.a 2 (y.b * z.b)]
    rw [int_add_4, int_add_comm (2 * (x.b * (y.b * z.a))) (2 * (x.b * (y.a * z.b)))]
  have hb :
      (x.a * y.a + 2 * (x.b * y.b)) * z.b + (x.a * y.b + x.b * y.a) * z.a =
      x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + 2 * (y.b * z.b)) := by
    rw [int_add_mul, int_add_mul, int_mul_add, int_mul_add]
    repeat rw [int_mul_assoc]
    rw [int_mul_left_comm x.b 2 (y.b * z.b)]
    rw [int_add_4, int_add_comm (2 * (x.b * (y.b * z.b))) (x.b * (y.a * z.a))]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_scale_mul (c : Int) (x y : ZSqrt2) :
    z2Mul (z2Scale c x) y = z2Scale c (z2Mul x y) := by
  unfold z2Scale z2Mul
  have ha : (c * x.a) * y.a + 2 * ((c * x.b) * y.b) = c * (x.a * y.a + 2 * (x.b * y.b)) := by
    rw [int_mul_add, int_mul_assoc, int_mul_assoc c x.b y.b, int_mul_left_comm 2 c (x.b * y.b)]
  have hb : (c * x.a) * y.b + (c * x.b) * y.a = c * (x.a * y.b + x.b * y.a) := by
    rw [int_mul_add, int_mul_assoc, int_mul_assoc]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_mul_scale (c : Int) (x y : ZSqrt2) :
    z2Mul x (z2Scale c y) = z2Scale c (z2Mul x y) := by
  rw [z2_mul_comm, z2_scale_mul, z2_mul_comm]

private theorem z2_scale_add (c : Int) (x y : ZSqrt2) :
    z2Scale c (z2Add x y) = z2Add (z2Scale c x) (z2Scale c y) := by
  unfold z2Scale z2Add
  rw [int_mul_add, int_mul_add]

private theorem z2_scale_neg (c : Int) (x : ZSqrt2) :
    z2Scale c (z2Neg x) = z2Neg (z2Scale c x) := by
  unfold z2Scale z2Neg
  rw [int_mul_neg, int_mul_neg]

private theorem z2_scale_sub (c : Int) (x y : ZSqrt2) :
    z2Scale c (z2Sub x y) = z2Sub (z2Scale c x) (z2Scale c y) := by
  rw [z2_sub_eq_add_neg, z2_scale_add, z2_scale_neg, ← z2_sub_eq_add_neg]

private theorem z2_scale_add_coeff (c1 c2 : Int) (x : ZSqrt2) :
    z2Scale (c1 + c2) x = z2Add (z2Scale c1 x) (z2Scale c2 x) := by
  unfold z2Scale z2Add
  rw [int_add_mul, int_add_mul]

private theorem z2_scale_one (x : ZSqrt2) : z2Scale 1 x = x := by
  cases x with
  | mk xa xb =>
    unfold z2Scale
    rw [int_one_mul, int_one_mul]

private theorem z2_scale_two (x : ZSqrt2) : z2Scale 2 x = z2Add x x := by
  have h : (2 : Int) = 1 + 1 := rfl
  rw [h, z2_scale_add_coeff, z2_scale_one]

private theorem z2_scale_three (x : ZSqrt2) : z2Scale 3 x = z2Add (z2Add x x) x := by
  have h : (3 : Int) = 2 + 1 := rfl
  rw [h, z2_scale_add_coeff, z2_scale_two, z2_scale_one]

private theorem z2_sub_add_cancel (x y : ZSqrt2) : z2Add (z2Sub x y) y = x := by
  rw [z2_sub_eq_add_neg, z2_add_assoc, z2_add_comm (z2Neg y) y, z2_add_right_neg, z2_add_zero]

private theorem int_neg_lt_zero_of_pos {x : Int} (hx : (0 : Int) < x) : -x < (0 : Int) := by
  have hx1 : (1 : Int) ≤ x := hx
  have hnn : (0 : Int) ≤ 0 - (-x + 1) := by
    have heq : 0 - (-x + 1) = x - 1 := by
      let env : Nat → Int := fun _ => x
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
      exact pe_eq_of_norm env
        (peSub (PE.c 0) (PE.add (PE.neg (PE.v 0)) (PE.c 1)))
        (peSub (PE.v 0) (PE.c 1)) rfl
    rw [heq]
    exact int_sub_nonneg_of_le hx1
  exact int_le_of_sub_nonneg hnn

-- Theorem 23: Al-Kashi Horner Table Equivalence & Non-Vacuous Z[sqrt(2)] Cubic Polish Contraction
theorem kashi_horner_table_and_cubic_polish_contraction
    (p : List Int) (x d u : Int) (dz uz : ZSqrt2) :
    hornerEval 0 (listRev p) x = polyEval p x ∧
    2 * (d * d * d) - (3 * (d * d) * u - u * u * u) = (d - u) * (d - u) * (2 * d + u) ∧
    ((0 : Int) ≤ d → (0 : Int) ≤ u → 3 * (d * d) * u - u * u * u ≤ 2 * (d * d * d)) ∧
    (z2Sqrt2 ≠ z2Zero ∧ z2One ≠ z2Zero ∧ z2Mul z2Sqrt2 z2Sqrt2 = z2Scale 2 (z2Mul z2One z2One)) ∧
    z2Sub (kashiDenZ2 dz) (kashiNumZ2 dz uz) =
      z2Mul (z2Mul (z2Sub dz uz) (z2Sub dz uz)) (z2Add (z2Scale 2 dz) uz) ∧
    (z2Mul uz uz = z2Scale 2 (z2Mul dz dz) →
      kashiNumZ2 dz uz = z2Mul (z2Mul dz dz) uz ∧
      z2Scale 2 (z2Mul (kashiNumZ2 dz uz) (kashiNumZ2 dz uz)) = z2Mul (kashiDenZ2 dz) (kashiDenZ2 dz)) ∧
    z2Mul { a := 0, b := d } { a := 0, b := d } = z2Scale 2 (z2Mul { a := d, b := 0 } { a := d, b := 0 }) ∧
    ((0 : Int) < d →
      { a := 0, b := d } ≠ z2Zero ∧
      z2Pos (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) ∧
      z2Pos (z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }))) ∧
    ((1414213 : Int) * 1414213 ≤ 2 * 1000000000000 ∧
      2 * (1000000000000 : Int) < 1414214 * 1414214 ∧
      7 * (2 * (1000000000000000000 : Int)) <
        10 * (3 * 1000000000000 * 1414213 - 1414213 * 1414213 * 1414213) ∧
      100 * (3 * (1000000000000 : Int) * 1414213 - 1414213 * 1414213 * 1414213) <
        71 * (2 * 1000000000000000000)) := by
  have hhorner : hornerEval 0 (listRev p) x = polyEval p x := by
    induction p with
    | nil => rfl
    | cons a as ih =>
      unfold listRev
      change hornerEval 0 (listRevAcc as [a]) x = a + x * polyEval as x
      rw [listRevAcc_eq as [a], hornerEval_append]
      change hornerEval 0 (listRev as) x * x + a = a + x * polyEval as x
      rw [ih, int_add_comm, int_mul_comm]
  have hfac :
      2 * (d * d * d) - (3 * (d * d) * u - u * u * u) = (d - u) * (d - u) * (2 * d + u) := by
    let env : Nat → Int := fun k => match k with | 0 => d | _ => u
    let vd := PE.v 0; let vu := PE.v 1
    let d2 := PE.mul vd vd; let d3 := PE.mul d2 vd; let u3 := PE.mul (PE.mul vu vu) vu
    let lhs := peSub (PE.mul (PE.c 2) d3) (peSub (PE.mul (PE.mul (PE.c 3) d2) vu) u3)
    let rhs := PE.mul (PE.mul (peSub vd vu) (peSub vd vu)) (PE.add (PE.mul (PE.c 2) vd) vu)
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    exact pe_eq_of_norm env lhs rhs rfl
  have hbound : (0 : Int) ≤ d → (0 : Int) ≤ u → 3 * (d * d) * u - u * u * u ≤ 2 * (d * d * d) := by
    intro hd hu
    apply int_le_of_sub_nonneg
    rw [hfac]
    exact int_mul_nonneg (int_sq_nonneg _)
      (int_add_nonneg (int_mul_nonneg (int_nonneg_of_ofNat 2) hd) hu)
  have hwit0 : z2Sqrt2 ≠ z2Zero ∧ z2One ≠ z2Zero ∧ z2Mul z2Sqrt2 z2Sqrt2 = z2Scale 2 (z2Mul z2One z2One) := by
    refine ⟨?_, ?_, rfl⟩
    · intro h
      have hb : (1 : Int) = 0 := congrArg ZSqrt2.b h
      exact Nat.noConfusion (Int.ofNat.inj hb)
    · intro h
      have ha : (1 : Int) = 0 := congrArg ZSqrt2.a h
      exact Nat.noConfusion (Int.ofNat.inj ha)
  have hfacZ2 :
      z2Sub (kashiDenZ2 dz) (kashiNumZ2 dz uz) =
        z2Mul (z2Mul (z2Sub dz uz) (z2Sub dz uz)) (z2Add (z2Scale 2 dz) uz) := by
    have hdiff : ∀ x y : ZSqrt2,
        z2Sub (z2Scale 2 (z2Mul (z2Mul x x) x))
              (z2Sub (z2Scale 3 (z2Mul (z2Mul x x) y)) (z2Mul (z2Mul y y) y)) =
        z2Add (z2Sub (z2Scale 2 (z2Mul (z2Mul x x) x)) (z2Scale 3 (z2Mul (z2Mul x x) y)))
              (z2Mul (z2Mul y y) y) := by
      intro x y
      rw [z2_sub_eq_add_neg, z2_sub_eq_add_neg, z2_neg_add, z2_neg_neg, ← z2_add_assoc, ← z2_sub_eq_add_neg]
    unfold kashiDenZ2 kashiNumZ2
    have hrhs :
        z2Mul (z2Mul (z2Sub dz uz) (z2Sub dz uz)) (z2Add (z2Scale 2 dz) uz) =
          z2Add (z2Sub (z2Scale 2 (z2Mul (z2Mul dz dz) dz)) (z2Scale 3 (z2Mul (z2Mul dz dz) uz)))
                (z2Mul (z2Mul uz uz) uz) := by
      have hsq_du :
          z2Mul (z2Sub dz uz) (z2Sub dz uz) =
            z2Add (z2Add (z2Mul dz dz) (z2Neg (z2Mul dz uz)))
                  (z2Add (z2Neg (z2Mul uz dz)) (z2Mul uz uz)) := by
        rw [z2_sub_eq_add_neg, z2_add_mul]
        repeat rw [z2_mul_add]
        repeat rw [z2_neg_mul]
        repeat rw [z2_mul_neg]
        rw [z2_neg_neg]
      have hdd : z2Mul (z2Add (z2Mul dz dz) (z2Neg (z2Mul dz uz)))
                       (z2Add (z2Scale 2 dz) uz) =
                 z2Add (z2Add (z2Scale 2 (z2Mul (z2Mul dz dz) dz)) (z2Mul (z2Mul dz dz) uz))
                       (z2Add (z2Neg (z2Scale 2 (z2Mul (z2Mul dz uz) dz))) (z2Neg (z2Mul (z2Mul dz uz) uz))) := by
        rw [z2_add_mul, z2_mul_add, z2_mul_add, z2_mul_scale, z2_neg_mul, z2_neg_mul, z2_mul_scale]
      have hdu : z2Mul (z2Add (z2Neg (z2Mul uz dz)) (z2Mul uz uz))
                       (z2Add (z2Scale 2 dz) uz) =
                 z2Add (z2Add (z2Neg (z2Scale 2 (z2Mul (z2Mul uz dz) dz))) (z2Neg (z2Mul (z2Mul uz dz) uz)))
                       (z2Add (z2Scale 2 (z2Mul (z2Mul uz uz) dz)) (z2Mul (z2Mul uz uz) uz)) := by
        rw [z2_add_mul, z2_mul_add, z2_mul_add, z2_neg_mul, z2_neg_mul, z2_mul_scale, z2_mul_scale]
      rw [hsq_du, z2_add_mul, hdd, hdu]
      have h1 : z2Mul (z2Mul dz uz) dz = z2Mul (z2Mul dz dz) uz := by
        rw [z2_mul_assoc, z2_mul_comm uz dz, ← z2_mul_assoc]
      have h2 : z2Mul (z2Mul uz dz) dz = z2Mul (z2Mul dz dz) uz := by
        rw [z2_mul_comm uz dz, h1]
      have h3 : z2Mul (z2Mul dz uz) uz = z2Mul (z2Mul uz uz) dz := by
        rw [z2_mul_assoc, z2_mul_comm dz (z2Mul uz uz)]
      have h4 : z2Mul (z2Mul uz dz) uz = z2Mul (z2Mul uz uz) dz := by
        rw [z2_mul_comm uz dz, h3]
      rw [h1, h2, h3, h4]
      let A := z2Mul (z2Mul dz dz) dz
      let B := z2Mul (z2Mul dz dz) uz
      let C := z2Mul (z2Mul uz uz) dz
      let D := z2Mul (z2Mul uz uz) uz
      change z2Add (z2Add (z2Add (z2Scale 2 A) B) (z2Add (z2Neg (z2Scale 2 B)) (z2Neg C)))
                   (z2Add (z2Add (z2Neg (z2Scale 2 B)) (z2Neg C)) (z2Add (z2Scale 2 C) D)) =
             z2Add (z2Sub (z2Scale 2 A) (z2Scale 3 B)) D
      rw [z2_scale_two B, z2_scale_two C, z2_scale_three B, z2_sub_eq_add_neg]
      repeat rw [z2_neg_add]
      have hc1 : ∀ X Y Z W : ZSqrt2,
          z2Add (z2Add (z2Add (z2Scale 2 X) Y) (z2Add (z2Add (z2Neg Y) (z2Neg Y)) (z2Neg Z)))
                (z2Add (z2Add (z2Add (z2Neg Y) (z2Neg Y)) (z2Neg Z)) (z2Add (z2Add Z Z) W)) =
          z2Add (z2Add (z2Scale 2 X) (z2Add (z2Neg Y) (z2Add (z2Neg Y) (z2Neg Y)))) W := by
        intro X Y Z W
        unfold z2Add z2Neg z2Scale
        let lhsP := PE.add (PE.add (PE.add (PE.mul (PE.c 2) (PE.v 0)) (PE.v 1))
                                   (PE.add (PE.add (PE.neg (PE.v 1)) (PE.neg (PE.v 1))) (PE.neg (PE.v 2))))
                           (PE.add (PE.add (PE.add (PE.neg (PE.v 1)) (PE.neg (PE.v 1))) (PE.neg (PE.v 2)))
                                   (PE.add (PE.add (PE.v 2) (PE.v 2)) (PE.v 3)))
        let rhsP := PE.add (PE.add (PE.mul (PE.c 2) (PE.v 0))
                                   (PE.add (PE.neg (PE.v 1)) (PE.add (PE.neg (PE.v 1)) (PE.neg (PE.v 1)))))
                           (PE.v 3)
        let envA : Nat → Int := fun k => match k with | 0 => X.a | 1 => Y.a | 2 => Z.a | _ => W.a
        let envB : Nat → Int := fun k => match k with | 0 => X.b | 1 => Y.b | 2 => Z.b | _ => W.b
        exact congr (congrArg ZSqrt2.mk (pe_eq_of_norm envA lhsP rhsP rfl))
                    (pe_eq_of_norm envB lhsP rhsP rfl)
      rw [hc1 A B C D]
      rw [z2_add_assoc (z2Neg B) (z2Neg B) (z2Neg B), z2_add_comm (z2Neg B) (z2Add (z2Neg B) (z2Neg B))]
    rw [hdiff, hrhs]
  have hsqrt2Z2 :
      z2Mul uz uz = z2Scale 2 (z2Mul dz dz) →
        kashiNumZ2 dz uz = z2Mul (z2Mul dz dz) uz ∧
        z2Scale 2 (z2Mul (kashiNumZ2 dz uz) (kashiNumZ2 dz uz)) = z2Mul (kashiDenZ2 dz) (kashiDenZ2 dz) := by
    intro hu2
    have hlin : kashiNumZ2 dz uz = z2Mul (z2Mul dz dz) uz := by
      unfold kashiNumZ2
      change z2Sub (z2Scale 3 (z2Mul (z2Mul dz dz) uz)) (z2Mul (z2Mul uz uz) uz) = z2Mul (z2Mul dz dz) uz
      rw [hu2, z2_scale_mul, z2_scale_three, z2_scale_two, z2_add_assoc, z2_add_sub_cancel]
    have hsq : z2Scale 2 (z2Mul (kashiNumZ2 dz uz) (kashiNumZ2 dz uz)) =
               z2Mul (kashiDenZ2 dz) (kashiDenZ2 dz) := by
      rw [hlin]
      have hzAssoc : ∀ x y : ZSqrt2, z2Mul (z2Mul x y) (z2Mul x y) = z2Mul (z2Mul x x) (z2Mul y y) := by
        intro x y
        rw [z2_mul_assoc, ← z2_mul_assoc y x y, z2_mul_comm y x, z2_mul_assoc x y y, ← z2_mul_assoc]
      rw [hzAssoc (z2Mul dz dz) uz, hu2, z2_mul_scale]
      unfold kashiDenZ2
      rw [z2_scale_mul, z2_mul_scale, hzAssoc (z2Mul dz dz) dz]
    exact ⟨hlin, hsq⟩
  have hfamEq :
      z2Mul { a := 0, b := d } { a := 0, b := d } =
        z2Scale 2 (z2Mul { a := d, b := 0 } { a := d, b := 0 }) := by
    unfold z2Mul z2Scale
    let env : Nat → Int := fun _ => d
    let vd := PE.v 0
    have ha : 0 * 0 + 2 * (d * d) = 2 * (d * d + 2 * (0 * 0)) :=
      pe_eq_of_norm env
        (PE.add (PE.mul (PE.c 0) (PE.c 0)) (PE.mul (PE.c 2) (PE.mul vd vd)))
        (PE.mul (PE.c 2) (PE.add (PE.mul vd vd) (PE.mul (PE.c 2) (PE.mul (PE.c 0) (PE.c 0))))) rfl
    have hb : 0 * d + d * 0 = 2 * (d * 0 + 0 * d) :=
      pe_eq_of_norm env
        (PE.add (PE.mul (PE.c 0) vd) (PE.mul vd (PE.c 0)))
        (PE.mul (PE.c 2) (PE.add (PE.mul vd (PE.c 0)) (PE.mul (PE.c 0) vd))) rfl
    exact congr (congrArg ZSqrt2.mk ha) hb
  have hfamPos :
      (0 : Int) < d →
        { a := 0, b := d } ≠ z2Zero ∧
        z2Pos (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) ∧
        z2Pos (z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d })) := by
    intro hd
    have hnz : ({ a := 0, b := d } : ZSqrt2) ≠ z2Zero := by
      intro hz
      have hdb : d = 0 := congrArg ZSqrt2.b hz
      rw [hdb] at hd
      exact absurd (int_ofNat_le_ofNat_iff hd) (Nat.not_le_of_gt (Nat.zero_lt_succ 0))
    have hd2 : (0 : Int) < d * d := int_mul_pos hd hd
    have hd3 : (0 : Int) < d * d * d := int_mul_pos hd2 hd
    have hnum_eq : kashiNumZ2 { a := d, b := 0 } { a := 0, b := d } = { a := 0, b := d * d * d } := by
      unfold kashiNumZ2 z2Sub z2Mul z2Scale
      let env : Nat → Int := fun _ => d
      let vd := PE.v 0
      let d2 := (PE.add (PE.mul vd vd) (PE.mul (PE.c 2) (PE.mul (PE.c 0) (PE.c 0))),
                 PE.add (PE.mul vd (PE.c 0)) (PE.mul (PE.c 0) vd))
      let d2u := (PE.add (PE.mul d2.1 (PE.c 0)) (PE.mul (PE.c 2) (PE.mul d2.2 vd)),
                  PE.add (PE.mul d2.1 vd) (PE.mul d2.2 (PE.c 0)))
      let u2 := (PE.add (PE.mul (PE.c 0) (PE.c 0)) (PE.mul (PE.c 2) (PE.mul vd vd)),
                 PE.add (PE.mul (PE.c 0) vd) (PE.mul vd (PE.c 0)))
      let u3 := (PE.add (PE.mul u2.1 (PE.c 0)) (PE.mul (PE.c 2) (PE.mul u2.2 vd)),
                 PE.add (PE.mul u2.1 vd) (PE.mul u2.2 (PE.c 0)))
      have ha :
          3 * ((d * d + 2 * (0 * 0)) * 0 + 2 * ((d * 0 + 0 * d) * d)) -
            ((0 * 0 + 2 * (d * d)) * 0 + 2 * ((0 * d + d * 0) * d)) = 0 := by
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env (peSub (PE.mul (PE.c 3) d2u.1) u3.1) (PE.c 0) rfl
      have hb :
          3 * ((d * d + 2 * (0 * 0)) * d + (d * 0 + 0 * d) * 0) -
            ((0 * 0 + 2 * (d * d)) * d + (0 * d + d * 0) * 0) = d * d * d := by
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env (peSub (PE.mul (PE.c 3) d2u.2) u3.2) (PE.mul (PE.mul vd vd) vd) rfl
      exact congr (congrArg ZSqrt2.mk ha) hb
    have hden_eq : kashiDenZ2 { a := d, b := 0 } = { a := 2 * (d * d * d), b := 0 } := by
      unfold kashiDenZ2 z2Mul z2Scale
      let env : Nat → Int := fun _ => d
      let vd := PE.v 0
      let d2 := (PE.add (PE.mul vd vd) (PE.mul (PE.c 2) (PE.mul (PE.c 0) (PE.c 0))),
                 PE.add (PE.mul vd (PE.c 0)) (PE.mul (PE.c 0) vd))
      let d3 := (PE.add (PE.mul d2.1 vd) (PE.mul (PE.c 2) (PE.mul d2.2 (PE.c 0))),
                 PE.add (PE.mul d2.1 (PE.c 0)) (PE.mul d2.2 vd))
      have ha : 2 * ((d * d + 2 * (0 * 0)) * d + 2 * ((d * 0 + 0 * d) * 0)) = 2 * (d * d * d) :=
        pe_eq_of_norm env (PE.mul (PE.c 2) d3.1) (PE.mul (PE.c 2) (PE.mul (PE.mul vd vd) vd)) rfl
      have hb : 2 * ((d * d + 2 * (0 * 0)) * 0 + (d * 0 + 0 * d) * d) = 0 :=
        pe_eq_of_norm env (PE.mul (PE.c 2) d3.2) (PE.c 0) rfl
      exact congr (congrArg ZSqrt2.mk ha) hb
    have hnumPos : z2Pos (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) := by
      rw [hnum_eq]
      exact Or.inr (Or.inl ⟨int_le_refl 0, hd3⟩)
    have hdiff_eq :
        z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) =
          { a := 2 * (d * d * d), b := -(d * d * d) } := by
      rw [hden_eq, hnum_eq]
      unfold z2Sub
      rw [int_sub_zero]
      have h0 : (0 : Int) - d * d * d = -(d * d * d) := by
        rw [int_sub_eq_add_neg, int_zero_add]
      rw [h0]
    have hdiffPos :
        z2Pos (z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d })) := by
      rw [hdiff_eq]
      refine Or.inr (Or.inr (Or.inl ⟨int_mul_pos (by decide) hd3, int_neg_lt_zero_of_pos hd3, ?_⟩))
      have hgap :
          (2 * (d * d * d)) * (2 * (d * d * d)) -
            (2 * (-(d * d * d) * -(d * d * d)) + 1) =
          2 * ((d * d * d) * (d * d * d)) - 1 := by
        let env : Nat → Int := fun _ => d * d * d
        let vz := PE.v 0
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
        exact pe_eq_of_norm env
          (peSub (PE.mul (PE.mul (PE.c 2) vz) (PE.mul (PE.c 2) vz))
                 (PE.add (PE.mul (PE.c 2) (PE.mul (PE.neg vz) (PE.neg vz))) (PE.c 1)))
          (peSub (PE.mul (PE.c 2) (PE.mul vz vz)) (PE.c 1)) rfl
      have h1 : (1 : Int) ≤ 2 * ((d * d * d) * (d * d * d)) :=
        int_mul_pos (by decide) (int_mul_pos hd3 hd3)
      apply int_le_of_sub_nonneg
      rw [hgap]
      exact int_sub_nonneg_of_le h1
    exact ⟨hnz, hnumPos, hdiffPos⟩
  have hbr :
      (1414213 : Int) * 1414213 ≤ 2 * 1000000000000 ∧
      2 * (1000000000000 : Int) < 1414214 * 1414214 ∧
      7 * (2 * (1000000000000000000 : Int)) <
        10 * (3 * 1000000000000 * 1414213 - 1414213 * 1414213 * 1414213) ∧
      100 * (3 * (1000000000000 : Int) * 1414213 - 1414213 * 1414213 * 1414213) <
        71 * (2 * 1000000000000000000) := by
    decide
  exact ⟨hhorner, hfac, hbound, hwit0, hfacZ2, hsqrt2Z2, hfamEq, hfamPos, hbr⟩

-- 4.3 Al-Samaw'al Pyramidal Sum-of-Squares & Upper-Triangular Back-Substitution Uniqueness
def sumSq : Nat → Nat
  | 0 => 0
  | k + 1 => sumSq k + (k + 1) * (k + 1)

def upperTri3Vec (u00 u01 u02 u11 u12 u22 : Int) (v : Vec3) : Vec3 :=
  { v0 := u00 * v.v0 + u01 * v.v1 + u02 * v.v2
    v1 := u11 * v.v1 + u12 * v.v2
    v2 := u22 * v.v2 }

-- Theorem 24
theorem samawal_pyramidal_sum_and_triangular_backsub_unique
    (n : Nat) (u00 u01 u02 u11 u12 u22 : Int) (x y : Vec3) :
    6 * sumSq n = n * (n + 1) * (2 * n + 1) ∧
    sumSq 10 = 385 ∧
    (u00 ≠ 0 → u11 ≠ 0 → u22 ≠ 0 →
      upperTri3Vec u00 u01 u02 u11 u12 u22 x = upperTri3Vec u00 u01 u02 u11 u12 u22 y →
      x = y) := by
  have hpyr : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold sumSq
      rw [Nat.mul_add, ih]
      have h1 : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
                (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) := by
        rw [Nat.mul_comm k (k + 1), nat_mul_assoc (k + 1) k (2 * k + 1),
            nat_mul_left_comm 6 (k + 1) (k + 1), ← Nat.mul_add]
      have h2 : k * (2 * k + 1) + 6 * (k + 1) = (k + 2) * (2 * (k + 1) + 1) := by
        have hInt :
            Int.ofNat (k * (2 * k + 1) + 6 * (k + 1)) =
              Int.ofNat ((k + 2) * (2 * (k + 1) + 1)) := by
          let env : Nat → Int := fun _ => Int.ofNat k
          let vk := PE.v 0
          let lhs := PE.add (PE.mul vk (PE.add (PE.mul (PE.c 2) vk) (PE.c 1)))
                            (PE.mul (PE.c 6) (PE.add vk (PE.c 1)))
          let rhs := PE.mul (PE.add vk (PE.c 2))
                            (PE.add (PE.mul (PE.c 2) (PE.add vk (PE.c 1))) (PE.c 1))
          exact pe_eq_of_norm env lhs rhs rfl
        exact Int.ofNat.inj hInt
      rw [h1, h2, ← nat_mul_assoc]
  have huniq :
      u00 ≠ 0 → u11 ≠ 0 → u22 ≠ 0 →
        upperTri3Vec u00 u01 u02 u11 u12 u22 x = upperTri3Vec u00 u01 u02 u11 u12 u22 y →
        x = y := by
    intro h0 h1 h2 heq
    have hv2 : u22 * x.v2 = u22 * y.v2 := congrArg Vec3.v2 heq
    have hx2 : x.v2 = y.v2 := int_mul_left_cancel h2 hv2
    have hv1 : u11 * x.v1 + u12 * x.v2 = u11 * y.v1 + u12 * y.v2 := congrArg Vec3.v1 heq
    rw [hx2] at hv1
    have hv1' : u11 * x.v1 = u11 * y.v1 := by
      have hcomm : u12 * y.v2 + u11 * x.v1 = u12 * y.v2 + u11 * y.v1 := by
        rw [int_add_comm, int_add_comm (u12 * y.v2) (u11 * y.v1)]; exact hv1
      exact int_add_left_cancel hcomm
    have hx1 : x.v1 = y.v1 := int_mul_left_cancel h1 hv1'
    have hv0 : u00 * x.v0 + u01 * x.v1 + u02 * x.v2 = u00 * y.v0 + u01 * y.v1 + u02 * y.v2 :=
      congrArg Vec3.v0 heq
    rw [hx1, hx2] at hv0
    have hv0' : u00 * x.v0 + u01 * y.v1 = u00 * y.v0 + u01 * y.v1 := by
      have hcomm : u02 * y.v2 + (u00 * x.v0 + u01 * y.v1) = u02 * y.v2 + (u00 * y.v0 + u01 * y.v1) := by
        rw [int_add_comm, int_add_comm (u02 * y.v2) (u00 * y.v0 + u01 * y.v1)]; exact hv0
      exact int_add_left_cancel hcomm
    have hv0'' : u00 * x.v0 = u00 * y.v0 := by
      have hcomm : u01 * y.v1 + u00 * x.v0 = u01 * y.v1 + u00 * y.v0 := by
        rw [int_add_comm, int_add_comm (u01 * y.v1) (u00 * y.v0)]; exact hv0'
      exact int_add_left_cancel hcomm
    have hx0 : x.v0 = y.v0 := int_mul_left_cancel h0 hv0''
    cases x with
    | mk a0 a1 a2 =>
      cases y with
      | mk b0 b1 b2 =>
        exact congr (congr (congrArg Vec3.mk hx0) hx1) hx2
  exact ⟨hpyr, rfl, huniq⟩

end ClassicalAlgebraAndOpticsHeritage
