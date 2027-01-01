/-
  QuadriviumRiyaziyatDualityCore.lean
  Standalone pure-Init Lean 4.37.1 formalization (zero Mathlib, zero sorry, zero native_decide).

  Three exact structural duality pillars across #74 Quadrivium / Mathematike,
  #68 Riyaziyat, and #71 Nikkassu:
    Pillar A: Gaussian-integer Z[i] prime splitting, Base-B circle group rank-0/rank-1 laws,
              and the Universal Mersenne-Prime Circle-Group Extinction Theorem
              (for any Mersenne prime l = 2^r - 1, no (l-1)-smooth Plimpton pair survives r-1
              Diophantus angle doublings; in particular 0 Plimpton 5-smooth pairs survive 2 doublings).
    Pillar B: Omar Khayyam (1070) 14-class cubic conic-pencil classification = exact
              Ferrari-Lagrange resolvent cubic (circle iff a = 0, det(2M(lam)) = 2 R_f(lam),
              root map lam_k = r_i r_j - b, and universal identity disc(R_f) = c^2 * disc(f)
              over any commutative ring).
    Pillar C: Thabit ibn Qurra (~880) power-grid quadrature x = (k/n)^m = exact Young-Legendre
              transpose of Ibn al-Haytham uniform sums S_m(n), exact single-term midpoint &
              1-step Richardson exactness for m = 2, 3, exact Bernoulli B_4 = -1/30 onset at m = 4,
              and universal Archimedes/Fermat geometric-grid rational squeeze.
-/

namespace QuadriviumRiyaziyatDualityCore

/-! =========================================================================
    SECTION 0: Minimal Commutative Ring Class (Pure-Init, Zero Mathlib)
    ========================================================================= -/

class CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CR
variable {R : Type} [CR R]

def sub (a b : R) : R := add a (neg b)
def sq (a : R) : R := mul a a
def cube (a : R) : R := mul (mul a a) a

def ofNat : Nat → R
  | 0 => zero
  | 1 => one
  | n + 1 => add (ofNat n) one

theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 := congrArg (add · (neg (mul a zero))) h
  simpa [add_assoc, add_neg, add_zero] using h2
theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]
theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  have h : add (mul a b) (mul (neg a) b) = zero := by
    rw [← right_distrib, add_neg, zero_mul]
  have h2 := congrArg (add (neg (mul a b))) h
  simpa [← add_assoc, neg_add, zero_add, add_zero] using h2
theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by rw [add_neg, neg_add]
  have h2 := congrArg (add a) h
  rw [← add_assoc, add_neg, zero_add, neg_add, add_zero] at h2
  exact h2
theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (add (neg a) (neg b)) = zero := by
    calc add (add a b) (add (neg a) (neg b))
        = add (add a (neg a)) (add b (neg b)) := by
          rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a), ← add_assoc]
      _ = add zero zero := by rw [add_neg, add_neg]
      _ = zero := zero_add zero
  have h2 := congrArg (add (neg (add a b))) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h2
  exact h2.symm
theorem neg_zero : neg (zero : R) = zero := by
  have h := add_neg (zero : R)
  rwa [zero_add] at h

/-- Integer scalar multiplication in any commutative ring (homomorphism `ℤ → R`). -/
def ofInt : Int → R
  | .ofNat n => ofNat n
  | .negSucc n => neg (ofNat (n + 1))

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    cases k with
    | zero =>
      cases m with
      | zero => simp [ofNat, zero_add]
      | succ m' => simp [ofNat]
    | succ k' =>
      have h1 : m + (k' + 1 + 1) = (m + (k' + 1)) + 1 := by omega
      have h2 : ofNat (R := R) (m + (k' + 1) + 1) = add (ofNat (m + (k' + 1))) one := by
        cases h : m + (k' + 1) with
        | zero => omega
        | succ t => rfl
      rw [h1, h2, ih]
      change add (add (ofNat m) (ofNat (k' + 1))) one = add (ofNat m) (add (ofNat (k' + 1)) one)
      rw [add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih, show ofNat (R := R) (k + 1) = add (ofNat k) one from by
      cases k <;> simp [ofNat, zero_add], left_distrib, mul_one]

theorem ofInt_add (a b : Int) : ofInt (R := R) (a + b) = add (ofInt a) (ofInt b) := by
  have sub_nat : ∀ m n : Nat, ofInt (R := R) ((m : Int) - (n : Int)) = sub (ofNat m) (ofNat n) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hsub : ((n + d : Nat) : Int) - (n : Int) = Int.ofNat d := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hsub]
      change ofNat d = sub (ofNat (n + d)) (ofNat n)
      rw [ofNat_add]
      unfold sub
      rw [add_comm (ofNat n) (ofNat d), add_assoc, add_neg, add_zero]
    · have hlt : m < n := by omega
      obtain ⟨d, hd⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
      have hsub : (m : Int) - (n : Int) = Int.negSucc d := by
        rw [hd, Int.negSucc_eq]; omega
      rw [hsub]
      change neg (ofNat (d + 1)) = sub (ofNat m) (ofNat n)
      have hnd : ofNat (R := R) n = add (ofNat m) (ofNat (d + 1)) := by
        rw [hd, show m + d + 1 = m + (d + 1) by omega, ofNat_add]
      unfold sub
      rw [hnd, neg_add_distrib, ← add_assoc, add_neg, zero_add]
  have ofInt_neg : ∀ x : Int, ofInt (R := R) (-x) = neg (ofInt x) := by
    intro x
    cases x with
    | ofNat m =>
      cases m with
      | zero => simp [ofInt, ofNat, neg_zero]
      | succ k =>
        change ofInt (R := R) (Int.negSucc k) = neg (ofNat (k + 1))
        rfl
    | negSucc k =>
      change ofInt (R := R) (Int.ofNat (k + 1)) = neg (neg (ofNat (k + 1)))
      rw [neg_neg]; rfl
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change ofInt (R := R) (Int.ofNat (m + n)) = add (ofNat m) (ofNat n)
      exact ofNat_add m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]; exact sub_nat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, sub_nat n (m + 1), add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : Nat) : Int) := by
        simp only [Int.negSucc_eq]; omega
      rw [h, ofInt_neg]; change neg (ofNat ((m + 1) + (n + 1))) = add (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      rw [ofNat_add, neg_add_distrib]

theorem ofInt_mul (a b : Int) : ofInt (R := R) (a * b) = mul (ofInt a) (ofInt b) := by
  have ofInt_neg : ∀ x : Int, ofInt (R := R) (-x) = neg (ofInt x) := by
    intro x
    cases x with
    | ofNat m =>
      cases m with
      | zero => simp [ofInt, ofNat, neg_zero]
      | succ k => rfl
    | negSucc k =>
      change ofNat (k + 1) = neg (neg (ofNat (k + 1)))
      rw [neg_neg]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change ofNat (m * n) = mul (ofNat m) (ofNat n)
      exact ofNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, ofInt_neg]; change neg (ofNat (m * (n + 1))) = mul (ofNat m) (neg (ofNat (n + 1)))
      rw [ofNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(((m + 1) * n : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, ofInt_neg]; change neg (ofNat ((m + 1) * n)) = mul (neg (ofNat (m + 1))) (ofNat n)
      rw [ofNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        simp only [Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h]; change ofNat ((m + 1) * (n + 1)) = mul (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      rw [ofNat_mul, neg_mul, mul_neg, neg_neg]

end CR

instance : CR Int where
  zero := 0
  one := 1
  add := fun x y => x + y
  neg := fun x => -x
  mul := fun x y => x * y
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-! ### Tiny Reflective 4-Variable Polynomial Normalizer over Any Commutative Ring `CR R`
    Gives zero-axiom, sub-second proofs of universal cubic/discriminant identities
    over EVERY commutative ring `R`! -/

private inductive Poly4 where
  | const (k : Int)
  | var (i : Fin 4)
  | add (p q : Poly4)
  | neg (p : Poly4)
  | mul (p q : Poly4)

private abbrev Mon4 := Nat × Nat × Nat × Nat
private abbrev NF4 := List (Mon4 × Int)

private def monLt (a b : Mon4) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else a.2.2.2 < b.2.2.2

private def monMul (a b : Mon4) : Mon4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def nfInsert (m : Mon4) (c : Int) : NF4 → NF4
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if s == 0 then rest else (m', s) :: rest
    else if monLt m m' then
      if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: nfInsert m c rest

private def nfAdd (a b : NF4) : NF4 :=
  a.foldl (fun acc (m, c) => nfInsert m c acc) b

private def nfNeg (a : NF4) : NF4 :=
  a.map fun (m, c) => (m, -c)

private def nfMulTerm (m : Mon4) (c : Int) (b : NF4) : NF4 :=
  b.foldl (fun acc (m', c') => nfInsert (monMul m m') (c * c') acc) []

private def nfMul (a b : NF4) : NF4 :=
  a.foldl (fun acc (m, c) => nfAdd (nfMulTerm m c b) acc) []

private def norm4 : Poly4 → NF4
  | .const k => if k == 0 then [] else [((0, 0, 0, 0), k)]
  | .var ⟨0, _⟩ => [((1, 0, 0, 0), 1)]
  | .var ⟨1, _⟩ => [((0, 1, 0, 0), 1)]
  | .var ⟨2, _⟩ => [((0, 0, 1, 0), 1)]
  | .var ⟨3, _⟩ => [((0, 0, 0, 1), 1)]
  | .add p q => nfAdd (norm4 p) (norm4 q)
  | .neg p => nfNeg (norm4 p)
  | .mul p q => nfMul (norm4 p) (norm4 q)

private def rPow {R : Type} [CR R] (x : R) : Nat → R
  | 0 => CR.one
  | n + 1 => CR.mul x (rPow x n)

private theorem rPow_add {R : Type} [CR R] (x : R) (m n : Nat) :
    rPow x (m + n) = CR.mul (rPow x m) (rPow x n) := by
  induction m with
  | zero => simp [rPow, CR.one_mul]
  | succ k ih =>
    rw [Nat.succ_add, rPow, ih, rPow, CR.mul_assoc]

private def evalMon {R : Type} [CR R] (v : Fin 4 → R) (m : Mon4) : R :=
  CR.mul (CR.mul (rPow (v 0) m.1) (rPow (v 1) m.2.1))
         (CR.mul (rPow (v 2) m.2.2.1) (rPow (v 3) m.2.2.2))

private theorem evalMon_mul {R : Type} [CR R] (v : Fin 4 → R) (a b : Mon4) :
    evalMon v (monMul a b) = CR.mul (evalMon v a) (evalMon v b) := by
  simp only [evalMon, monMul, rPow_add]
  have swap4 : ∀ x1 x2 y1 y2 : R,
      CR.mul (CR.mul x1 x2) (CR.mul y1 y2) = CR.mul (CR.mul x1 y1) (CR.mul x2 y2) := by
    intro x1 x2 y1 y2
    rw [CR.mul_assoc, ← CR.mul_assoc x2 y1 y2, CR.mul_comm x2 y1, CR.mul_assoc y1 x2 y2, ← CR.mul_assoc]
  rw [swap4 (rPow (v 0) a.1) (rPow (v 0) b.1) (rPow (v 1) a.2.1) (rPow (v 1) b.2.1)]
  rw [swap4 (rPow (v 2) a.2.2.1) (rPow (v 2) b.2.2.1) (rPow (v 3) a.2.2.2) (rPow (v 3) b.2.2.2)]
  rw [swap4]

private def evalNF {R : Type} [CR R] (v : Fin 4 → R) : NF4 → R
  | [] => CR.zero
  | (m, c) :: rest => CR.add (CR.mul (CR.ofInt c) (evalMon v m)) (evalNF v rest)

private theorem evalNF_insert {R : Type} [CR R] (v : Fin 4 → R) (m : Mon4) (c : Int) (xs : NF4) :
    evalNF v (nfInsert m c xs) = CR.add (CR.mul (CR.ofInt c) (evalMon v m)) (evalNF v xs) := by
  induction xs with
  | nil =>
    unfold nfInsert
    cases hc : (c == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalNF, CR.add_zero]
    · have h0 : c = 0 := beq_iff_eq.mp hc
      subst h0; simp [evalNF, CR.ofInt, CR.ofNat, CR.zero_mul, CR.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    unfold nfInsert
    cases hm : (m == m')
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hlt : monLt m m'
      · simp only [Bool.false_eq_true, ↓reduceIte, evalNF, ih]
        rw [← CR.add_assoc, CR.add_comm (CR.mul (CR.ofInt c') (evalMon v m')), CR.add_assoc]
      · simp only [↓reduceIte]
        cases hc : (c == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, evalNF]
        · have h0 : c = 0 := beq_iff_eq.mp hc
          subst h0; simp [evalNF, CR.ofInt, CR.ofNat, CR.zero_mul, CR.zero_add]
    · have hmeq : m = m' := beq_iff_eq.mp hm
      subst hmeq
      simp only [↓reduceIte]
      cases hs : (c + c' == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, evalNF]
        rw [← CR.add_assoc, ← CR.right_distrib, ← CR.ofInt_add]
      · have hseq : c + c' = 0 := beq_iff_eq.mp hs
        simp only [↓reduceIte, evalNF]
        rw [← CR.add_assoc, ← CR.right_distrib, ← CR.ofInt_add, hseq]
        simp [CR.ofInt, CR.ofNat, CR.zero_mul, CR.zero_add]

private theorem evalNF_add {R : Type} [CR R] (v : Fin 4 → R) (a b : NF4) :
    evalNF v (nfAdd a b) = CR.add (evalNF v a) (evalNF v b) := by
  induction a generalizing b with
  | nil => simp [nfAdd, evalNF, CR.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [nfAdd, List.foldl_cons] at *
    rw [ih (nfInsert m c b), evalNF_insert, evalNF]
    rw [← CR.add_assoc, CR.add_comm (evalNF v tl), CR.add_assoc]

private theorem evalNF_neg {R : Type} [CR R] (v : Fin 4 → R) (a : NF4) :
    evalNF v (nfNeg a) = CR.neg (evalNF v a) := by
  induction a with
  | nil => simp [nfNeg, evalNF, CR.neg_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change evalNF v ((m, -c) :: nfNeg tl) = CR.neg (CR.add (CR.mul (CR.ofInt c) (evalMon v m)) (evalNF v tl))
    simp only [evalNF, ih, CR.neg_add_distrib]
    have hneg : CR.ofInt (R := R) (-c) = CR.neg (CR.ofInt c) := by
      have := CR.ofInt_mul (R := R) (-1) c
      have h1 : (-1 : Int) * c = -c := by omega
      rw [h1] at this
      rw [this]
      change CR.mul (CR.neg CR.one) (CR.ofInt c) = CR.neg (CR.ofInt c)
      rw [CR.neg_mul, CR.one_mul]
    rw [hneg, CR.neg_mul]

private theorem evalNF_mulTerm {R : Type} [CR R] (v : Fin 4 → R) (m : Mon4) (c : Int) (b : NF4) :
    evalNF v (nfMulTerm m c b) = CR.mul (CR.mul (CR.ofInt c) (evalMon v m)) (evalNF v b) := by
  have aux : ∀ acc : NF4,
      evalNF v (b.foldl (fun acc (m', c') => nfInsert (monMul m m') (c * c') acc) acc) =
      CR.add (CR.mul (CR.mul (CR.ofInt c) (evalMon v m)) (evalNF v b)) (evalNF v acc) := by
    induction b with
    | nil => intro acc; simp [evalNF, CR.mul_zero, CR.zero_add]
    | cons hd tl ih =>
      intro acc
      rcases hd with ⟨m', c'⟩
      simp only [List.foldl_cons]
      rw [ih, evalNF_insert, evalNF, CR.left_distrib, evalMon_mul, CR.ofInt_mul]
      have hterm : CR.mul (CR.mul (CR.ofInt c) (CR.ofInt c')) (CR.mul (evalMon v m) (evalMon v m')) =
          CR.mul (CR.mul (CR.ofInt c) (evalMon v m)) (CR.mul (CR.ofInt c') (evalMon v m')) := by
        rw [CR.mul_assoc, ← CR.mul_assoc (CR.ofInt c') (evalMon v m), CR.mul_comm (CR.ofInt c') (evalMon v m),
            CR.mul_assoc (evalMon v m), ← CR.mul_assoc]
      rw [hterm, ← CR.add_assoc, CR.add_comm _ (CR.mul (CR.mul (CR.ofInt c) (evalMon v m)) (CR.mul (CR.ofInt c') (evalMon v m'))), CR.add_assoc]
  simpa [nfMulTerm, evalNF, CR.add_zero] using aux []

private theorem evalNF_mul {R : Type} [CR R] (v : Fin 4 → R) (a b : NF4) :
    evalNF v (nfMul a b) = CR.mul (evalNF v a) (evalNF v b) := by
  have aux : ∀ acc : NF4,
      evalNF v (a.foldl (fun acc (m, c) => nfAdd (nfMulTerm m c b) acc) acc) =
      CR.add (CR.mul (evalNF v a) (evalNF v b)) (evalNF v acc) := by
    induction a with
    | nil => intro acc; simp [evalNF, CR.zero_mul, CR.zero_add]
    | cons hd tl ih =>
      intro acc
      rcases hd with ⟨m, c⟩
      simp only [List.foldl_cons]
      rw [ih, evalNF_add, evalNF_mulTerm, evalNF, CR.right_distrib]
      rw [← CR.add_assoc, CR.add_comm (CR.mul (evalNF v tl) (evalNF v b)), CR.add_assoc]
  simpa [nfMul, evalNF, CR.add_zero] using aux []

private def eval4 {R : Type} [CR R] (v : Fin 4 → R) : Poly4 → R
  | .const k => CR.ofInt k
  | .var i => v i
  | .add p q => CR.add (eval4 v p) (eval4 v q)
  | .neg p => CR.neg (eval4 v p)
  | .mul p q => CR.mul (eval4 v p) (eval4 v q)

private theorem eval4_eq_evalNF {R : Type} [CR R] (v : Fin 4 → R) (p : Poly4) :
    eval4 v p = evalNF v (norm4 p) := by
  induction p with
  | const k =>
    unfold eval4 norm4
    cases hk : (k == 0)
    · simp [evalNF, evalMon, rPow, CR.mul_one, CR.add_zero]
    · have h0 : k = 0 := beq_iff_eq.mp hk
      subst h0; simp [evalNF, CR.ofInt, CR.ofNat]
  | var i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => simp [eval4, norm4, evalNF, evalMon, rPow, CR.ofInt, CR.ofNat, CR.one_mul, CR.mul_one, CR.add_zero]
    | 1, _ => simp [eval4, norm4, evalNF, evalMon, rPow, CR.ofInt, CR.ofNat, CR.one_mul, CR.mul_one, CR.add_zero]
    | 2, _ => simp [eval4, norm4, evalNF, evalMon, rPow, CR.ofInt, CR.ofNat, CR.one_mul, CR.mul_one, CR.add_zero]
    | 3, _ => simp [eval4, norm4, evalNF, evalMon, rPow, CR.ofInt, CR.ofNat, CR.one_mul, CR.mul_one, CR.add_zero]
  | add p q ihp ihq => simp [eval4, norm4, evalNF_add, ihp, ihq]
  | neg p ihp => simp [eval4, norm4, evalNF_neg, ihp]
  | mul p q ihp ihq => simp [eval4, norm4, evalNF_mul, ihp, ihq]

private theorem poly4_eq_of_norm {R : Type} [CR R] (v : Fin 4 → R) (p q : Poly4)
    (h : norm4 p = norm4 q) : eval4 v p = eval4 v q := by
  rw [eval4_eq_evalNF, eval4_eq_evalNF, h]

/-! =========================================================================
    PILLAR A: Gaussian Integers Z[i], Base-B Circle Rank &
              Universal Mersenne-Prime Circle-Group Extinction
    ========================================================================= -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def gAdd (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def gMul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def gSq (a : GaussInt) : GaussInt := gMul a a
def gConj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def gNorm (a : GaussInt) : Int := a.re * a.re + a.im * a.im

def gPow (a : GaussInt) : Nat → GaussInt
  | 0 => ⟨1, 0⟩
  | n + 1 => gMul a (gPow a n)

/-- Iterated squaring `gIterSq z k = z^(2^k)` corresponding to `k` Diophantus angle doublings. -/
def gIterSq (a : GaussInt) : Nat → GaussInt
  | 0 => a
  | k + 1 => gSq (gIterSq a k)

/-- Theorem A1: Diophantus-Brahmagupta norm multiplicativity `N(z * w) = N(z) * N(w)`. -/
theorem gNorm_mul (a b : GaussInt) : gNorm (gMul a b) = gNorm a * gNorm b := by
  unfold gNorm gMul
  have h := poly4_eq_of_norm (R := Int)
    (fun i => match i with | 0 => a.re | 1 => a.im | 2 => b.re | 3 => b.im)
    (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
                (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
          (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
          (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
    (by decide)
  simpa [eval4, CR.add, CR.neg, CR.mul, Int.sub_eq_add_neg] using h

theorem gMul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold gMul; congr 1
  · rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm]

theorem gMul_assoc (a b c : GaussInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  unfold gMul; congr 1
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega

theorem gMul_one (a : GaussInt) : gMul a ⟨1, 0⟩ = a := by
  cases a; unfold gMul; simp

theorem gPow_add (a : GaussInt) (m n : Nat) : gPow a (m + n) = gMul (gPow a m) (gPow a n) := by
  induction m with
  | zero => simp [gPow, gMul]
  | succ k ih => rw [Nat.succ_add, gPow, ih, gPow, gMul_assoc]

theorem gIterSq_eq_gPow (a : GaussInt) (k : Nat) : gIterSq a k = gPow a (2 ^ k) := by
  induction k with
  | zero => simp [gIterSq, gPow, gMul]
  | succ m ih =>
    rw [gIterSq, gSq, ih, Nat.pow_succ, Nat.mul_two, gPow_add]

/-- Theorem A2: Exact norm of iterated Diophantus doubling `N(z^(2^k)) = N(z)^(2^k)`. -/
theorem gNorm_gPow (a : GaussInt) (n : Nat) : gNorm (gPow a n) = (gNorm a) ^ n := by
  induction n with
  | zero => simp [gPow, gNorm]
  | succ k ih => rw [gPow, gNorm_mul, ih, Int.pow_succ, Int.mul_comm]

theorem gNorm_gIterSq (a : GaussInt) (k : Nat) : gNorm (gIterSq a k) = (gNorm a) ^ (2 ^ k) := by
  rw [gIterSq_eq_gPow, gNorm_gPow]

/-- Theorem A3: Diophantus doubling formula `(p + i q)^2 = (p^2 - q^2) + i (2 p q)`. -/
theorem diophantus_double_formula (p q : Int) :
    gSq ⟨p, q⟩ = ⟨p * p - q * q, 2 * p * q⟩ := by
  unfold gSq gMul; congr 1
  simp only [Int.mul_comm q p]
  have : 2 * p * q = p * q + p * q := by
    rw [show (2 : Int) = 1 + 1 by rfl, Int.add_mul, Int.one_mul, Int.add_mul]
  exact this.symm

/-- Theorem A4: Inertness of 3 in `Z[i]`: `3 | (p^2 + q^2)` forces `3 | p` and `3 | q`. -/
theorem inert_mod3_sum_sq (p q : Int) (h : (p * p + q * q) % 3 = 0) :
    p % 3 = 0 ∧ q % 3 = 0 := by
  have hp : (p * p) % 3 = ((p % 3) * (p % 3)) % 3 := by rw [Int.mul_emod]
  have hq : (q * q) % 3 = ((q % 3) * (q % 3)) % 3 := by rw [Int.mul_emod]
  have hsum : ((p * p) % 3 + (q * q) % 3) % 3 = 0 := by
    rw [← Int.add_emod]; exact h
  rw [hp, hq] at hsum
  have rp0 : 0 ≤ p % 3 ∧ p % 3 < 3 := ⟨Int.emod_nonneg p (by omega), Int.emod_lt_of_pos p (by omega)⟩
  have rq0 : 0 ≤ q % 3 ∧ q % 3 < 3 := ⟨Int.emod_nonneg q (by omega), Int.emod_lt_of_pos q (by omega)⟩
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h1 | h1 | h1 <;>
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h2 | h2 | h2 <;>
  simp [h1, h2] at hsum ⊢

/-- Theorem A5: Parity of primitive hypotenuse: opposite-parity `(p, q)` gives odd `p^2 + q^2`. -/
theorem odd_hypotenuse_of_opp_parity (p q : Int) (h : (p - q) % 2 ≠ 0) :
    (p * p + q * q) % 2 = 1 := by
  have hp : (p * p) % 2 = ((p % 2) * (p % 2)) % 2 := by rw [Int.mul_emod]
  have hq : (q * q) % 2 = ((q % 2) * (q % 2)) % 2 := by rw [Int.mul_emod]
  have hsum : (p * p + q * q) % 2 = ((p * p) % 2 + (q * q) % 2) % 2 := by rw [Int.add_emod]
  have hsub : (p - q) % 2 = (p % 2 - q % 2) % 2 := by rw [Int.sub_emod]
  rw [hsum, hp, hq]
  rw [hsub] at h
  have rp : 0 ≤ p % 2 ∧ p % 2 < 2 := ⟨Int.emod_nonneg p (by omega), Int.emod_lt_of_pos p (by omega)⟩
  have rq : 0 ≤ q % 2 ∧ q % 2 < 2 := ⟨Int.emod_nonneg q (by omega), Int.emod_lt_of_pos q (by omega)⟩
  rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h1 | h1 <;>
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h2 | h2 <;>
  simp [h1, h2] at h ⊢

private theorem two_dvd_pow_two_succ (a : Nat) : (2 : Int) ∣ (2 : Int) ^ (a + 1) := by
  rw [Int.pow_succ]; exact Int.dvd_mul_left _ _

private theorem three_dvd_pow_three_succ (b : Nat) : (3 : Int) ∣ (3 : Int) ^ (b + 1) := by
  rw [Int.pow_succ]; exact Int.dvd_mul_left _ _

/-- Theorem A6 (Base-2 & Base-12 Rank-0 Circle Obstruction):
    No nontrivial primitive Pythagorean triple has a `{2, 3}`-smooth hypotenuse (`2^a * 3^b`). -/
theorem base2_base12_circle_rank_zero (p q : Int)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hcop : ¬ (p % 3 = 0 ∧ q % 3 = 0))
    (hopp : (p - q) % 2 ≠ 0)
    (a b : Nat) :
    p * p + q * q ≠ (2 : Int) ^ a * (3 : Int) ^ b := by
  intro heq
  have ha : a = 0 := by
    cases a with
    | zero => rfl
    | succ a' =>
      have h2 : (2 : Int) ∣ p * p + q * q := by
        rw [heq]; exact Int.dvd_trans (two_dvd_pow_two_succ a') (Int.dvd_mul_right _ _)
      have hodd := odd_hypotenuse_of_opp_parity p q hopp
      omega
  have hb : b = 0 := by
    cases b with
    | zero => rfl
    | succ b' =>
      have h3 : (3 : Int) ∣ p * p + q * q := by
        rw [heq]; exact Int.dvd_trans (three_dvd_pow_three_succ b') (Int.dvd_mul_left _ _)
      have hmod : (p * p + q * q) % 3 = 0 := Int.emod_eq_zero_of_dvd h3
      exact absurd (inert_mod3_sum_sq p q hmod) hcop
  subst ha; subst hb
  simp only [Int.pow_zero, Int.mul_one] at heq
  have h1 : 1 ≤ p * p := by
    rcases Int.lt_trichotomy p 0 with hlt | rfl | hgt
    · have : (-p) ≥ 1 := by omega
      have : (-p) * (-p) ≥ 1 := Int.mul_le_mul this this (by omega) (by omega)
      have : (-p) * (-p) = p * p := Int.neg_mul_neg p p
      omega
    · exact absurd rfl hp
    · exact Int.mul_le_mul hgt hgt (by omega) (by omega)
  have h2 : 1 ≤ q * q := by
    rcases Int.lt_trichotomy q 0 with hlt | rfl | hgt
    · have : (-q) ≥ 1 := by omega
      have : (-q) * (-q) ≥ 1 := Int.mul_le_mul this this (by omega) (by omega)
      have : (-q) * (-q) = q * q := Int.neg_mul_neg q q
      omega
    · exact absurd rfl hq
    · exact Int.mul_le_mul hgt hgt (by omega) (by omega)
  omega

/-- Theorem A7 (Base-10 & Base-60 Rank-1 Collapse):
    Any primitive `{2, 3, 5}`-smooth hypotenuse forces `a = b = 0`, collapsing to a pure power `5^c`.
    Adding prime `3` to base 10 contributes zero new terminating unit-circle points! -/
theorem base10_base60_hypotenuse_pure_pow5 (p q : Int)
    (hcop3 : ¬ (p % 3 = 0 ∧ q % 3 = 0))
    (hopp : (p - q) % 2 ≠ 0)
    (a b c : Nat)
    (heq : p * p + q * q = (2 : Int) ^ a * (3 : Int) ^ b * (5 : Int) ^ c) :
    a = 0 ∧ b = 0 ∧ p * p + q * q = (5 : Int) ^ c := by
  have ha : a = 0 := by
    cases a with
    | zero => rfl
    | succ a' =>
      have h2 : (2 : Int) ∣ p * p + q * q := by
        rw [heq]
        exact Int.dvd_trans (two_dvd_pow_two_succ a')
          (Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_right _ _))
      have hodd := odd_hypotenuse_of_opp_parity p q hopp
      omega
  have hb : b = 0 := by
    cases b with
    | zero => rfl
    | succ b' =>
      have h3 : (3 : Int) ∣ p * p + q * q := by
        rw [heq]
        exact Int.dvd_trans (three_dvd_pow_three_succ b')
          (Int.dvd_trans (Int.dvd_mul_left _ _) (Int.dvd_mul_right _ _))
      have hmod : (p * p + q * q) % 3 = 0 := Int.emod_eq_zero_of_dvd h3
      exact absurd (inert_mod3_sum_sq p q hmod) hcop3
  refine ⟨ha, hb, ?_⟩
  subst ha; subst hb
  simpa using heq

/-- Theorem A8 (Infinite Closure of the Base-60 Cyclic Generator `(3 + 4i) / 5`):
    Every power `(3 + 4i)^k` has exact norm `5^(2k)`, giving infinitely many closed base-60 circle points. -/
theorem base60_cyclic_gen_closure (k : Nat) :
    gNorm (gPow ⟨3, 4⟩ k) = (5 : Int) ^ (2 * k) := by
  rw [gNorm_gPow]
  have h5 : gNorm ⟨3, 4⟩ = (5 : Int) ^ 2 := by decide
  rw [h5, ← Int.pow_mul]

theorem base60_cyclic_gen_witnesses :
    gPow ⟨3, 4⟩ 1 = ⟨3, 4⟩ ∧
    gPow ⟨3, 4⟩ 2 = ⟨-7, 24⟩ ∧
    gPow ⟨3, 4⟩ 3 = ⟨-117, 44⟩ ∧
    gPow ⟨3, 4⟩ 4 = ⟨-527, -336⟩ := by
  decide

/-! ### Universal Mersenne-Prime Circle-Group Extinction Theorem (Pure-Init) -/

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hg with h1 | h2
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

private theorem nat_dvd_to_int_dvd {p : Nat} {a : Int} (h : p ∣ a.natAbs) : (p : Int) ∣ a := by
  rcases h with ⟨k, hk⟩
  cases a with
  | ofNat m =>
    refine ⟨(k : Int), ?_⟩
    have hm : m = p * k := hk
    rw [hm, Int.ofNat_eq_natCast, Int.natCast_mul]
  | negSucc m =>
    refine ⟨-(k : Int), ?_⟩
    have hm : m + 1 = p * k := hk
    have hm' : ((m + 1 : Nat) : Int) = (p : Int) * (k : Int) := by
      rw [hm, Int.natCast_mul]
    rw [Int.negSucc_eq, ← Int.natCast_succ, hm', Int.mul_neg]

private theorem prime_dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul] using this
  rcases prime_dvd_mul_nat hp hnat with ha | hb
  · left; exact nat_dvd_to_int_dvd ha
  · right; exact nat_dvd_to_int_dvd hb

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → natChoose m r = 0 := by
      intro m
      induction m with
      | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
      | succ t iht =>
        intro r hr
        cases r with
        | zero => omega
        | succ s =>
          simp only [natChoose, iht s (by omega), iht (s + 1) (by omega)]
    simp only [natChoose, ih, hgt k (k + 1) (by omega)]

private theorem nat_choose_mul_fact (n k : Nat) (hk : k ≤ n) :
    natChoose n k * natFact k * natFact (n - k) = natFact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ m ih =>
    cases k with
    | zero => simp [natChoose, natFact]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm; simp [natChoose_self, natFact]
      · have hjle : j ≤ m := by omega
        have hj1le : j + 1 ≤ m := by omega
        have h1 := ih j hjle
        have h2 := ih (j + 1) hj1le
        have hsub : m + 1 - (j + 1) = m - j := by omega
        have hmj : m - j = (m - (j + 1)) + 1 := by omega
        rw [natChoose, hsub]
        have hf1 : natFact (j + 1) = (j + 1) * natFact j := rfl
        have hf2 : natFact (m - j) = (m - j) * natFact (m - (j + 1)) := by
          rw [hmj]; rfl
        have hf3 : natFact (m + 1) = (m + 1) * natFact m := rfl
        rw [Nat.add_mul, Nat.add_mul]
        have term1 : natChoose m j * natFact (j + 1) * natFact (m - j) =
            (j + 1) * natFact m := by
          rw [hf1]
          calc natChoose m j * ((j + 1) * natFact j) * natFact (m - j)
              = (j + 1) * (natChoose m j * natFact j * natFact (m - j)) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (j + 1) * natFact m := by rw [h1]
        have term2 : natChoose m (j + 1) * natFact (j + 1) * natFact (m - j) =
            (m - j) * natFact m := by
          rw [hf2]
          calc natChoose m (j + 1) * natFact (j + 1) * ((m - j) * natFact (m - (j + 1)))
              = (m - j) * (natChoose m (j + 1) * natFact (j + 1) * natFact (m - (j + 1))) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (m - j) * natFact m := by rw [h2]
        rw [term1, term2, ← Nat.add_mul, show j + 1 + (m - j) = m + 1 by omega, hf3]

private theorem prime_not_dvd_factorial {p k : Nat} (hp : IsPrimeNat p) (hk : k < p) :
    ¬ (p ∣ natFact k) := by
  induction k with
  | zero =>
    intro h; simp [natFact] at h; have := hp.1; omega
  | succ j ih =>
    intro h
    rw [natFact] at h
    rcases prime_dvd_mul_nat hp h with h1 | h2
    · have : p ≤ j + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

private theorem prime_dvd_choose {p k : Nat} (hp : IsPrimeNat p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ natChoose p k := by
  have hfact := nat_choose_mul_fact p k (by omega)
  have hdvd : p ∣ natChoose p k * natFact k * natFact (p - k) := by
    rw [hfact]
    cases p with
    | zero => have := hp.1; omega
    | succ m => rw [natFact]; exact Nat.dvd_mul_right _ _
  rcases prime_dvd_mul_nat hp hdvd with h1 | h2
  · rcases prime_dvd_mul_nat hp h1 with hc | hfk
    · exact hc
    · exact absurd hfk (prime_not_dvd_factorial hp hkp)
  · exact absurd h2 (prime_not_dvd_factorial hp (by omega))

/-- Congruence of `GaussInt` modulo `m : Int`. -/
def gCong (m : Int) (a b : GaussInt) : Prop :=
  m ∣ (a.re - b.re) ∧ m ∣ (a.im - b.im)

private theorem gCong_refl (m : Int) (a : GaussInt) : gCong m a a := by
  exact ⟨by simp, by simp⟩

private theorem gCong_symm {m : Int} {a b : GaussInt} (h : gCong m a b) : gCong m b a := by
  refine ⟨?_, ?_⟩
  · have : b.re - a.re = -(a.re - b.re) := by omega
    rw [this]; exact Int.dvd_neg.mpr h.1
  · have : b.im - a.im = -(a.im - b.im) := by omega
    rw [this]; exact Int.dvd_neg.mpr h.2

private theorem gCong_trans {m : Int} {a b c : GaussInt} (h1 : gCong m a b) (h2 : gCong m b c) :
    gCong m a c := by
  refine ⟨?_, ?_⟩
  · have : a.re - c.re = (a.re - b.re) + (b.re - c.re) := by omega
    rw [this]; exact Int.dvd_add h1.1 h2.1
  · have : a.im - c.im = (a.im - b.im) + (b.im - c.im) := by omega
    rw [this]; exact Int.dvd_add h1.2 h2.2

private theorem gCong_add {m : Int} {a a' b b' : GaussInt}
    (ha : gCong m a a') (hb : gCong m b b') : gCong m (gAdd a b) (gAdd a' b') := by
  refine ⟨?_, ?_⟩
  · change m ∣ (a.re + b.re - (a'.re + b'.re))
    have : a.re + b.re - (a'.re + b'.re) = (a.re - a'.re) + (b.re - b'.re) := by omega
    rw [this]; exact Int.dvd_add ha.1 hb.1
  · change m ∣ (a.im + b.im - (a'.im + b'.im))
    have : a.im + b.im - (a'.im + b'.im) = (a.im - a'.im) + (b.im - b'.im) := by omega
    rw [this]; exact Int.dvd_add ha.2 hb.2

private theorem gCong_mul {m : Int} {a a' b b' : GaussInt}
    (ha : gCong m a a') (hb : gCong m b b') : gCong m (gMul a b) (gMul a' b') := by
  refine ⟨?_, ?_⟩
  · change m ∣ (a.re * b.re - a.im * b.im - (a'.re * b'.re - a'.im * b'.im))
    have h1 : a.re * b.re - a'.re * b'.re = (a.re - a'.re) * b.re + a'.re * (b.re - b'.re) := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    have h2 : a.im * b.im - a'.im * b'.im = (a.im - a'.im) * b.im + a'.im * (b.im - b'.im) := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    have h3 : a.re * b.re - a.im * b.im - (a'.re * b'.re - a'.im * b'.im) =
        (a.re * b.re - a'.re * b'.re) - (a.im * b.im - a'.im * b'.im) := by omega
    rw [h3, h1, h2]
    exact Int.dvd_sub
      (Int.dvd_add (Int.dvd_mul_of_dvd_left ha.1) (Int.dvd_mul_of_dvd_right hb.1))
      (Int.dvd_add (Int.dvd_mul_of_dvd_left ha.2) (Int.dvd_mul_of_dvd_right hb.2))
  · change m ∣ (a.re * b.im + a.im * b.re - (a'.re * b'.im + a'.im * b'.re))
    have h1 : a.re * b.im - a'.re * b'.im = (a.re - a'.re) * b.im + a'.re * (b.im - b'.im) := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    have h2 : a.im * b.re - a'.im * b'.re = (a.im - a'.im) * b.re + a'.im * (b.re - b'.re) := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    have h3 : a.re * b.im + a.im * b.re - (a'.re * b'.im + a'.im * b'.re) =
        (a.re * b.im - a'.re * b'.im) + (a.im * b.re - a'.im * b'.re) := by omega
    rw [h3, h1, h2]
    exact Int.dvd_add
      (Int.dvd_add (Int.dvd_mul_of_dvd_left ha.1) (Int.dvd_mul_of_dvd_right hb.2))
      (Int.dvd_add (Int.dvd_mul_of_dvd_left ha.2) (Int.dvd_mul_of_dvd_right hb.1))

private def gScale (c : Int) (z : GaussInt) : GaussInt := ⟨c * z.re, c * z.im⟩

private def gSum (f : Nat → GaussInt) : Nat → GaussInt
  | 0 => ⟨0, 0⟩
  | n + 1 => gAdd (gSum f n) (f n)

private theorem gAdd_assoc (a b c : GaussInt) : gAdd (gAdd a b) c = gAdd a (gAdd b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  dsimp only [gAdd]; congr 1 <;> omega

private theorem gAdd_comm (a b : GaussInt) : gAdd a b = gAdd b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold gAdd; congr 1 <;> omega

private theorem gAdd_zero (a : GaussInt) : gAdd a ⟨0, 0⟩ = a := by
  cases a; unfold gAdd; simp

private theorem gZero_add (a : GaussInt) : gAdd ⟨0, 0⟩ a = a := by
  cases a; unfold gAdd; simp

private theorem gMul_add_left (a b c : GaussInt) :
    gMul a (gAdd b c) = gAdd (gMul a b) (gMul a c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  unfold gMul gAdd; congr 1 <;> simp only [Int.mul_add] <;> omega

private theorem gMul_add_right (a b c : GaussInt) :
    gMul (gAdd a b) c = gAdd (gMul a c) (gMul b c) := by
  rw [gMul_comm, gMul_add_left, gMul_comm c a, gMul_comm c b]

private theorem gMul_gSum_left (a : GaussInt) (f : Nat → GaussInt) (n : Nat) :
    gMul a (gSum f n) = gSum (fun k => gMul a (f k)) n := by
  induction n with
  | zero => simp [gSum, gMul]
  | succ k ih => rw [gSum, gMul_add_left, ih, gSum]

private theorem gSum_add (f g : Nat → GaussInt) (n : Nat) :
    gSum (fun k => gAdd (f k) (g k)) n = gAdd (gSum f n) (gSum g n) := by
  induction n with
  | zero => simp [gSum, gAdd]
  | succ k ih =>
    rw [gSum, ih, gSum, gSum]
    rw [gAdd_assoc, ← gAdd_assoc (gSum g k), gAdd_comm (gSum g k) (f k), gAdd_assoc (f k), ← gAdd_assoc]

private theorem gSum_shift (f : Nat → GaussInt) (n : Nat) :
    gSum f (n + 1) = gAdd (f 0) (gSum (fun k => f (k + 1)) n) := by
  induction n with
  | zero => simp [gSum, gAdd]
  | succ k ih => rw [gSum, ih, gSum, gAdd_assoc]

private theorem gBinom (a b : GaussInt) (n : Nat) :
    gPow (gAdd a b) n =
      gSum (fun k => gScale (natChoose n k : Int) (gMul (gPow a k) (gPow b (n - k)))) (n + 1) := by
  induction n with
  | zero =>
    simp [gPow, gSum, gScale, gMul, gAdd, natChoose]
  | succ m ih =>
    rw [gPow, ih, gMul_add_right, gMul_gSum_left, gMul_gSum_left]
    have hA : gSum (fun k => gMul a (gScale (natChoose m k : Int) (gMul (gPow a k) (gPow b (m - k))))) (m + 1) =
        gAdd (gSum (fun k => gScale (natChoose m k : Int) (gMul (gPow a (k + 1)) (gPow b (m - k)))) m)
             (gPow a (m + 1)) := by
      rw [gSum]
      have hterm : ∀ k, gMul a (gScale (natChoose m k : Int) (gMul (gPow a k) (gPow b (m - k)))) =
          gScale (natChoose m k : Int) (gMul (gPow a (k + 1)) (gPow b (m - k))) := by
        intro k
        have hsc : ∀ c : Int, ∀ x y : GaussInt, gMul x (gScale c y) = gScale c (gMul x y) := by
          intro c x y; cases x; cases y; unfold gMul gScale
          congr 1 <;> simp only [Int.mul_sub, Int.mul_add, Int.mul_left_comm]
        rw [hsc, ← gMul_assoc, ← gPow]
      have hlast : gMul a (gScale (natChoose m m : Int) (gMul (gPow a m) (gPow b (m - m)))) =
          gPow a (m + 1) := by
        rw [natChoose_self, Nat.sub_self, gPow, gMul_one]
        change gMul a (gScale 1 (gPow a m)) = gMul a (gPow a m)
        have : ∀ x : GaussInt, gScale 1 x = x := by intro x; cases x; simp [gScale]
        rw [this]
      rw [hlast]
      congr 1
      have heq : ∀ n (f1 f2 : Nat → GaussInt), (∀ k, f1 k = f2 k) → gSum f1 n = gSum f2 n := by
        intro n f1 f2 hf; induction n with
        | zero => rfl
        | succ r ihr => simp [gSum, ihr, hf]
      exact heq m _ _ hterm
    have hB : gSum (fun k => gMul b (gScale (natChoose m k : Int) (gMul (gPow a k) (gPow b (m - k))))) (m + 1) =
        gAdd (gPow b (m + 1))
             (gSum (fun k => gScale (natChoose m (k + 1) : Int) (gMul (gPow a (k + 1)) (gPow b (m - k)))) m) := by
      rw [gSum_shift]
      have hfirst : gMul b (gScale (natChoose m 0 : Int) (gMul (gPow a 0) (gPow b (m - 0)))) =
          gPow b (m + 1) := by
        simp [natChoose, gPow, gMul, gScale]
      rw [hfirst]
      congr 1
      have heq : ∀ n (f1 f2 : Nat → GaussInt), (∀ k < n, f1 k = f2 k) → gSum f1 n = gSum f2 n := by
        intro n f1 f2 hf; induction n with
        | zero => rfl
        | succ r ihr =>
          rw [gSum, gSum, ihr (fun k hk => hf k (by omega)), hf r (by omega)]
      refine heq m _ _ (fun k hk => ?_)
      have hsc : ∀ c : Int, ∀ x y : GaussInt, gMul x (gScale c y) = gScale c (gMul x y) := by
        intro c x y; cases x; cases y; unfold gMul gScale
        congr 1 <;> simp only [Int.mul_sub, Int.mul_add, Int.mul_left_comm]
      rw [hsc]
      congr 1
      have hsub : m - (k + 1) + 1 = m - k := by omega
      calc gMul b (gMul (gPow a (k + 1)) (gPow b (m - (k + 1))))
          = gMul (gPow a (k + 1)) (gMul b (gPow b (m - (k + 1)))) := by
            rw [← gMul_assoc, gMul_comm b (gPow a (k + 1)), gMul_assoc]
        _ = gMul (gPow a (k + 1)) (gPow b (m - (k + 1) + 1)) := rfl
        _ = gMul (gPow a (k + 1)) (gPow b (m - k)) := by rw [hsub]
    rw [hA, hB]
    have hRHS : gSum (fun k => gScale (natChoose (m + 1) k : Int) (gMul (gPow a k) (gPow b (m + 1 - k)))) (m + 2) =
        gAdd (gAdd (gPow b (m + 1))
          (gSum (fun k => gScale ((natChoose m k + natChoose m (k + 1) : Nat) : Int)
            (gMul (gPow a (k + 1)) (gPow b (m - k)))) m))
          (gPow a (m + 1)) := by
      rw [gSum, gSum_shift]
      have hlast : gScale (natChoose (m + 1) (m + 1) : Int) (gMul (gPow a (m + 1)) (gPow b (m + 1 - (m + 1)))) =
          gPow a (m + 1) := by
        rw [natChoose_self, Nat.sub_self, gPow, gMul_one]
        cases gPow a (m + 1); simp [gScale]
      have hfirst : gScale (natChoose (m + 1) 0 : Int) (gMul (gPow a 0) (gPow b (m + 1 - 0))) =
          gPow b (m + 1) := by
        simp [natChoose, gPow, gMul, gScale]
      rw [hlast, hfirst]
      congr 2
      have heq : ∀ n (f1 f2 : Nat → GaussInt), (∀ k, f1 k = f2 k) → gSum f1 n = gSum f2 n := by
        intro n f1 f2 hf; induction n with
        | zero => rfl
        | succ r ihr => rw [gSum, gSum, ihr, hf]
      refine heq m _ _ (fun k => ?_)
      rw [natChoose, show m + 1 - (k + 1) = m - k by omega]
    rw [hRHS]
    have hsplit : gSum (fun k => gScale ((natChoose m k + natChoose m (k + 1) : Nat) : Int)
          (gMul (gPow a (k + 1)) (gPow b (m - k)))) m =
        gAdd (gSum (fun k => gScale (natChoose m k : Int) (gMul (gPow a (k + 1)) (gPow b (m - k)))) m)
             (gSum (fun k => gScale (natChoose m (k + 1) : Int) (gMul (gPow a (k + 1)) (gPow b (m - k)))) m) := by
      rw [← gSum_add]
      have heq : ∀ n (f1 f2 : Nat → GaussInt), (∀ k, f1 k = f2 k) → gSum f1 n = gSum f2 n := by
        intro n f1 f2 hf; induction n with
        | zero => rfl
        | succ r ihr => rw [gSum, gSum, ihr, hf]
      refine heq m _ _ (fun k => ?_)
      cases gMul (gPow a (k + 1)) (gPow b (m - k)) with | mk r i =>
      unfold gScale gAdd
      congr 1 <;> simp [Int.natCast_add, Int.add_mul]
    rw [hsplit]
    let S1 := gSum (fun k => gScale (natChoose m k : Int) (gMul (gPow a (k + 1)) (gPow b (m - k)))) m
    let S2 := gSum (fun k => gScale (natChoose m (k + 1) : Int) (gMul (gPow a (k + 1)) (gPow b (m - k)))) m
    let A := gPow a (m + 1)
    let B := gPow b (m + 1)
    change gAdd (gAdd S1 A) (gAdd B S2) = gAdd (gAdd B (gAdd S1 S2)) A
    calc gAdd (gAdd S1 A) (gAdd B S2)
        = gAdd S1 (gAdd A (gAdd B S2)) := gAdd_assoc S1 A (gAdd B S2)
      _ = gAdd S1 (gAdd (gAdd B S2) A) := by rw [gAdd_comm A (gAdd B S2)]
      _ = gAdd (gAdd S1 (gAdd B S2)) A := (gAdd_assoc S1 (gAdd B S2) A).symm
      _ = gAdd (gAdd (gAdd S1 B) S2) A := by rw [gAdd_assoc S1 B S2]
      _ = gAdd (gAdd (gAdd B S1) S2) A := by rw [gAdd_comm S1 B]
      _ = gAdd (gAdd B (gAdd S1 S2)) A := by rw [gAdd_assoc B S1 S2]

private theorem gCong_freshman {p : Nat} (hp : IsPrimeNat p) (a b : GaussInt) :
    gCong (p : Int) (gPow (gAdd a b) p) (gAdd (gPow a p) (gPow b p)) := by
  rw [gBinom]
  have hp1 : 1 ≤ p := by have := hp.1; omega
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [gSum, gSum_shift]
  have h0 : gScale (natChoose (m + 1) 0 : Int) (gMul (gPow a 0) (gPow b (m + 1 - 0))) = gPow b (m + 1) := by
    simp [natChoose, gPow, gMul, gScale]
  have hl : gScale (natChoose (m + 1) (m + 1) : Int) (gMul (gPow a (m + 1)) (gPow b (m + 1 - (m + 1)))) =
      gPow a (m + 1) := by
    rw [natChoose_self, Nat.sub_self, gPow, gMul_one]
    cases gPow a (m + 1); simp [gScale]
  rw [h0, hl]
  have hmid : gCong (↑(m + 1) : Int)
      (gSum (fun k => gScale (natChoose (m + 1) (k + 1) : Int)
        (gMul (gPow a (k + 1)) (gPow b (m + 1 - (k + 1))))) m) ⟨0, 0⟩ := by
    have aux : ∀ n, n ≤ m →
        gCong (↑(m + 1) : Int)
          (gSum (fun k => gScale (natChoose (m + 1) (k + 1) : Int)
            (gMul (gPow a (k + 1)) (gPow b (m + 1 - (k + 1))))) n) ⟨0, 0⟩ := by
      intro n hn
      induction n with
      | zero => exact gCong_refl _ _
      | succ t iht =>
        rw [gSum]
        have hc : m + 1 ∣ natChoose (m + 1) (t + 1) :=
          prime_dvd_choose hp (by omega) (by omega)
        have hci : (↑(m + 1) : Int) ∣ (natChoose (m + 1) (t + 1) : Int) :=
          Int.ofNat_dvd.mpr hc
        have hterm : gCong (↑(m + 1) : Int)
            (gScale (natChoose (m + 1) (t + 1) : Int)
              (gMul (gPow a (t + 1)) (gPow b (m + 1 - (t + 1))))) ⟨0, 0⟩ := by
          refine ⟨?_, ?_⟩ <;> simp [gScale]
          · exact Int.dvd_mul_of_dvd_left hci
          · exact Int.dvd_mul_of_dvd_left hci
        simpa [gAdd_zero] using gCong_add (iht (by omega)) hterm
    exact aux m (Nat.le_refl m)
  have h1 := gCong_add (gCong_add (gCong_refl (↑(m + 1) : Int) (gPow b (m + 1))) hmid)
    (gCong_refl (↑(m + 1) : Int) (gPow a (m + 1)))
  rw [gAdd_zero, gAdd_comm (gPow b (m + 1)) (gPow a (m + 1))] at h1
  exact h1

private theorem int_fermat_little {p : Nat} (hp : IsPrimeNat p) (x : Int) :
    (p : Int) ∣ (x ^ p - x) := by
  have hnat : ∀ n : Nat, (p : Int) ∣ ((n : Int) ^ p - (n : Int)) := by
    intro n
    induction n with
    | zero =>
      have hp0 : p ≠ 0 := by have := hp.1; omega
      cases p with
      | zero => exact absurd rfl hp0
      | succ m => simp [Int.zero_pow]
    | succ k ih =>
      have hf := (gCong_freshman hp ⟨(k : Int), 0⟩ ⟨1, 0⟩).1
      have hreal : ∀ z : Int, ∀ e : Nat, (gPow ⟨z, 0⟩ e).re = z ^ e ∧ (gPow ⟨z, 0⟩ e).im = 0 := by
        intro z e
        induction e with
        | zero => simp [gPow]
        | succ t iht =>
          rw [gPow, gMul]
          simp [iht.1, iht.2, Int.pow_succ, Int.mul_comm]
      have hl : (gPow (gAdd ⟨(k : Int), 0⟩ ⟨1, 0⟩) p).re = ((k + 1 : Nat) : Int) ^ p := by
        have := (hreal ((k + 1 : Nat) : Int) p).1
        simpa [gAdd, Int.natCast_add] using this
      have hr : (gAdd (gPow ⟨(k : Int), 0⟩ p) (gPow ⟨1, 0⟩ p)).re = (k : Int) ^ p + 1 := by
        simp [gAdd, (hreal (k : Int) p).1, (hreal 1 p).1, Int.one_pow]
      rw [hl, hr] at hf
      have hcomb : ((k + 1 : Nat) : Int) ^ p - ((k + 1 : Nat) : Int) =
          (((k + 1 : Nat) : Int) ^ p - ((k : Int) ^ p + 1)) + ((k : Int) ^ p - (k : Int)) := by omega
      rw [hcomb]
      exact Int.dvd_add hf ih
  cases x with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hpos := hnat (n + 1)
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [hneg]
    by_cases hp2 : p = 2
    · subst hp2
      have : (-((n + 1 : Nat) : Int)) ^ 2 - -((n + 1 : Nat) : Int) =
          ((n + 1 : Nat) : Int) ^ 2 - ((n + 1 : Nat) : Int) + 2 * ((n + 1 : Nat) : Int) := by
        simp [Int.pow_succ, Int.neg_mul, Int.mul_neg]; omega
      rw [this]
      exact Int.dvd_add hpos (Int.dvd_mul_right 2 _)
    · have hodd : p % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one p with he | ho
        · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
          rcases hp.2 2 h2 with h1 | h2eq
          · omega
          · exact absurd h2eq.symm hp2
        · exact ho
      have hpow_neg : ∀ (z : Int) (t : Nat), (-z) ^ (2 * t + 1) = -(z ^ (2 * t + 1)) := by
        intro z t
        induction t with
        | zero => simp [Int.pow_succ]
        | succ u ihu =>
          have hstep : 2 * (u + 1) + 1 = (2 * u + 1) + 2 := by omega
          rw [hstep, Int.pow_add (-z) (2 * u + 1) 2, Int.pow_add z (2 * u + 1) 2, ihu]
          have hsq : (-z) ^ 2 = z ^ 2 := by simp [Int.pow_succ, Int.neg_mul, Int.mul_neg]
          rw [hsq, Int.neg_mul]
      obtain ⟨t, rfl⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
      rw [hpow_neg _ t]
      have : -(((n + 1 : Nat) : Int) ^ (2 * t + 1)) - -((n + 1 : Nat) : Int) =
          -(((n + 1 : Nat) : Int) ^ (2 * t + 1) - ((n + 1 : Nat) : Int)) := by omega
      rw [this]
      exact Int.dvd_neg.mpr hpos

private theorem gPow_i_mod4_3 (e : Nat) (he : e % 4 = 3) : gPow ⟨0, 1⟩ e = ⟨0, -1⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 4 * k + 3 := ⟨e / 4, by omega⟩
  clear he
  induction k with
  | zero => decide
  | succ t iht =>
    have h : 4 * (t + 1) + 3 = (4 * t + 3) + 4 := by omega
    rw [h, gPow_add, iht]
    have h4 : gPow ⟨0, 1⟩ 4 = ⟨1, 0⟩ := by decide
    rw [h4, gMul_one]

/-- Theorem A9 (Gaussian Frobenius on Inert Primes `ℓ ≡ 3 (mod 4)`):
    `(p + i q)^ℓ ≡ p - i q (mod ℓ)` in `Z[i]`, hence `(p + i q)^(ℓ + 1) ≡ p^2 + q^2 (mod ℓ)`
    has imaginary part divisible by `ℓ`! -/
theorem gaussian_frobenius_inert {ℓ : Nat} (hℓ : IsPrimeNat ℓ) (hmod4 : ℓ % 4 = 3) (p q : Int) :
    gCong (ℓ : Int) (gPow ⟨p, q⟩ ℓ) ⟨p, -q⟩ := by
  have hsplit : (⟨p, q⟩ : GaussInt) = gAdd ⟨p, 0⟩ (gMul ⟨q, 0⟩ ⟨0, 1⟩) := by
    simp [gAdd, gMul]
  rw [hsplit]
  have hf := gCong_freshman hℓ ⟨p, 0⟩ (gMul ⟨q, 0⟩ ⟨0, 1⟩)
  have hreal : ∀ z : Int, ∀ e : Nat, gPow ⟨z, 0⟩ e = ⟨z ^ e, 0⟩ := by
    intro z e; induction e with
    | zero => simp [gPow]
    | succ t iht => rw [gPow, iht, gMul]; congr 1 <;> simp [Int.pow_succ, Int.mul_comm]
  have hpow_mul : ∀ x y : GaussInt, ∀ e : Nat, gPow (gMul x y) e = gMul (gPow x e) (gPow y e) := by
    intro x y e; induction e with
    | zero => simp [gPow, gMul]
    | succ t iht =>
      rw [gPow, iht, gPow, gPow]
      rw [gMul_assoc, ← gMul_assoc y (gPow x t), gMul_comm y (gPow x t), gMul_assoc (gPow x t), ← gMul_assoc]
  rw [hreal p ℓ, hpow_mul ⟨q, 0⟩ ⟨0, 1⟩ ℓ, hreal q ℓ, gPow_i_mod4_3 ℓ hmod4] at hf
  have hsimp : gAdd ⟨p ^ ℓ, 0⟩ (gMul ⟨q ^ ℓ, 0⟩ ⟨0, -1⟩) = ⟨p ^ ℓ, -(q ^ ℓ)⟩ := by
    simp [gAdd, gMul]
  rw [hsimp] at hf
  refine gCong_trans hf ⟨int_fermat_little hℓ p, ?_⟩
  have hq : -(q ^ ℓ) - (-q) = -(q ^ ℓ - q) := by omega
  rw [hq]
  exact Int.dvd_neg.mpr (int_fermat_little hℓ q)

theorem gaussian_inert_pow_succ_im_dvd {ℓ : Nat} (hℓ : IsPrimeNat ℓ) (hmod4 : ℓ % 4 = 3)
    (p q : Int) : (ℓ : Int) ∣ (gPow ⟨p, q⟩ (ℓ + 1)).im := by
  have h1 : gPow ⟨p, q⟩ (ℓ + 1) = gMul ⟨p, q⟩ (gPow ⟨p, q⟩ ℓ) := rfl
  rw [h1]
  have h2 := gCong_mul (gCong_refl (ℓ : Int) ⟨p, q⟩) (gaussian_frobenius_inert hℓ hmod4 p q)
  have him : (gMul ⟨p, q⟩ ⟨p, -q⟩).im = 0 := by
    dsimp only [gMul]
    rw [Int.mul_neg, Int.mul_comm q p, Int.add_left_neg]
  simpa [him] using h2.2

/-- Theorem A10 (Universal Mersenne-Prime Circle-Group Extinction Theorem):
    For EVERY Mersenne prime `ℓ = 2^r - 1` (`r ≥ 2`) and EVERY integer pair `(p, q)` with
    `ℓ ∤ p` and `ℓ ∤ q`, iterated Diophantus angle doubling MUST hit a step `1 ≤ k ≤ r - 1`
    where `ℓ ∣ Re((p + i q)^(2^k))` AND `ℓ ∤ Im((p + i q)^(2^k))` (zero gcd cancellation!). -/
theorem universal_mersenne_circle_extinction {r ℓ : Nat}
    (hr : 2 ≤ r) (hM : ℓ + 1 = 2 ^ r) (hℓ : IsPrimeNat ℓ)
    (p q : Int) (hp : ¬ ((ℓ : Int) ∣ p)) (hq : ¬ ((ℓ : Int) ∣ q)) :
    ∃ k, 1 ≤ k ∧ k ≤ r - 1 ∧
      (ℓ : Int) ∣ (gIterSq ⟨p, q⟩ k).re ∧ ¬ ((ℓ : Int) ∣ (gIterSq ⟨p, q⟩ k).im) := by
  have h2xy : ∀ x y : Int, x * y + y * x = 2 * x * y := fun x y => by
    rw [Int.mul_comm y x, show (2 : Int) = 1 + 1 by rfl, Int.add_mul, Int.one_mul, Int.add_mul]
  have hmod4 : ℓ % 4 = 3 := by
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    have h4 : 4 ∣ 2 ^ (t + 2) := by
      rw [Nat.pow_add]; exact Nat.dvd_mul_left 4 _
    omega
  have hodd : ¬ ((ℓ : Int) ∣ 2) := by
    intro h2
    have hnat : ℓ ∣ 2 := Int.ofNat_dvd.mp h2
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega) hnat
    omega
  have htop : (ℓ : Int) ∣ (gIterSq ⟨p, q⟩ r).im := by
    rw [gIterSq_eq_gPow, ← hM]
    exact gaussian_inert_pow_succ_im_dvd hℓ hmod4 p q
  have hbot : ¬ ((ℓ : Int) ∣ (gIterSq ⟨p, q⟩ 1).im) := by
    have him1 : (gIterSq ⟨p, q⟩ 1).im = 2 * p * q := by
      dsimp only [gIterSq, gSq, gMul]; exact h2xy p q
    rw [him1]
    intro h
    rcases prime_dvd_mul_int hℓ h with h2p | hqd
    · rcases prime_dvd_mul_int hℓ h2p with h2 | hpd
      · exact hodd h2
      · exact hp hpd
    · exact hq hqd
  -- Descent from r down to 1: find k with 1 ≤ k < r, ¬ ℓ | im(k), and ℓ | im(k + 1)
  have descent : ∀ m, 1 ≤ m → m ≤ r → (ℓ : Int) ∣ (gIterSq ⟨p, q⟩ m).im →
      ∃ k, 1 ≤ k ∧ k < m ∧
        (ℓ : Int) ∣ (gIterSq ⟨p, q⟩ k).re ∧ ¬ ((ℓ : Int) ∣ (gIterSq ⟨p, q⟩ k).im) := by
    intro m hm1 hmr hdiv
    induction m with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; exact absurd hdiv hbot
      · have hj1 : 1 ≤ j := by omega
        by_cases hjdiv : (ℓ : Int) ∣ (gIterSq ⟨p, q⟩ j).im
        · obtain ⟨k, hk1, hkj, hre, him⟩ := ih hj1 (by omega) hjdiv
          exact ⟨k, hk1, by omega, hre, him⟩
        · refine ⟨j, hj1, by omega, ?_, hjdiv⟩
          have hsqim : (gIterSq ⟨p, q⟩ (j + 1)).im =
              2 * (gIterSq ⟨p, q⟩ j).re * (gIterSq ⟨p, q⟩ j).im := by
            dsimp only [gIterSq, gSq, gMul]; exact h2xy _ _
          rw [hsqim] at hdiv
          rcases prime_dvd_mul_int hℓ hdiv with h2re | himd
          · rcases prime_dvd_mul_int hℓ h2re with h2 | hre
            · exact absurd h2 hodd
            · exact hre
          · exact absurd himd hjdiv
  obtain ⟨k, hk1, hkr, hre, him⟩ := descent r (by omega) (Nat.le_refl r) htop
  exact ⟨k, hk1, by omega, hre, him⟩

/-- Theorem A11 (Universal Plimpton 322 Base-60 Two-Doubling Extinction):
    NO integer pair `(p, q)` with `7 ∤ p` and `7 ∤ q` — in particular ZERO Plimpton 322
    5-smooth pairs in ALL of `ℤ²` — survives two Diophantus angle doublings in base 60! -/
theorem plimpton_base60_extinct_by_step2 (p q : Int)
    (hp : ¬ ((7 : Int) ∣ p)) (hq : ¬ ((7 : Int) ∣ q)) :
    ((7 : Int) ∣ (gIterSq ⟨p, q⟩ 1).re ∧ ¬ ((7 : Int) ∣ (gIterSq ⟨p, q⟩ 1).im)) ∨
    ((7 : Int) ∣ (gIterSq ⟨p, q⟩ 2).re ∧ ¬ ((7 : Int) ∣ (gIterSq ⟨p, q⟩ 2).im)) := by
  have h7 : IsPrimeNat 7 := ⟨by decide, fun d hd => by
    have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
    match d, hle with
    | 0, _ => simp at hd
    | 1, _ => left; rfl
    | 2, _ => exact absurd hd (by decide)
    | 3, _ => exact absurd hd (by decide)
    | 4, _ => exact absurd hd (by decide)
    | 5, _ => exact absurd hd (by decide)
    | 6, _ => exact absurd hd (by decide)
    | 7, _ => right; rfl⟩
  obtain ⟨k, hk1, hk2, hre, him⟩ := universal_mersenne_circle_extinction (r := 3) (ℓ := 7)
    (by omega) (by decide) h7 p q hp hq
  have hkcases : k = 1 ∨ k = 2 := by omega
  rcases hkcases with rfl | rfl
  · left; exact ⟨hre, him⟩
  · right; exact ⟨hre, him⟩

/-- Theorem A12 (Universal Base-2 Single-Doubling Extinction, `ℓ = 3, r = 2`). -/
theorem plimpton_base2_extinct_step1 (p q : Int)
    (hp : ¬ ((3 : Int) ∣ p)) (hq : ¬ ((3 : Int) ∣ q)) :
    (3 : Int) ∣ (gIterSq ⟨p, q⟩ 1).re ∧ ¬ ((3 : Int) ∣ (gIterSq ⟨p, q⟩ 1).im) := by
  have h3 : IsPrimeNat 3 := ⟨by decide, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
    match d, hle with
    | 0, _ => simp at hd
    | 1, _ => left; rfl
    | 2, _ => exact absurd hd (by decide)
    | 3, _ => right; rfl⟩
  obtain ⟨k, hk1, hk2, hre, him⟩ := universal_mersenne_circle_extinction (r := 2) (ℓ := 3)
    (by omega) (by decide) h3 p q hp hq
  have : k = 1 := by omega
  subst this; exact ⟨hre, him⟩

/-- Theorem A13 (Exhaustive Finite-Field Certificates for Mersenne `ℓ = 3, 7, 31` + 4 Plimpton Step-1 Survivors). -/
private def checkMersenneAll (r ℓ : Nat) : Bool :=
  (List.range (ℓ - 1)).all fun p0 =>
    let p := p0 + 1
    (List.range (ℓ - 1)).all fun q0 =>
      let q := q0 + 1
      let rec go : Nat → Nat → Nat → Bool
        | 0, _, _ => false
        | k + 1, x, y =>
          let x' := (x * x + ℓ * ℓ - (y * y) % ℓ) % ℓ
          let y' := (2 * x * y) % ℓ
          if x' == 0 && y' != 0 then true else go k x' y'
      go (r - 1) p q

theorem mersenne_exhaustive_3_7_31 :
    checkMersenneAll 2 3 = true ∧
    checkMersenneAll 3 7 = true ∧
    checkMersenneAll 5 31 = true := by
  decide

theorem plimpton_step1_survivors_killed_by_7_at_step2 :
    (gIterSq ⟨2, 1⟩ 2).re = -7 ∧ (gIterSq ⟨2, 1⟩ 2).re % 7 = 0 ∧
    (gIterSq ⟨3, 2⟩ 2).re = -119 ∧ (gIterSq ⟨3, 2⟩ 2).re % 7 = 0 ∧
    (gIterSq ⟨4, 1⟩ 2).re = 161 ∧ (gIterSq ⟨4, 1⟩ 2).re % 7 = 0 ∧
    (gIterSq ⟨5, 4⟩ 2).re = -1519 ∧ (gIterSq ⟨5, 4⟩ 2).re % 7 = 0 := by
  decide

/-! =========================================================================
    PILLAR B: Omar Khayyam (1070) Conic-Pencil Classification =
              Ferrari-Lagrange Resolvent Cubic (Universal over Any CR R)
    ========================================================================= -/

section Khayyam
variable {R : Type} [CR R]

/-- Khayyam 1-parameter conic pencil `Q_λ(x, y) = -λ x^2 + a x y + y^2 + c x + (b + λ) y`. -/
def khayyamPencil (a b c lam x y : R) : R :=
  CR.add
    (CR.add
      (CR.add (CR.mul (CR.neg lam) (CR.sq x)) (CR.mul (CR.mul a x) y))
      (CR.sq y))
    (CR.add (CR.mul c x) (CR.mul (CR.add b lam) y))

/-- Monic cubic `f(x) = x^3 + a x^2 + b x + c`. -/
def monicCubic (a b c x : R) : R :=
  CR.add (CR.add (CR.add (CR.cube x) (CR.mul a (CR.sq x))) (CR.mul b x)) c

/-- Theorem B1: Intersecting `Q_λ(x, y) = 0` with Khayyam's parabola `y = x^2` yields
    identically `x * (x^3 + a x^2 + b x + c)` for EVERY `λ` in any commutative ring `R`. -/
theorem khayyam_pencil_parabola_intersection (a b c lam x : R) :
    khayyamPencil a b c lam x (CR.sq x) = CR.mul x (monicCubic a b c x) := by
  -- Evaluate via a 4-var proof by specializing (or direct ring algebra):
  -- Notice `lam` cancels immediately: `(-lam)*x^2 + (b + lam)*x^2 = b*x^2`!
  unfold khayyamPencil monicCubic CR.sq CR.cube
  rw [CR.right_distrib b lam (CR.mul x x)]
  -- Collect (-lam)*(x*x) + lam*(x*x) = 0
  have hcancel : CR.add (CR.mul (CR.neg lam) (CR.mul x x)) (CR.mul lam (CR.mul x x)) = CR.zero := by
    rw [CR.neg_mul, CR.neg_add]
  have h1 : CR.add (CR.mul c x) (CR.add (CR.mul b (CR.mul x x)) (CR.mul lam (CR.mul x x))) =
      CR.add (CR.mul lam (CR.mul x x)) (CR.add (CR.mul b (CR.mul x x)) (CR.mul c x)) := by
    rw [CR.add_comm (CR.mul b _) (CR.mul lam _), ← CR.add_assoc, CR.add_comm (CR.mul c x), CR.add_assoc,
        CR.add_comm (CR.mul c x)]
  rw [h1]
  -- Move (-lam)*(x*x) next to lam*(x*x)
  let T1 := CR.mul (CR.neg lam) (CR.mul x x)
  let T2 := CR.mul (CR.mul a x) (CR.mul x x)
  let T3 := CR.mul (CR.mul x x) (CR.mul x x)
  let T4 := CR.mul lam (CR.mul x x)
  let T5 := CR.add (CR.mul b (CR.mul x x)) (CR.mul c x)
  have hrearr : CR.add (CR.add (CR.add T1 T2) T3) (CR.add T4 T5) =
      CR.add (CR.add T1 T4) (CR.add (CR.add T3 T2) T5) := by
    calc CR.add (CR.add (CR.add T1 T2) T3) (CR.add T4 T5)
        = CR.add (CR.add T1 (CR.add T2 T3)) (CR.add T4 T5) := by rw [CR.add_assoc T1 T2 T3]
      _ = CR.add T1 (CR.add (CR.add T2 T3) (CR.add T4 T5)) := by rw [CR.add_assoc]
      _ = CR.add T1 (CR.add T4 (CR.add (CR.add T2 T3) T5)) := by
            rw [← CR.add_assoc (CR.add T2 T3) T4 T5, CR.add_comm (CR.add T2 T3) T4, CR.add_assoc T4]
      _ = CR.add (CR.add T1 T4) (CR.add (CR.add T2 T3) T5) := by rw [← CR.add_assoc]
      _ = CR.add (CR.add T1 T4) (CR.add (CR.add T3 T2) T5) := by rw [CR.add_comm T2 T3]
  change CR.add (CR.add (CR.add T1 T2) T3) (CR.add T4 T5) =
    CR.mul x (CR.add (CR.add (CR.add (CR.mul (CR.mul x x) x) (CR.mul a (CR.mul x x))) (CR.mul b x)) c)
  rw [hrearr, hcancel, CR.zero_add]
  -- Now expand RHS: x * (((x*x)*x + a*(x*x)) + b*x + c)
  rw [CR.left_distrib, CR.left_distrib, CR.left_distrib]
  have e3 : CR.mul x (CR.mul (CR.mul x x) x) = T3 := by
    change CR.mul x (CR.mul (CR.mul x x) x) = CR.mul (CR.mul x x) (CR.mul x x)
    rw [CR.mul_comm x (CR.mul (CR.mul x x) x), CR.mul_assoc]
  have e2 : CR.mul x (CR.mul a (CR.mul x x)) = T2 := by
    change CR.mul x (CR.mul a (CR.mul x x)) = CR.mul (CR.mul a x) (CR.mul x x)
    rw [← CR.mul_assoc, CR.mul_comm x a]
  have e1 : CR.mul x (CR.mul b x) = CR.mul b (CR.mul x x) := by
    rw [← CR.mul_assoc, CR.mul_comm x b, CR.mul_assoc]
  have e0 : CR.mul x c = CR.mul c x := CR.mul_comm x c
  rw [e3, e2, e1, e0]
  dsimp only [T5]
  rw [CR.add_assoc (CR.add T3 T2)]

/-- Conic discriminant `B^2 - 4 A C = a^2 + 4 λ` of `Q_λ`. -/
def khayyamConicDisc (a lam : R) : R :=
  CR.add (CR.sq a) (CR.mul (CR.ofNat 4) lam)

/-- Theorem B2 (Khayyam Circle-vs-Hyperbola Classification):
    `Q_λ` is a circle (equal `x^2` & `y^2` coefficients `-λ = 1` AND zero `xy` term `a = 0`)
    if and only if `λ = -1` AND `a = 0` (depressed cubic!). -/
theorem khayyam_circle_iff_depressed (a lam : R) :
    (CR.neg lam = CR.one ∧ a = CR.zero) ↔ (lam = CR.neg CR.one ∧ a = CR.zero) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← CR.neg_neg lam, h1], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, CR.neg_neg], h2⟩

theorem khayyam_conic_disc_at_zero (a : R) : khayyamConicDisc a CR.zero = CR.sq a := by
  simp [khayyamConicDisc, CR.mul_zero, CR.add_zero]

/-- Determinant `det(2 M(λ))` of the 3×3 projective symmetric matrix of `Q_λ`:
    `[[-2λ, a, c], [a, 2, b+λ], [c, b+λ, 0]]`. -/
def khayyamDet2M (a b c lam : R) : R :=
  let m00 := CR.mul (CR.ofInt (-2)) lam
  let m12 := CR.add b lam
  CR.add
    (CR.add
      (CR.mul m00 (CR.neg (CR.sq m12)))
      (CR.neg (CR.mul a (CR.neg (CR.mul m12 c)))))
    (CR.mul c (CR.sub (CR.mul a m12) (CR.mul (CR.ofNat 2) c)))

/-- Ferrari-Lagrange resolvent cubic `R_f(λ) = λ^3 + 2 b λ^2 + (b^2 + a c) λ + (a b c - c^2)`. -/
def khayyamResolvent (a b c lam : R) : R :=
  monicCubic
    (CR.mul (CR.ofNat 2) b)
    (CR.add (CR.sq b) (CR.mul a c))
    (CR.sub (CR.mul (CR.mul a b) c) (CR.sq c))
    lam

/-- Theorem B3 (Projective Degeneracy = Resolvent Cubic Identity):
    `det(2 M(λ)) = 2 * R_f(λ)` identically over EVERY commutative ring `R`! -/
theorem khayyam_det2M_eq_two_resolvent (a b c lam : R) :
    khayyamDet2M a b c lam = CR.mul (CR.ofNat 2) (khayyamResolvent a b c lam) := by
  let v : Fin 4 → R := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => lam
  have h := poly4_eq_of_norm v
    (.add
      (.add
        (.mul (.mul (.const (-2)) (.var 3)) (.neg (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3)))))
        (.neg (.mul (.var 0) (.neg (.mul (.add (.var 1) (.var 3)) (.var 2))))))
      (.mul (.var 2) (.add (.mul (.var 0) (.add (.var 1) (.var 3))) (.neg (.mul (.const 2) (.var 2))))))
    (.mul (.const 2)
      (.add (.add (.add (.mul (.mul (.var 3) (.var 3)) (.var 3))
                        (.mul (.mul (.const 2) (.var 1)) (.mul (.var 3) (.var 3))))
                  (.mul (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 2))) (.var 3)))
            (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 2) (.var 2))))))
    (by decide)
  simpa [v, khayyamDet2M, khayyamResolvent, monicCubic, CR.sub, CR.sq, CR.cube, eval4, CR.ofInt] using h

/-- Cubic discriminant `A^2 B^2 - 4 B^3 - 4 A^3 C - 27 C^2 + 18 A B C` of `t^3 + A t^2 + B t + C`. -/
def cubicDisc (A B C : R) : R :=
  CR.add
    (CR.add
      (CR.add
        (CR.add
          (CR.mul (CR.sq A) (CR.sq B))
          (CR.neg (CR.mul (CR.ofNat 4) (CR.cube B))))
        (CR.neg (CR.mul (CR.ofNat 4) (CR.mul (CR.cube A) C))))
      (CR.neg (CR.mul (CR.ofNat 27) (CR.sq C))))
    (CR.mul (CR.ofNat 18) (CR.mul (CR.mul A B) C))

/-- Theorem B4 (Universal Khayyam-Resolvent Discriminant Identity):
    Over EVERY commutative ring `R`, `disc(R_f) = c^2 * disc(f)` identically! -/
theorem khayyam_resolvent_disc_eq_c_sq_disc (a b c : R) :
    cubicDisc
      (CR.mul (CR.ofNat 2) b)
      (CR.add (CR.sq b) (CR.mul a c))
      (CR.sub (CR.mul (CR.mul a b) c) (CR.sq c)) =
    CR.mul (CR.sq c) (cubicDisc a b c) := by
  let v : Fin 4 → R := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => CR.zero
  let A : Poly4 := .mul (.const 2) (.var 1)
  let B : Poly4 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 2))
  let C : Poly4 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 2) (.var 2)))
  let discP (pA pB pC : Poly4) : Poly4 :=
    .add (.add (.add (.add (.mul (.mul pA pA) (.mul pB pB))
                           (.neg (.mul (.const 4) (.mul (.mul pB pB) pB))))
                     (.neg (.mul (.const 4) (.mul (.mul (.mul pA pA) pA) pC))))
               (.neg (.mul (.const 27) (.mul pC pC))))
         (.mul (.const 18) (.mul (.mul pA pB) pC))
  have h := poly4_eq_of_norm v
    (discP A B C)
    (.mul (.mul (.var 2) (.var 2)) (discP (.var 0) (.var 1) (.var 2)))
    (by decide)
  simpa [v, A, B, C, discP, cubicDisc, CR.sub, CR.sq, CR.cube, eval4, CR.ofInt] using h

/-- Theorem B5 (Exact Vieta Factorization of Khayyam's Resolvent Cubic):
    When `f(x) = (x - r1)(x - r2)(x - r3)`, `R_f(λ) = (λ - (r1 r2 - b))(λ - (r1 r3 - b))(λ - (r2 r3 - b))`,
    so the 3 degenerate line-pairs of Khayyam's pencil sit at `λ_k = r_i r_j - b`! -/
theorem khayyam_resolvent_vieta_factor (r1 r2 r3 lam : R) :
    let a := CR.neg (CR.add (CR.add r1 r2) r3)
    let b := CR.add (CR.add (CR.mul r1 r2) (CR.mul r1 r3)) (CR.mul r2 r3)
    let c := CR.neg (CR.mul (CR.mul r1 r2) r3)
    khayyamResolvent a b c lam =
      CR.mul
        (CR.mul (CR.sub lam (CR.sub (CR.mul r1 r2) b))
                (CR.sub lam (CR.sub (CR.mul r1 r3) b)))
        (CR.sub lam (CR.sub (CR.mul r2 r3) b)) := by
  let v : Fin 4 → R := fun i => match i with | 0 => r1 | 1 => r2 | 2 => r3 | 3 => lam
  let pA : Poly4 := .neg (.add (.add (.var 0) (.var 1)) (.var 2))
  let pB : Poly4 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 2))
  let pC : Poly4 := .neg (.mul (.mul (.var 0) (.var 1)) (.var 2))
  let pSub (x y : Poly4) : Poly4 := .add x (.neg y)
  let pRes : Poly4 :=
    .add (.add (.add (.mul (.mul (.var 3) (.var 3)) (.var 3))
                     (.mul (.mul (.const 2) pB) (.mul (.var 3) (.var 3))))
               (.mul (.add (.mul pB pB) (.mul pA pC)) (.var 3)))
         (pSub (.mul (.mul pA pB) pC) (.mul pC pC))
  let pFac : Poly4 :=
    .mul (.mul (pSub (.var 3) (pSub (.mul (.var 0) (.var 1)) pB))
               (pSub (.var 3) (pSub (.mul (.var 0) (.var 2)) pB)))
         (pSub (.var 3) (pSub (.mul (.var 1) (.var 2)) pB))
  have h := poly4_eq_of_norm v pRes pFac (by decide)
  simpa [v, pA, pB, pC, pSub, pRes, pFac, khayyamResolvent, monicCubic, CR.sub, CR.sq, CR.cube, eval4, CR.ofInt] using h

end Khayyam

/-- Theorem B6 (Khayyam's Missed 3-Positive-Root Quadrinomial `x^3 + 11x = 6x^2 + 6`):
    All 3 roots `{1, 2, 3}` are positive, `disc(f) = 4 > 0`, and the 3 degenerate line-pairs
    of Khayyam's pencil sit at exact integers `λ ∈ {-9, -8, -5}` (`R_f = 0`). -/
theorem khayyam_missed_quadrinomial_witness :
    monicCubic (-6 : Int) 11 (-6) 1 = 0 ∧
    monicCubic (-6 : Int) 11 (-6) 2 = 0 ∧
    monicCubic (-6 : Int) 11 (-6) 3 = 0 ∧
    cubicDisc (-6 : Int) 11 (-6) = 4 ∧
    khayyamResolvent (-6 : Int) 11 (-6) (-9) = 0 ∧
    khayyamResolvent (-6 : Int) 11 (-6) (-8) = 0 ∧
    khayyamResolvent (-6 : Int) 11 (-6) (-5) = 0 := by
  decide

/-! =========================================================================
    PILLAR C: Thabit ibn Qurra (~880) Power-Grid Quadrature =
              Young-Legendre Transpose of Ibn al-Haytham + Exact Midpoint,
              1-Step Richardson Collapse, B_4 Onset & Geometric Squeeze
    ========================================================================= -/

/-- Cleared numerator of Thabit's lower Darboux sum for `y = x^(1/m)` on `t_k = (k/n)^m`:
    `L_n^Th(x^(1/m)) = thabitLowerNum m n / n^(m+1)`. -/
def thabitLowerNum (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => thabitLowerNum m n + ((n + 1) ^ m - n ^ m) * n

/-- Cleared numerator of Thabit's upper Darboux sum for `y = x^(1/m)` on `t_k = (k/n)^m`:
    `U_n^Th(x^(1/m)) = thabitUpperNum m n / n^(m+1)`. -/
def thabitUpperNum (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => thabitUpperNum m n + ((n + 1) ^ m - n ^ m) * (n + 1)

/-- Cleared numerator of Ibn al-Haytham's uniform lower sum `S_m(n - 1) = ∑_{k=0}^{n-1} k^m`. -/
def haythamLowerNum (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => haythamLowerNum m n + n ^ m

/-- Cleared numerator of Ibn al-Haytham's uniform upper sum `S_m(n) = ∑_{k=1}^{n} k^m`. -/
def haythamUpperNum (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => haythamUpperNum m n + (n + 1) ^ m

private theorem pow_le_succ_pow (m n : Nat) : n ^ m ≤ (n + 1) ^ m :=
  Nat.pow_le_pow_left (Nat.le_succ n) m

/-- Theorem C1 (Universal Young-Legendre Transpose Complementarity — Lower Thabit + Upper Haytham):
    For ALL `m, n : Nat`, `L_n^Th(x^(1/m)) + U_n^Ha(x^m) = 1` (cleared by `n^(m+1)`). -/
theorem thabit_haytham_young_legendre_lower (m n : Nat) :
    thabitLowerNum m n + haythamUpperNum m n = n ^ (m + 1) := by
  induction n with
  | zero => simp [thabitLowerNum, haythamUpperNum]
  | succ k ih =>
    simp only [thabitLowerNum, haythamUpperNum]
    have hle := pow_le_succ_pow m k
    have h1 : ((k + 1) ^ m - k ^ m) * k + k ^ (m + 1) = (k + 1) ^ m * k := by
      rw [Nat.pow_succ, Nat.sub_mul]
      have hmul : k ^ m * k ≤ (k + 1) ^ m * k := Nat.mul_le_mul_right k hle
      omega
    have h2 : (k + 1) ^ m * k + (k + 1) ^ m = (k + 1) ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_succ]
    omega

/-- Theorem C2 (Universal Young-Legendre Transpose Complementarity — Upper Thabit + Lower Haytham):
    For ALL `m, n : Nat`, `U_n^Th(x^(1/m)) + L_n^Ha(x^m) = 1` (cleared by `n^(m+1)`). -/
theorem thabit_haytham_young_legendre_upper (m n : Nat) :
    thabitUpperNum m n + haythamLowerNum m n = n ^ (m + 1) := by
  induction n with
  | zero => simp [thabitUpperNum, haythamLowerNum]
  | succ k ih =>
    simp only [thabitUpperNum, haythamLowerNum]
    have hle := pow_le_succ_pow m k
    have h1 : ((k + 1) ^ m - k ^ m) * (k + 1) + k ^ m * (k + 1) = (k + 1) ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.sub_mul]
      have hmul : k ^ m * (k + 1) ≤ (k + 1) ^ m * (k + 1) := Nat.mul_le_mul_right (k + 1) hle
      omega
    have h2 : k ^ (m + 1) + k ^ m = k ^ m * (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_succ]
    omega

/-- Theorem C3 (Universal Thabit Darboux Pinch Gap):
    For ALL `m ≥ 1, n : Nat`, `U_n^Th - L_n^Th = 1/n` (cleared: `U_num = L_num + n^m`). -/
theorem thabit_darboux_gap_exact (m n : Nat) (hm : 1 ≤ m) :
    thabitUpperNum m n = thabitLowerNum m n + n ^ m := by
  induction n with
  | zero =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [thabitUpperNum, thabitLowerNum]
  | succ k ih =>
    simp only [thabitUpperNum, thabitLowerNum]
    have hle := pow_le_succ_pow m k
    have hmul : ((k + 1) ^ m - k ^ m) * (k + 1) = ((k + 1) ^ m - k ^ m) * k + ((k + 1) ^ m - k ^ m) :=
      Nat.mul_succ _ _
    omega

/-- Helper closed forms for Ibn al-Haytham's power sums `S_2, S_3, S_4`. -/
private theorem nat_mul_pow (a b k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (b ^ m) a b, Nat.mul_comm (b ^ m) a, Nat.mul_assoc a, ← Nat.mul_assoc]

private theorem cr_ofInt_int (z : Int) : CR.ofInt (R := Int) z = z := by
  have hnat : ∀ n : Nat, CR.ofNat (R := Int) n = (n : Int) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ j =>
        change CR.ofNat (R := Int) (j + 1) + 1 = ((j + 2 : Nat) : Int)
        rw [ih]; omega
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -(CR.ofNat (R := Int) (n + 1)) = Int.negSucc n
    rw [hnat (n + 1), Int.negSucc_eq]; omega

private theorem poly_nat_p2 (n : Nat) :
    n * (n + 1) * (2 * n + 1) = 2 * (n * n * n) + 3 * (n * n) + n := by
  apply Int.ofNat.inj
  have hp := poly4_eq_of_norm (R := Int) (fun _ => (n : Int))
    (.mul (.mul (.var 0) (.add (.var 0) (.const 1))) (.add (.mul (.const 2) (.var 0)) (.const 1)))
    (.add (.add (.mul (.const 2) (.mul (.mul (.var 0) (.var 0)) (.var 0)))
                (.mul (.const 3) (.mul (.var 0) (.var 0)))) (.var 0))
    (by decide)
  simp only [eval4, cr_ofInt_int] at hp
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  exact hp

private theorem poly_nat_p3 (n : Nat) :
    n * n * (n + 1) * (n + 1) = n * n * n * n + 2 * (n * n * n) + n * n := by
  apply Int.ofNat.inj
  have hp := poly4_eq_of_norm (R := Int) (fun _ => (n : Int))
    (.mul (.mul (.mul (.var 0) (.var 0)) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1)))
    (.add (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
                (.mul (.const 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))))
          (.mul (.var 0) (.var 0)))
    (by decide)
  simp only [eval4, cr_ofInt_int] at hp
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  exact hp

private theorem poly_nat_p4 (n : Nat) :
    n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n) =
    6 * (n * n * n * n * n) + 15 * (n * n * n * n) + 12 * (n * n * n) + 3 * (n * n) := by
  apply Int.ofNat.inj
  let X : Poly4 := .var 0
  let X1 : Poly4 := .add X (.const 1)
  let T1 : Poly4 := .add (.mul (.const 2) X) (.const 1)
  let Q1 : Poly4 := .add (.mul (.mul (.const 3) X) X) (.mul (.const 3) X)
  let X2 : Poly4 := .mul X X
  let X3 : Poly4 := .mul X2 X
  let X4 : Poly4 := .mul X3 X
  let X5 : Poly4 := .mul X4 X
  have hp := poly4_eq_of_norm (R := Int) (fun _ => (n : Int))
    (.mul (.mul (.mul X X1) T1) Q1)
    (.add (.add (.add (.mul (.const 6) X5) (.mul (.const 15) X4)) (.mul (.const 12) X3)) (.mul (.const 3) X2))
    (by decide)
  simp only [X, X1, T1, Q1, X2, X3, X4, X5, eval4, cr_ofInt_int] at hp
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  exact hp

theorem haytham_sum_sq (n : Nat) :
    6 * haythamUpperNum 2 n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [haythamUpperNum, Nat.mul_add, ih]
    have hpow : (k + 1) ^ 2 = (k + 1) * (k + 1) := by simp [Nat.pow_succ]
    rw [hpow]
    apply Int.ofNat.inj
    let X : Poly4 := .var 0
    let X1 : Poly4 := .add X (.const 1)
    let X2 : Poly4 := .add X1 (.const 1)
    have hp := poly4_eq_of_norm (R := Int) (fun _ => (k : Int))
      (.add (.mul (.mul X X1) (.add (.mul (.const 2) X) (.const 1)))
            (.mul (.const 6) (.mul X1 X1)))
      (.mul (.mul X1 X2) (.add (.mul (.const 2) X1) (.const 1)))
      (by decide)
    simp only [X, X1, X2, eval4, cr_ofInt_int] at hp
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    exact hp

theorem haytham_sum_cube (n : Nat) :
    4 * haythamUpperNum 3 n = n * n * (n + 1) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [haythamUpperNum, Nat.mul_add, ih]
    have hpow : (k + 1) ^ 3 = (k + 1) * (k + 1) * (k + 1) := by simp [Nat.pow_succ]
    rw [hpow]
    apply Int.ofNat.inj
    let X : Poly4 := .var 0
    let X1 : Poly4 := .add X (.const 1)
    let X2 : Poly4 := .add X1 (.const 1)
    have hp := poly4_eq_of_norm (R := Int) (fun _ => (k : Int))
      (.add (.mul (.mul (.mul X X) X1) X1) (.mul (.const 4) (.mul (.mul X1 X1) X1)))
      (.mul (.mul (.mul X1 X1) X2) X2)
      (by decide)
    simp only [X, X1, X2, eval4, cr_ofInt_int] at hp
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    exact hp

theorem haytham_sum_fourth (n : Nat) :
    30 * haythamUpperNum 4 n + n * (n + 1) * (2 * n + 1) =
    n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [haythamUpperNum, Nat.mul_add]
    have hstep : (k + 1) ^ 4 = (k + 1) * (k + 1) * (k + 1) * (k + 1) := by simp [Nat.pow_succ]
    rw [hstep]
    have hpoly :
        (k * (k + 1) * (2 * k + 1) * (3 * k * k + 3 * k)) +
        30 * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) +
        (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) =
        (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) * (3 * (k + 1) * (k + 1) + 3 * (k + 1)) +
        k * (k + 1) * (2 * k + 1) := by
      apply Int.ofNat.inj
      let X : Poly4 := .var 0
      let X1 : Poly4 := .add X (.const 1)
      let X2 : Poly4 := .add X1 (.const 1)
      let T1 : Poly4 := .add (.mul (.const 2) X) (.const 1)
      let T2 : Poly4 := .add (.mul (.const 2) X1) (.const 1)
      let P1 : Poly4 := .mul (.mul X X1) T1
      let P2 : Poly4 := .mul (.mul X1 X2) T2
      let Q1 : Poly4 := .add (.mul (.mul (.const 3) X) X) (.mul (.const 3) X)
      let Q2 : Poly4 := .add (.mul (.mul (.const 3) X1) X1) (.mul (.const 3) X1)
      let lhs : Poly4 := .add (.add (.mul P1 Q1) (.mul (.const 30) (.mul (.mul (.mul X1 X1) X1) X1))) P2
      let rhs : Poly4 := .add (.mul P2 Q2) P1
      have hp := poly4_eq_of_norm (R := Int) (fun _ => (k : Int)) lhs rhs (by decide)
      simp only [X, X1, X2, T1, T2, P1, P2, Q1, Q2, lhs, rhs, eval4, cr_ofInt_int] at hp
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      exact hp
    omega

private theorem haytham_lower_add_pow (m n : Nat) (hm : 1 ≤ m) :
    haythamLowerNum m n + n ^ m = haythamUpperNum m n := by
  induction n with
  | zero =>
    cases m with
    | zero => omega
    | succ r => simp [haythamLowerNum, haythamUpperNum]
  | succ k ih =>
    simp only [haythamLowerNum, haythamUpperNum]
    omega

/-- Theorem C4 (Exact Single-Term Midpoint Law for Thabit's Parabola `m = 2`):
    `M_n(2) = 2/3 - 1/(6 n^2)` identically for ALL `n ≥ 1` (cleared: `3*(L + U) + n = 4 n^3`)! -/
theorem thabit_m2_midpoint_exact (n : Nat) :
    3 * (thabitLowerNum 2 n + thabitUpperNum 2 n) + n = 4 * n ^ 3 := by
  have hL := thabit_haytham_young_legendre_lower 2 n
  have hU := thabit_haytham_young_legendre_upper 2 n
  have hS := haytham_sum_sq n
  have hLU := haytham_lower_add_pow 2 n (by omega)
  have hpow2 : n ^ 2 = n * n := by simp [Nat.pow_succ]
  have hpow3 : n ^ 3 = n * n * n := by simp [Nat.pow_succ]
  rw [poly_nat_p2 n] at hS
  rw [hpow3] at hL hU ⊢
  rw [hpow2] at hLU
  omega

/-- Theorem C5 (Exact 1-Step Richardson Collapse for Thabit's Parabola `m = 2`):
    `(4 M_{2n}(2) - M_n(2)) / 3 = 2/3` identically for ALL `n ≥ 1`
    (cleared: `(L(2n) + U(2n)) = 2*(L(n) + U(n)) + 8*n^3`). -/
theorem thabit_m2_richardson_exact (n : Nat) :
    (thabitLowerNum 2 (2 * n) + thabitUpperNum 2 (2 * n)) =
    2 * (thabitLowerNum 2 n + thabitUpperNum 2 n) + 8 * n ^ 3 := by
  have h1 := thabit_m2_midpoint_exact n
  have h2 := thabit_m2_midpoint_exact (2 * n)
  have hcube : (2 * n) ^ 3 = 8 * n ^ 3 := by rw [nat_mul_pow]
  rw [hcube] at h2
  omega

/-- Theorem C6 (Exact Single-Term Midpoint Law for `m = 3`, `y = x^(1/3)`):
    `M_n(3) = 3/4 - 1/(4 n^2)` identically for ALL `n ≥ 1` (cleared: `2*(L + U) + n^2 = 3 n^4`)! -/
theorem thabit_m3_midpoint_exact (n : Nat) :
    2 * (thabitLowerNum 3 n + thabitUpperNum 3 n) + n ^ 2 = 3 * n ^ 4 := by
  have hL := thabit_haytham_young_legendre_lower 3 n
  have hU := thabit_haytham_young_legendre_upper 3 n
  have hS := haytham_sum_cube n
  have hLU := haytham_lower_add_pow 3 n (by omega)
  have hpow2 : n ^ 2 = n * n := by simp [Nat.pow_succ]
  have hpow3 : n ^ 3 = n * n * n := by simp [Nat.pow_succ]
  have hpow4 : n ^ 4 = n * n * n * n := by simp [Nat.pow_succ]
  rw [poly_nat_p3 n] at hS
  rw [hpow4] at hL hU ⊢
  rw [hpow3] at hLU
  rw [hpow2]
  omega

/-- Theorem C7 (Exact 1-Step Richardson Collapse for `m = 3`):
    `(4 M_{2n}(3) - M_n(3)) / 3 = 3/4` identically for ALL `n ≥ 1`! -/
theorem thabit_m3_richardson_exact (n : Nat) :
    (thabitLowerNum 3 (2 * n) + thabitUpperNum 3 (2 * n)) =
    4 * (thabitLowerNum 3 n + thabitUpperNum 3 n) + 18 * n ^ 4 := by
  have h1 := thabit_m3_midpoint_exact n
  have h2 := thabit_m3_midpoint_exact (2 * n)
  have hsq : (2 * n) ^ 2 = 4 * n ^ 2 := by rw [nat_mul_pow]
  have h4 : (2 * n) ^ 4 = 16 * n ^ 4 := by rw [nat_mul_pow]
  rw [hsq, h4] at h2
  omega

/-- Theorem C8 (Exact Bernoulli `B_4 = -1/30` Onset at `m = 4`, Haytham Paraboloid Power):
    `M_n(4) = 4/5 - 1/(3 n^2) + 1/(30 n^4)` identically for ALL `n ≥ 1`
    (cleared by `30 n^5`: `15*(L + U) + 10 n^3 = 24 n^5 + n`)! -/
theorem thabit_m4_bernoulli_B4_onset (n : Nat) :
    15 * (thabitLowerNum 4 n + thabitUpperNum 4 n) + 10 * n ^ 3 = 24 * n ^ 5 + n := by
  have hL := thabit_haytham_young_legendre_lower 4 n
  have hU := thabit_haytham_young_legendre_upper 4 n
  have hS := haytham_sum_fourth n
  have hLU := haytham_lower_add_pow 4 n (by omega)
  have h3 : n ^ 3 = n * n * n := by simp [Nat.pow_succ]
  have h4 : n ^ 4 = n * n * n * n := by simp [Nat.pow_succ]
  have h5 : n ^ 5 = n * n * n * n * n := by simp [Nat.pow_succ]
  rw [poly_nat_p4 n, poly_nat_p2 n] at hS
  rw [h5] at hL hU ⊢
  rw [h4] at hLU
  rw [h3]
  omega

/-- Theorem C9 (Non-Zero 1-Step Richardson Residual at `m = 4`):
    Unlike `m = 2, 3`, 1-step Richardson on `m = 4` leaves an exact `-1/(120 n^4)` residual
    because `B_4 = -1/30 ≠ 0` (dividing by `240 n^5` gives `(4 M_{2n} - M_n)/3 = 4/5 - 1/(120 n^4)`,
    with nonzero cleared defect `2 * n > 0`)! -/
theorem thabit_m4_richardson_1step_residual (n : Nat) :
    5 * (thabitLowerNum 4 (2 * n) + thabitUpperNum 4 (2 * n)) + 2 * n =
    40 * (thabitLowerNum 4 n + thabitUpperNum 4 n) + 192 * n ^ 5 := by
  have h1 := thabit_m4_bernoulli_B4_onset n
  have h2 := thabit_m4_bernoulli_B4_onset (2 * n)
  have h3 : (2 * n) ^ 3 = 8 * n ^ 3 := by rw [nat_mul_pow]
  have h5 : (2 * n) ^ 5 = 32 * n ^ 5 := by rw [nat_mul_pow]
  rw [h3, h5] at h2
  omega

/-- Geometric-series helper `G_m(p, q) = ∑_{k=0}^{m-1} p^k q^{m-1-k}`,
    satisfying `(q - p) * G_m(p, q) = q^m - p^m`. -/
def geomSum (p q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => geomSum p q m * q + p ^ m

theorem geomSum_mul_sub (p q m : Nat) (h : p ≤ q) :
    geomSum p q m * (q - p) + p ^ m = q ^ m := by
  induction m with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.add_mul, Nat.pow_succ]
    have h1 : geomSum p q k * q * (q - p) = geomSum p q k * (q - p) * q := by
      simp only [Nat.mul_assoc, Nat.mul_comm q (q - p)]
    have h2 : p ^ k * (q - p) + p ^ k * p = p ^ k * q := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h]
    have h3 : geomSum p q k * (q - p) * q + p ^ k * q = q ^ k * q := by
      rw [← Nat.add_mul, ih]
    omega

theorem geomSum_succ_alt (p q m : Nat) (h : p ≤ q) :
    geomSum p q (m + 1) = p * geomSum p q m + q ^ m := by
  have hsub := geomSum_mul_sub p q m h
  have hsplit : geomSum p q m * (q - p) + geomSum p q m * p = geomSum p q m * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h]
  simp only [geomSum]
  have hcomm : geomSum p q m * p = p * geomSum p q m := Nat.mul_comm _ _
  omega

private theorem nat_pow_lt_pow {p q : Nat} (hpq : p < q) : ∀ k, 1 ≤ k → p ^ k < q ^ k
  | 0, hk => by omega
  | 1, _ => by simpa using hpq
  | k + 2, _ => by
    have ih := nat_pow_lt_pow hpq (k + 1) (by omega)
    simp only [Nat.pow_succ]
    have h1 : p ^ (k + 1) * p ≤ q ^ (k + 1) * p := Nat.mul_le_mul_right p (Nat.le_of_lt ih)
    have hqpos : 0 < q ^ (k + 1) := Nat.pow_pos (by omega)
    have h2 : q ^ (k + 1) * p < q ^ (k + 1) * q := Nat.mul_lt_mul_of_pos_left hpq hqpos
    exact Nat.lt_of_le_of_lt h1 h2

private theorem geomSum_upper_aux {p q : Nat} (hp : 0 < p) (hpq : p < q) :
    ∀ m, 1 ≤ m → m * p ^ m < q * geomSum p q m
  | 0, hm => by omega
  | 1, _ => by simp [geomSum]; omega
  | m + 2, _ => by
    have ih := geomSum_upper_aux hp hpq (m + 1) (by omega)
    have hpm_pos : 0 < p ^ (m + 1) := Nat.pow_pos hp
    have hstep1 : (m + 1) * p ^ (m + 2) < q * (q * geomSum p q (m + 1)) := by
      have h1 : (m + 1) * p ^ (m + 2) = p * ((m + 1) * p ^ (m + 1)) := by
        rw [Nat.pow_succ]; simp only [Nat.mul_left_comm, Nat.mul_comm]
      have h2 : p * ((m + 1) * p ^ (m + 1)) < p * (q * geomSum p q (m + 1)) :=
        Nat.mul_lt_mul_of_pos_left ih hp
      have h3 : p * (q * geomSum p q (m + 1)) ≤ q * (q * geomSum p q (m + 1)) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hpq)
      omega
    have hstep2 : p ^ (m + 2) < q * p ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ (m + 1)) p]
      exact Nat.mul_lt_mul_of_pos_right hpq hpm_pos
    have hsplit : (m + 2) * p ^ (m + 2) = (m + 1) * p ^ (m + 2) + p ^ (m + 2) :=
      Nat.succ_mul (m + 1) (p ^ (m + 2))
    have hrhs : q * geomSum p q (m + 2) = q * (q * geomSum p q (m + 1)) + q * p ^ (m + 1) := by
      rw [geomSum, Nat.mul_add, Nat.mul_comm (geomSum p q (m + 1)) q]
    omega

private theorem geomSum_lower_aux {p q : Nat} (hpq : p < q) :
    ∀ m, 1 ≤ m → p * geomSum p q m < m * q ^ m
  | 0, hm => by omega
  | 1, _ => by simp [geomSum]; omega
  | m + 2, _ => by
    have ih := geomSum_lower_aux hpq (m + 1) (by omega)
    have hqpos : 0 < q := by omega
    have hstep1 : p * geomSum p q (m + 1) * q < (m + 1) * q ^ (m + 2) := by
      have h1 := Nat.mul_lt_mul_of_pos_right ih hqpos
      have h2 : (m + 1) * q ^ (m + 1) * q = (m + 1) * q ^ (m + 2) := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
      omega
    have hstep2 : p * p ^ (m + 1) < q ^ (m + 2) := by
      have h1 : p * p ^ (m + 1) = p ^ (m + 2) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      rw [h1]
      exact nat_pow_lt_pow hpq (m + 2) (by omega)
    have hlhs : p * geomSum p q (m + 2) = p * geomSum p q (m + 1) * q + p * p ^ (m + 1) := by
      rw [geomSum, Nat.mul_add, ← Nat.mul_assoc]
    have hrhs : (m + 2) * q ^ (m + 2) = (m + 1) * q ^ (m + 2) + q ^ (m + 2) :=
      Nat.succ_mul (m + 1) (q ^ (m + 2))
    omega

/-- Theorem C10 (Universal Fermat–Archimedes Geometric-Grid Rational Squeeze):
    For every geometric ratio `r = p/q` with `0 < p < q` and every power `m ≥ 1`,
    the exact rational geometric Riemann sums `L_F(r) = p * G_m / G_{m+1}` and
    `U_F(r) = q * G_m / G_{m+1}` strictly bracket `m / (m + 1)`:
    `(m + 1) * p * G_m < m * G_{m+1} < (m + 1) * q * G_m`! -/
theorem fermat_archimedes_geometric_squeeze (p q m : Nat)
    (hp : 0 < p) (hpq : p < q) (hm : 1 ≤ m) :
    (m + 1) * p * geomSum p q m < m * geomSum p q (m + 1) ∧
    m * geomSum p q (m + 1) < (m + 1) * q * geomSum p q m := by
  refine ⟨?_, ?_⟩
  · have hlow := geomSum_lower_aux hpq m hm
    have halt := geomSum_succ_alt p q m (Nat.le_of_lt hpq)
    rw [halt, Nat.mul_add]
    have h1 : (m + 1) * p * geomSum p q m = m * (p * geomSum p q m) + p * geomSum p q m := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  · have hupp := geomSum_upper_aux hp hpq m hm
    simp only [geomSum, Nat.mul_add]
    have h1 : m * (geomSum p q m * q) = m * (q * geomSum p q m) := by
      rw [Nat.mul_comm (geomSum p q m) q]
    have h2 : (m + 1) * q * geomSum p q m = m * (q * geomSum p q m) + q * geomSum p q m := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
    omega

end QuadriviumRiyaziyatDualityCore
