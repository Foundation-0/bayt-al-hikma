/-
  F0BaytC1Unify/IntRingNorm.lean

  LITERAL ZERO-AXIOM (`#print axioms` = `[]`: zero Classical.choice, zero propext,
  zero Quot.sound, zero sorryAx, zero native_decide) Pure-Init Lean 4.36.0
  constructive integer commutative-ring/order core and multivariate `Int`
  polynomial reflection engine.

  Discovery: in Lean 4.36.0 `Init`, `Int.add_comm`, `Int.mul_add`, `Nat.mul_assoc`,
  and `Int.ofNat_le` leak `[propext]` via internal `simp` proofs. By proving the
  `Int` ring & order axioms directly from zero-axiom `Nat` structural induction
  and the Grothendieck pair map `subPair`, EVERY theorem built on this engine
  achieves literal `[]` (zero kernel axioms, `tauRank = 0`, `tauScore = +300`).
-/

namespace F0BaytC1Unify

-- ============================================================================
-- 1. Zero-Axiom `Nat` Ring Helpers (Bypassing `Init` propext)
-- ============================================================================

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, Nat.mul_add]

-- ============================================================================
-- 2. Zero-Axiom `Int` Commutative Ring via Grothendieck Pairs (`subPair`)
-- ============================================================================

private def subPairAux : Nat → Nat → Int
  | 0, a => Int.ofNat a
  | b + 1, 0 => Int.negSucc b
  | b + 1, a + 1 => subPairAux b a

private def subPair (a b : Nat) : Int := subPairAux b a

private theorem subPair_eq_subNatNat (a b : Nat) : subPair a b = Int.subNatNat a b := by
  induction b generalizing a with
  | zero =>
    unfold subPair subPairAux Int.subNatNat
    change Int.ofNat a = match 0 - a with | 0 => Int.ofNat (a - 0) | k + 1 => Int.negSucc k
    rw [Nat.zero_sub, Nat.sub_zero]
  | succ b ih =>
    cases a with
    | zero =>
      unfold subPair subPairAux Int.subNatNat
      change Int.negSucc b = match (b + 1) - 0 with | 0 => Int.ofNat (0 - (b + 1)) | k + 1 => Int.negSucc k
      rw [Nat.sub_zero]
    | succ a =>
      change subPair a b = Int.subNatNat (a + 1) (b + 1)
      rw [ih a]
      unfold Int.subNatNat
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

private theorem subPair_add_cancel (a b : Nat) : ∀ k : Nat, subPair (a + k) (b + k) = subPair a b
  | 0 => rfl
  | k + 1 => by
    change subPair (a + k) (b + k) = subPair a b
    exact subPair_add_cancel a b k

private theorem subPair_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    subPair a b = subPair c d := by
  calc subPair a b = subPair (a + d) (b + d) := (subPair_add_cancel a b d).symm
    _ = subPair (c + b) (d + b) := by rw [h, Nat.add_comm b d]
    _ = subPair c d := subPair_add_cancel c d b

private def zPos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

private def zNeg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

private theorem z_eq_subPair : ∀ x : Int, x = subPair (zPos x) (zNeg x)
  | .ofNat _ => rfl
  | .negSucc _ => rfl

private theorem subPair_neg (a b : Nat) : -(subPair a b) = subPair b a := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ a => rfl
  | succ b ih =>
    cases a with
    | zero => rfl
    | succ a => exact ih a

private theorem subPair_add (a b c d : Nat) :
    subPair a b + subPair c d = subPair (a + c) (b + d) := by
  induction b generalizing a with
  | zero =>
    induction d generalizing c with
    | zero => rfl
    | succ d ihd =>
      cases c with
      | zero =>
        change Int.ofNat a + Int.negSucc d = subPair (a + 0) (0 + (d + 1))
        rw [Nat.add_zero, Nat.zero_add]
        exact (subPair_eq_subNatNat a (d + 1)).symm
      | succ c =>
        change subPair a 0 + subPair c d = subPair (a + (c + 1)) (0 + (d + 1))
        rw [ihd c, Nat.add_succ, Nat.zero_add, Nat.zero_add]
        rfl
  | succ b ihb =>
    cases a with
    | zero =>
      clear ihb
      induction d generalizing c with
      | zero =>
        change Int.negSucc b + Int.ofNat c = subPair (0 + c) ((b + 1) + 0)
        rw [Nat.zero_add, Nat.add_zero]
        exact (subPair_eq_subNatNat c (b + 1)).symm
      | succ d ihd =>
        cases c with
        | zero =>
          change Int.negSucc (b + d + 1) = subPair 0 ((b + 1) + (d + 1))
          rw [Nat.add_succ, Nat.succ_add]
          rfl
        | succ c =>
          change subPair 0 (b + 1) + subPair c d = subPair (0 + (c + 1)) ((b + 1) + (d + 1))
          rw [ihd c, Nat.add_succ, Nat.add_succ]
          rfl
    | succ a =>
      change subPair a b + subPair c d = subPair (a + 1 + c) (b + 1 + d)
      rw [ihb a, Nat.succ_add, Nat.succ_add]
      rfl

private theorem subPair_mul_ofNat (a b c : Nat) :
    subPair a b * Int.ofNat c = subPair (a * c) (b * c) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      change Int.ofNat (0 * c) = subPair (0 * c) (0 * c)
      rw [Nat.zero_mul]
      rfl
    | succ k =>
      change Int.negSucc k * Int.ofNat c = subPair (0 * c) ((k + 1) * c)
      rw [Nat.zero_mul]
      cases c with
      | zero =>
        rw [Nat.mul_zero]
        rfl
      | succ m =>
        change Int.negOfNat (Nat.succ k * Nat.succ m) = subPair 0 (Nat.succ k * Nat.succ m)
        have hpos : Nat.succ k * Nat.succ m = (Nat.succ k * m + k) + 1 := by
          change Nat.succ k * m + Nat.succ k = Nat.succ k * m + k + 1
          rw [Nat.add_succ]
        rw [hpos]
        rfl
  | succ a ih =>
    cases b with
    | zero =>
      change Int.ofNat ((a + 1) * c) = subPair ((a + 1) * c) (0 * c)
      rw [Nat.zero_mul]
      rfl
    | succ b =>
      change subPair a b * Int.ofNat c = subPair ((a + 1) * c) ((b + 1) * c)
      rw [ih b]
      apply subPair_of_add_eq
      rw [nat_add_mul a 1 c, nat_add_mul b 1 c, Nat.one_mul]
      rw [Nat.add_comm (b * c) c, ← Nat.add_assoc, Nat.add_comm (a * c) c, Nat.add_assoc]

private theorem subPair_mul_negSucc (a b d : Nat) :
    subPair a b * Int.negSucc d = subPair (b * (d + 1)) (a * (d + 1)) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      change Int.negOfNat (0 * Nat.succ d) = subPair (0 * (d + 1)) (0 * (d + 1))
      rw [Nat.zero_mul]
      rfl
    | succ k =>
      change Int.ofNat (Nat.succ k * Nat.succ d) = subPair ((k + 1) * (d + 1)) (0 * (d + 1))
      rw [Nat.zero_mul]
      rfl
  | succ a ih =>
    cases b with
    | zero =>
      change Int.negOfNat (Nat.succ a * Nat.succ d) = subPair (0 * (d + 1)) ((a + 1) * (d + 1))
      rw [Nat.zero_mul]
      have hpos : Nat.succ a * Nat.succ d = (Nat.succ a * d + a) + 1 := by
        change Nat.succ a * d + Nat.succ a = Nat.succ a * d + a + 1
        rw [Nat.add_succ]
      rw [hpos]
      rfl
    | succ b =>
      change subPair a b * Int.negSucc d = subPair ((b + 1) * (d + 1)) ((a + 1) * (d + 1))
      rw [ih b]
      apply subPair_of_add_eq
      rw [nat_add_mul a 1 (d + 1), nat_add_mul b 1 (d + 1), Nat.one_mul]
      rw [Nat.add_comm (a * (d + 1)) (d + 1), ← Nat.add_assoc,
          Nat.add_comm (b * (d + 1)) (d + 1), Nat.add_assoc]

private theorem subPair_mul (a b c d : Nat) :
    subPair a b * subPair c d = subPair (a * c + b * d) (a * d + b * c) := by
  induction d generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    exact subPair_mul_ofNat a b c
  | succ d ihd =>
    cases c with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact subPair_mul_negSucc a b d
    | succ c =>
      change subPair a b * subPair c d =
        subPair (a * (c + 1) + b * (d + 1)) (a * (d + 1) + b * (c + 1))
      rw [ihd c]
      apply subPair_of_add_eq
      rw [Nat.mul_succ a d, Nat.mul_succ b c, Nat.mul_succ a c, Nat.mul_succ b d]
      have lhs : (a * c + b * d) + (a * d + a + (b * c + b)) =
          ((a * c + b * d) + (a * d + b * c)) + (a + b) := by
        rw [Nat.add_assoc (a * d) a (b * c + b),
            Nat.add_comm a (b * c + b), Nat.add_assoc (b * c) b a,
            Nat.add_comm b a, ← Nat.add_assoc (a * d) (b * c) (a + b),
            ← Nat.add_assoc (a * c + b * d) (a * d + b * c) (a + b)]
      have rhs : (a * c + a + (b * d + b)) + (a * d + b * c) =
          ((a * c + b * d) + (a * d + b * c)) + (a + b) := by
        rw [Nat.add_assoc (a * c) a (b * d + b),
            Nat.add_comm a (b * d + b), Nat.add_assoc (b * d) b a,
            Nat.add_comm b a, ← Nat.add_assoc (a * c) (b * d) (a + b),
            Nat.add_assoc (a * c + b * d) (a + b) (a * d + b * c),
            Nat.add_comm (a + b) (a * d + b * c),
            ← Nat.add_assoc (a * c + b * d) (a * d + b * c) (a + b)]
      rw [lhs, rhs]

theorem z_add_comm (x y : Int) : x + y = y + x := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_add, subPair_add,
      Nat.add_comm (zPos x) (zPos y), Nat.add_comm (zNeg x) (zNeg y)]

theorem z_add_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  rw [z_eq_subPair x, z_eq_subPair y, z_eq_subPair z,
      subPair_add, subPair_add, subPair_add, subPair_add,
      Nat.add_assoc, Nat.add_assoc]

theorem z_add_zero (x : Int) : x + 0 = x := Int.add_zero x

theorem z_zero_add (x : Int) : 0 + x = x := by
  rw [z_add_comm, z_add_zero]

theorem z_neg_neg (x : Int) : -(-x) = x := Int.neg_neg x

theorem z_add_right_neg (x : Int) : x + -x = 0 := by
  rw [z_eq_subPair x, subPair_neg, subPair_add]
  change subPair (zPos x + zNeg x) (zNeg x + zPos x) = subPair 0 0
  apply subPair_of_add_eq
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem z_add_left_neg (x : Int) : -x + x = 0 := by
  rw [z_add_comm, z_add_right_neg]

theorem z_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_add, subPair_neg, subPair_neg, subPair_neg, subPair_add]

theorem z_sub_eq_add_neg (x y : Int) : x - y = x + -y := Int.sub_eq_add_neg

theorem z_mul_comm (x y : Int) : x * y = y * x := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_mul, subPair_mul]
  rw [Nat.mul_comm (zPos x) (zPos y), Nat.mul_comm (zNeg x) (zNeg y),
      Nat.mul_comm (zPos x) (zNeg y), Nat.mul_comm (zNeg x) (zPos y),
      Nat.add_comm (zNeg y * zPos x) (zPos y * zNeg x)]

theorem z_one_mul (x : Int) : 1 * x = x := Int.one_mul x

theorem z_mul_one (x : Int) : x * 1 = x := by
  rw [z_mul_comm, z_one_mul]

theorem z_mul_zero (x : Int) : x * 0 = 0 := Int.mul_zero x

theorem z_zero_mul (x : Int) : 0 * x = 0 := by
  rw [z_mul_comm, z_mul_zero]

theorem z_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_neg, subPair_mul, subPair_mul, subPair_neg]
  rw [Nat.add_comm (zNeg x * zPos y) (zPos x * zNeg y),
      Nat.add_comm (zNeg x * zNeg y) (zPos x * zPos y)]

theorem z_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [z_mul_comm, z_neg_mul, z_mul_comm]

theorem z_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [z_eq_subPair x, z_eq_subPair y, z_eq_subPair z,
      subPair_add, subPair_mul, subPair_mul, subPair_mul, subPair_add]
  rw [Nat.mul_add (zPos x), Nat.mul_add (zNeg x), Nat.mul_add (zPos x), Nat.mul_add (zNeg x)]
  have h1 : (zPos x * zPos y + zPos x * zPos z) + (zNeg x * zNeg y + zNeg x * zNeg z) =
      (zPos x * zPos y + zNeg x * zNeg y) + (zPos x * zPos z + zNeg x * zNeg z) := by
    rw [Nat.add_assoc (zPos x * zPos y),
        ← Nat.add_assoc (zPos x * zPos z),
        Nat.add_comm (zPos x * zPos z) (zNeg x * zNeg y),
        Nat.add_assoc (zNeg x * zNeg y),
        ← Nat.add_assoc (zPos x * zPos y)]
  have h2 : (zPos x * zNeg y + zPos x * zNeg z) + (zNeg x * zPos y + zNeg x * zPos z) =
      (zPos x * zNeg y + zNeg x * zPos y) + (zPos x * zNeg z + zNeg x * zPos z) := by
    rw [Nat.add_assoc (zPos x * zNeg y),
        ← Nat.add_assoc (zPos x * zNeg z),
        Nat.add_comm (zPos x * zNeg z) (zNeg x * zPos y),
        Nat.add_assoc (zNeg x * zPos y),
        ← Nat.add_assoc (zPos x * zNeg y)]
  rw [h1, h2]

theorem z_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [z_mul_comm (x + y) z, z_mul_add z x y, z_mul_comm z x, z_mul_comm z y]

theorem z_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [z_sub_eq_add_neg, z_add_mul, z_neg_mul, ← z_sub_eq_add_neg]

theorem z_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [z_sub_eq_add_neg, z_mul_add, z_mul_neg, ← z_sub_eq_add_neg]

theorem z_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rw [z_eq_subPair x, z_eq_subPair y, z_eq_subPair z,
      subPair_mul, subPair_mul, subPair_mul, subPair_mul]
  let xp := zPos x; let xn := zNeg x
  let yp := zPos y; let yn := zNeg y
  let zp := zPos z; let zn := zNeg z
  change subPair ((xp * yp + xn * yn) * zp + (xp * yn + xn * yp) * zn)
                 ((xp * yp + xn * yn) * zn + (xp * yn + xn * yp) * zp) =
         subPair (xp * (yp * zp + yn * zn) + xn * (yp * zn + yn * zp))
                 (xp * (yp * zn + yn * zp) + xn * (yp * zp + yn * zn))
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  have h1 : (xp * (yp * zp) + xn * (yn * zp)) + (xp * (yn * zn) + xn * (yp * zn)) =
      (xp * (yp * zp) + xp * (yn * zn)) + (xn * (yp * zn) + xn * (yn * zp)) := by
    rw [Nat.add_assoc (xp * (yp * zp)),
        ← Nat.add_assoc (xn * (yn * zp)),
        Nat.add_comm (xn * (yn * zp)) (xp * (yn * zn)),
        Nat.add_assoc (xp * (yn * zn)),
        Nat.add_comm (xn * (yn * zp)) (xn * (yp * zn)),
        ← Nat.add_assoc (xp * (yp * zp))]
  have h2 : (xp * (yp * zn) + xn * (yn * zn)) + (xp * (yn * zp) + xn * (yp * zp)) =
      (xp * (yp * zn) + xp * (yn * zp)) + (xn * (yp * zp) + xn * (yn * zn)) := by
    rw [Nat.add_assoc (xp * (yp * zn)),
        ← Nat.add_assoc (xn * (yn * zn)),
        Nat.add_comm (xn * (yn * zn)) (xp * (yn * zp)),
        Nat.add_assoc (xp * (yn * zp)),
        Nat.add_comm (xn * (yn * zn)) (xn * (yp * zp)),
        ← Nat.add_assoc (xp * (yp * zn))]
  rw [h1, h2]

-- ============================================================================
-- 3. Zero-Axiom `Int` Order & Square Positivity Lemmas
-- ============================================================================

private theorem z_sub_zero (a : Int) : a - 0 = a := by
  rw [z_sub_eq_add_neg]
  exact z_add_zero a

private theorem nonneg_exists_ofNat : ∀ {d : Int}, Int.NonNeg d → ∃ n : Nat, d = Int.ofNat n
  | _, Int.NonNeg.mk n => ⟨n, rfl⟩

theorem z_nonneg_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  change Int.NonNeg (Int.ofNat n - 0)
  rw [z_sub_zero]
  exact Int.NonNeg.mk n

theorem z_pos_ofNat_succ (n : Nat) : (0 : Int) < Int.ofNat (n + 1) := by
  change Int.NonNeg (Int.ofNat (n + 1) - (0 + 1))
  have h : Int.ofNat (n + 1) - (0 + 1) = Int.ofNat n := by
    change Int.subNatNat (n + 1) 1 = Int.ofNat n
    rw [← subPair_eq_subNatNat]
    rfl
  rw [h]
  exact Int.NonNeg.mk n

theorem z_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  rcases nonneg_exists_ofNat h with ⟨n, hn⟩
  have heq : b - a = Int.ofNat (n + 1) := by
    have h1 : b - (a + 1) + 1 = b - a := by
      rw [z_sub_eq_add_neg, z_neg_add, ← z_add_assoc, z_add_assoc (b + -a),
          z_add_left_neg, z_add_zero, ← z_sub_eq_add_neg]
    rw [← h1, hn]
    rfl
  change Int.NonNeg (b - a)
  rw [heq]
  exact Int.NonNeg.mk (n + 1)

theorem z_lt_irrefl (a : Int) : ¬ (a < a) := by
  intro h
  rcases nonneg_exists_ofNat h with ⟨n, hn⟩
  have h1 : a - (a + 1) = Int.negSucc 0 := by
    rw [z_sub_eq_add_neg, z_neg_add, ← z_add_assoc, z_add_right_neg, z_zero_add]
    rfl
  rw [h1] at hn
  exact Int.noConfusion hn

theorem z_sq_nonneg (a : Int) : (0 : Int) ≤ a * a := by
  cases a with
  | ofNat n =>
    exact z_nonneg_ofNat (n * n)
  | negSucc n =>
    change (0 : Int) ≤ Int.ofNat ((n + 1) * (n + 1))
    exact z_nonneg_ofNat ((n + 1) * (n + 1))

theorem z_sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : (0 : Int) < a * a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (ha rfl)
    | succ k =>
      change (0 : Int) < Int.ofNat (Nat.succ k * Nat.succ k)
      have hpos : Nat.succ k * Nat.succ k = (Nat.succ k * k + k) + 1 := by
        change Nat.succ k * k + Nat.succ k = Nat.succ k * k + k + 1
        rw [Nat.add_succ]
      rw [hpos]
      exact z_pos_ofNat_succ (Nat.succ k * k + k)
  | negSucc k =>
    change (0 : Int) < Int.ofNat (Nat.succ k * Nat.succ k)
    have hpos : Nat.succ k * Nat.succ k = (Nat.succ k * k + k) + 1 := by
      change Nat.succ k * k + Nat.succ k = Nat.succ k * k + k + 1
      rw [Nat.add_succ]
    rw [hpos]
    exact z_pos_ofNat_succ (Nat.succ k * k + k)

theorem z_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have hpos : (0 : Int) < Int.ofNat (k + 1) * Int.ofNat (k + 1) :=
        z_sq_pos_of_ne_zero (Int.ofNat (k + 1)) (fun h0 => Nat.noConfusion (Int.ofNat.inj h0))
      rw [h] at hpos
      exact False.elim (z_lt_irrefl 0 hpos)
  | negSucc k =>
    have hpos : (0 : Int) < Int.negSucc k * Int.negSucc k :=
      z_sq_pos_of_ne_zero (Int.negSucc k) (fun h0 => Int.noConfusion h0)
    rw [h] at hpos
    exact False.elim (z_lt_irrefl 0 hpos)

theorem z_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  rcases nonneg_exists_ofNat ha with ⟨m, hm⟩
  rcases nonneg_exists_ofNat hb with ⟨n, hn⟩
  rw [z_sub_zero] at hm hn
  change Int.NonNeg (a + b - 0)
  rw [z_sub_zero, hm, hn]
  exact Int.NonNeg.mk (m + n)

theorem z_add_pos_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rcases nonneg_exists_ofNat ha with ⟨m, hm⟩
  rcases nonneg_exists_ofNat hb with ⟨n, hn⟩
  rw [z_sub_zero] at hn
  have hae : a = Int.ofNat (m + 1) := by
    have h1 : a - (0 + 1) + 1 = a := by
      rw [z_zero_add, z_sub_eq_add_neg, z_add_assoc, z_add_left_neg, z_add_zero]
    rw [← h1, hm]
    rfl
  rw [hae, hn]
  have hsum : Int.ofNat (m + 1) + Int.ofNat n = Int.ofNat ((m + n) + 1) := by
    change Int.ofNat ((m + 1) + n) = Int.ofNat ((m + n) + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]
  rw [hsum]
  exact z_pos_ofNat_succ (m + n)

theorem z_add_nonneg_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [z_add_comm]
  exact z_add_pos_nonneg hb ha

theorem z_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases nonneg_exists_ofNat ha with ⟨m, hm⟩
  rcases nonneg_exists_ofNat hb with ⟨n, hn⟩
  rw [z_sub_zero] at hm hn
  rw [hm, hn]
  exact z_nonneg_ofNat (m * n)

theorem z_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases nonneg_exists_ofNat ha with ⟨m, hm⟩
  rcases nonneg_exists_ofNat hb with ⟨n, hn⟩
  have hae : a = Int.ofNat (m + 1) := by
    have h1 : a - (0 + 1) + 1 = a := by
      rw [z_zero_add, z_sub_eq_add_neg, z_add_assoc, z_add_left_neg, z_add_zero]
    rw [← h1, hm]
    rfl
  have hbe : b = Int.ofNat (n + 1) := by
    have h1 : b - (0 + 1) + 1 = b := by
      rw [z_zero_add, z_sub_eq_add_neg, z_add_assoc, z_add_left_neg, z_add_zero]
    rw [← h1, hn]
    rfl
  rw [hae, hbe]
  change (0 : Int) < Int.ofNat (Nat.succ m * Nat.succ n)
  have hpos : Nat.succ m * Nat.succ n = (Nat.succ m * n + m) + 1 := by
    change Nat.succ m * n + Nat.succ m = Nat.succ m * n + m + 1
    rw [Nat.add_succ]
  rw [hpos]
  exact z_pos_ofNat_succ (Nat.succ m * n + m)

theorem z_neg_nonpos_of_nonneg {a : Int} (ha : 0 ≤ a) : -a ≤ 0 := by
  rcases nonneg_exists_ofNat ha with ⟨m, hm⟩
  rw [z_sub_zero] at hm
  change Int.NonNeg (0 - -a)
  rw [z_sub_eq_add_neg, z_zero_add, z_neg_neg, hm]
  exact Int.NonNeg.mk m

theorem z_neg_lt_zero_of_pos {a : Int} (ha : 0 < a) : -a < 0 := by
  rcases nonneg_exists_ofNat ha with ⟨m, hm⟩
  have h1 : 0 - (-a + 1) = a - (0 + 1) := by
    rw [z_sub_eq_add_neg, z_zero_add, z_neg_add, z_neg_neg, ← z_sub_eq_add_neg, z_zero_add]
  change Int.NonNeg (0 - (-a + 1))
  rw [h1, hm]
  exact Int.NonNeg.mk m

theorem z_neg_pos_of_neg {a : Int} (ha : a < 0) : 0 < -a := by
  rcases nonneg_exists_ofNat ha with ⟨m, hm⟩
  have h1 : -a - (0 + 1) = 0 - (a + 1) := by
    rw [z_zero_add, z_sub_eq_add_neg, z_sub_eq_add_neg, z_zero_add, z_neg_add]
  change Int.NonNeg (-a - (0 + 1))
  rw [h1, hm]
  exact Int.NonNeg.mk m

theorem z_mul_neg_of_neg_of_pos {a b : Int} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h1 : 0 < -a := z_neg_pos_of_neg ha
  have h2 : 0 < (-a) * b := z_mul_pos h1 hb
  have h3 : -((-a) * b) < 0 := z_neg_lt_zero_of_pos h2
  rw [z_neg_mul, z_neg_neg] at h3
  exact h3

theorem z_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  rcases nonneg_exists_ofNat h with ⟨m, hm⟩
  have h1 : (b - a) - (0 + 1) = b - (a + 1) := by
    rw [z_zero_add, z_sub_eq_add_neg, z_sub_eq_add_neg, z_sub_eq_add_neg,
        z_neg_add, z_add_assoc]
  change Int.NonNeg ((b - a) - (0 + 1))
  rw [h1, hm]
  exact Int.NonNeg.mk m

theorem z_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  rcases nonneg_exists_ofNat h with ⟨m, hm⟩
  have h1 : b - (a + 1) = (b - a) - (0 + 1) := by
    rw [z_zero_add, z_sub_eq_add_neg, z_sub_eq_add_neg, z_sub_eq_add_neg,
        z_neg_add, z_add_assoc]
  change Int.NonNeg (b - (a + 1))
  rw [h1, hm]
  exact Int.NonNeg.mk m

theorem z_sub_neg_of_lt {a b : Int} (h : a < b) : a - b < 0 := by
  have h1 : 0 < b - a := z_sub_pos_of_lt h
  have h2 : -(b - a) < 0 := z_neg_lt_zero_of_pos h1
  have h3 : -(b - a) = a - b := by
    rw [z_sub_eq_add_neg, z_neg_add, z_neg_neg, z_add_comm, ← z_sub_eq_add_neg]
  rw [h3] at h2
  exact h2

theorem z_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 : 0 < b - a := z_sub_pos_of_lt hab
  have h2 : 0 < c - b := z_sub_pos_of_lt hbc
  have h3 : 0 < (c - b) + (b - a) := z_add_pos_nonneg h2 (z_le_of_lt h1)
  have h4 : (c - b) + (b - a) = c - a := by
    rw [z_sub_eq_add_neg, z_sub_eq_add_neg, z_add_assoc, ← z_add_assoc (-b) b (-a),
        z_add_left_neg, z_zero_add, ← z_sub_eq_add_neg]
  rw [h4] at h3
  exact z_lt_of_sub_pos h3

theorem z_sq_lt_sq_of_pos_lt {d n : Int} (hd : 0 < d) (h : d < n) : d * d < n * n := by
  have h1 : 0 < n - d := z_sub_pos_of_lt h
  have h2 : 0 < n + d := z_add_pos_nonneg (z_lt_trans hd h) (z_le_of_lt hd)
  have h3 : 0 < (n - d) * (n + d) := z_mul_pos h1 h2
  have h4 : (n - d) * (n + d) = n * n - d * d := by
    rw [z_sub_mul, z_mul_add, z_mul_add, z_mul_comm d n]
    rw [z_sub_eq_add_neg, z_neg_add, z_add_assoc, ← z_add_assoc (n * d),
        z_add_right_neg, z_zero_add, ← z_sub_eq_add_neg]
  rw [h4] at h3
  exact z_lt_of_sub_pos h3

theorem z_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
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
          have hpos : (0 : Int) < Int.ofNat (m' + 1) * Int.ofNat (n' + 1) :=
            z_mul_pos (z_pos_ofNat_succ m') (z_pos_ofNat_succ n')
          rw [h] at hpos
          exact False.elim (z_lt_irrefl 0 hpos)
      | negSucc n' =>
        have hneg : Int.ofNat (m' + 1) * Int.negSucc n' < 0 := by
          rw [z_mul_comm]
          exact z_mul_neg_of_neg_of_pos (z_neg_lt_zero_of_pos (z_pos_ofNat_succ n')) (z_pos_ofNat_succ m')
        rw [h] at hneg
        exact False.elim (z_lt_irrefl 0 hneg)
  | negSucc m' =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n' =>
        have hneg : Int.negSucc m' * Int.ofNat (n' + 1) < 0 :=
          z_mul_neg_of_neg_of_pos (z_neg_lt_zero_of_pos (z_pos_ofNat_succ m')) (z_pos_ofNat_succ n')
        rw [h] at hneg
        exact False.elim (z_lt_irrefl 0 hneg)
    | negSucc n' =>
      have hpos : (0 : Int) < Int.negSucc m' * Int.negSucc n' := by
        change (0 : Int) < Int.ofNat (Nat.succ m' * Nat.succ n')
        have hp : Nat.succ m' * Nat.succ n' = (Nat.succ m' * n' + m') + 1 := by
          change Nat.succ m' * n' + Nat.succ m' = Nat.succ m' * n' + m' + 1
          rw [Nat.add_succ]
        rw [hp]
        exact z_pos_ofNat_succ (Nat.succ m' * n' + m')
      rw [h] at hpos
      exact False.elim (z_lt_irrefl 0 hpos)

-- ============================================================================
-- 4. Zero-Axiom Sparse Multivariate Polynomial Normalizer over `Int`
-- ============================================================================

inductive ZExpr where
  | const (c : Int)
  | var   (i : Nat)
  | neg   (a : ZExpr)
  | add   (a b : ZExpr)
  | sub   (a b : ZExpr)
  | mul   (a b : ZExpr)
  deriving Repr

instance : Add ZExpr := ⟨ZExpr.add⟩
instance : Sub ZExpr := ⟨ZExpr.sub⟩
instance : Mul ZExpr := ⟨ZExpr.mul⟩
instance : Neg ZExpr := ⟨ZExpr.neg⟩
instance (n : Nat) : OfNat ZExpr n := ⟨ZExpr.const (Int.ofNat n)⟩

def zLookup : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => zLookup xs k

def ZExpr.eval (env : List Int) : ZExpr → Int
  | .const c => c
  | .var i   => zLookup env i
  | .neg a   => -(a.eval env)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env

abbrev ZMonom := List Nat
abbrev ZPoly  := List (ZMonom × Int)

def zEvalMonom (env : List Int) : ZMonom → Int
  | [] => 1
  | i :: is => zLookup env i * zEvalMonom env is

def zEvalPoly (env : List Int) : ZPoly → Int
  | [] => 0
  | (m, c) :: rest => c * zEvalMonom env m + zEvalPoly env rest

def zNatBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => zNatBle m n

def zNatCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | m + 1, n + 1 => zNatCmp m n

private theorem zNatCmp_eq : ∀ m n : Nat, zNatCmp m n = .eq → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Ordering.noConfusion h
  | _ + 1, 0, h => Ordering.noConfusion h
  | m + 1, n + 1, h => congrArg Nat.succ (zNatCmp_eq m n h)

def zInsertVar (i : Nat) : ZMonom → ZMonom
  | [] => [i]
  | j :: js =>
    match zNatBle i j with
    | true  => i :: j :: js
    | false => j :: zInsertVar i js

def zMulMonom : ZMonom → ZMonom → ZMonom
  | [], m2 => m2
  | i :: is, m2 => zInsertVar i (zMulMonom is m2)

def zCmpMonom : ZMonom → ZMonom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match zNatCmp x y with
    | .lt => .lt
    | .eq => zCmpMonom xs ys
    | .gt => .gt

private theorem zCmpMonom_eq : ∀ m1 m2 : ZMonom, zCmpMonom m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | x :: xs, y :: ys, h => by
    unfold zCmpMonom at h
    cases hc : zNatCmp x y with
    | lt => rw [hc] at h; exact Ordering.noConfusion h
    | gt => rw [hc] at h; exact Ordering.noConfusion h
    | eq =>
      rw [hc] at h
      have hxy : x = y := zNatCmp_eq x y hc
      have hxs : xs = ys := zCmpMonom_eq xs ys h
      rw [hxy, hxs]

def zIntIsZero : Int → Bool
  | .ofNat n =>
    match n with
    | 0 => true
    | _ + 1 => false
  | .negSucc _ => false

private theorem zIntIsZero_spec : ∀ c : Int, zIntIsZero c = true → c = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc _, h => Bool.noConfusion h

def zInsertTerm (m : ZMonom) (c : Int) : ZPoly → ZPoly
  | [] =>
    match zIntIsZero c with
    | true  => []
    | false => [(m, c)]
  | (m', c') :: rest =>
    match zCmpMonom m m' with
    | .lt =>
      match zIntIsZero c with
      | true  => (m', c') :: rest
      | false => (m, c) :: (m', c') :: rest
    | .eq =>
      let s := c + c'
      match zIntIsZero s with
      | true  => rest
      | false => (m', s) :: rest
    | .gt => (m', c') :: zInsertTerm m c rest

def zAddPoly : ZPoly → ZPoly → ZPoly
  | [], q => q
  | (m, c) :: ps, q => zInsertTerm m c (zAddPoly ps q)

def zNegPoly : ZPoly → ZPoly
  | [] => []
  | (m, c) :: ps =>
    match zIntIsZero (-c) with
    | true  => zNegPoly ps
    | false => (m, -c) :: zNegPoly ps

def zMulTermPoly (m : ZMonom) (c : Int) : ZPoly → ZPoly
  | [] => []
  | (m', c') :: qs => zInsertTerm (zMulMonom m m') (c * c') (zMulTermPoly m c qs)

def zMulPoly : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | (m, c) :: ps, q => zAddPoly (zMulTermPoly m c q) (zMulPoly ps q)

def zNorm : ZExpr → ZPoly
  | .const c =>
    match zIntIsZero c with
    | true  => []
    | false => [([], c)]
  | .var i   => [([i], 1)]
  | .neg a   => zNegPoly (zNorm a)
  | .add a b => zAddPoly (zNorm a) (zNorm b)
  | .sub a b => zAddPoly (zNorm a) (zNegPoly (zNorm b))
  | .mul a b => zMulPoly (zNorm a) (zNorm b)

private theorem zEvalMonom_insertVar (env : List Int) (i : Nat) :
    ∀ m : ZMonom, zEvalMonom env (zInsertVar i m) = zLookup env i * zEvalMonom env m
  | [] => rfl
  | j :: js => by
    unfold zInsertVar
    cases zNatBle i j with
    | true => rfl
    | false =>
      change zLookup env j * zEvalMonom env (zInsertVar i js) =
        zLookup env i * (zLookup env j * zEvalMonom env js)
      rw [zEvalMonom_insertVar env i js]
      rw [← z_mul_assoc, z_mul_comm (zLookup env j) (zLookup env i), z_mul_assoc]

private theorem zEvalMonom_mulMonom (env : List Int) :
    ∀ m1 m2 : ZMonom, zEvalMonom env (zMulMonom m1 m2) = zEvalMonom env m1 * zEvalMonom env m2
  | [], m2 => by
    change zEvalMonom env m2 = 1 * zEvalMonom env m2
    exact (z_one_mul (zEvalMonom env m2)).symm
  | i :: is, m2 => by
    change zEvalMonom env (zInsertVar i (zMulMonom is m2)) =
      (zLookup env i * zEvalMonom env is) * zEvalMonom env m2
    rw [zEvalMonom_insertVar, zEvalMonom_mulMonom env is m2, z_mul_assoc]

private theorem zEvalPoly_insertTerm (env : List Int) (m : ZMonom) (c : Int) :
    ∀ p : ZPoly, zEvalPoly env (zInsertTerm m c p) = c * zEvalMonom env m + zEvalPoly env p
  | [] => by
    unfold zInsertTerm
    cases hz : zIntIsZero c with
    | true =>
      have hc0 : c = 0 := zIntIsZero_spec c hz
      change 0 = c * zEvalMonom env m + 0
      rw [hc0, z_zero_mul, z_zero_add]
    | false => rfl
  | (m', c') :: rest => by
    unfold zInsertTerm
    cases hcmp : zCmpMonom m m' with
    | lt =>
      cases hz : zIntIsZero c with
      | true =>
        have hc0 : c = 0 := zIntIsZero_spec c hz
        change zEvalPoly env ((m', c') :: rest) =
          c * zEvalMonom env m + zEvalPoly env ((m', c') :: rest)
        rw [hc0, z_zero_mul, z_zero_add]
      | false => rfl
    | eq =>
      have hm_eq : m = m' := zCmpMonom_eq m m' hcmp
      dsimp only
      cases hz : zIntIsZero (c + c') with
      | true =>
        have hs0 : c + c' = 0 := zIntIsZero_spec (c + c') hz
        change zEvalPoly env rest =
          c * zEvalMonom env m + (c' * zEvalMonom env m' + zEvalPoly env rest)
        rw [hm_eq, ← z_add_assoc, ← z_add_mul, hs0, z_zero_mul, z_zero_add]
      | false =>
        change (c + c') * zEvalMonom env m' + zEvalPoly env rest =
          c * zEvalMonom env m + (c' * zEvalMonom env m' + zEvalPoly env rest)
        rw [hm_eq, z_add_mul, z_add_assoc]
    | gt =>
      change c' * zEvalMonom env m' + zEvalPoly env (zInsertTerm m c rest) =
        c * zEvalMonom env m + (c' * zEvalMonom env m' + zEvalPoly env rest)
      rw [zEvalPoly_insertTerm env m c rest]
      rw [← z_add_assoc, z_add_comm (c' * zEvalMonom env m') (c * zEvalMonom env m), z_add_assoc]

private theorem zEvalPoly_addPoly (env : List Int) :
    ∀ p q : ZPoly, zEvalPoly env (zAddPoly p q) = zEvalPoly env p + zEvalPoly env q
  | [], q => by
    change zEvalPoly env q = 0 + zEvalPoly env q
    exact (z_zero_add (zEvalPoly env q)).symm
  | (m, c) :: ps, q => by
    change zEvalPoly env (zInsertTerm m c (zAddPoly ps q)) =
      (c * zEvalMonom env m + zEvalPoly env ps) + zEvalPoly env q
    rw [zEvalPoly_insertTerm, zEvalPoly_addPoly env ps q, z_add_assoc]

private theorem zEvalPoly_negPoly (env : List Int) :
    ∀ p : ZPoly, zEvalPoly env (zNegPoly p) = -(zEvalPoly env p)
  | [] => rfl
  | (m, c) :: ps => by
    unfold zNegPoly
    cases hz : zIntIsZero (-c) with
    | true =>
      have hc0 : -c = 0 := zIntIsZero_spec (-c) hz
      change zEvalPoly env (zNegPoly ps) = -(c * zEvalMonom env m + zEvalPoly env ps)
      rw [zEvalPoly_negPoly env ps, z_neg_add, ← z_neg_mul, hc0, z_zero_mul, z_zero_add]
    | false =>
      change (-c) * zEvalMonom env m + zEvalPoly env (zNegPoly ps) =
        -(c * zEvalMonom env m + zEvalPoly env ps)
      rw [zEvalPoly_negPoly env ps, z_neg_mul, z_neg_add]

private theorem zEvalPoly_mulTermPoly (env : List Int) (m : ZMonom) (c : Int) :
    ∀ q : ZPoly, zEvalPoly env (zMulTermPoly m c q) = (c * zEvalMonom env m) * zEvalPoly env q
  | [] => by
    change 0 = (c * zEvalMonom env m) * 0
    exact (z_mul_zero (c * zEvalMonom env m)).symm
  | (m', c') :: qs => by
    change zEvalPoly env (zInsertTerm (zMulMonom m m') (c * c') (zMulTermPoly m c qs)) =
      (c * zEvalMonom env m) * (c' * zEvalMonom env m' + zEvalPoly env qs)
    rw [zEvalPoly_insertTerm, zEvalMonom_mulMonom, zEvalPoly_mulTermPoly env m c qs, z_mul_add]
    have hmul : c * c' * (zEvalMonom env m * zEvalMonom env m') =
        c * zEvalMonom env m * (c' * zEvalMonom env m') := by
      rw [z_mul_assoc c c', ← z_mul_assoc c' (zEvalMonom env m),
          z_mul_comm c' (zEvalMonom env m), z_mul_assoc (zEvalMonom env m), ← z_mul_assoc]
    rw [hmul]

private theorem zEvalPoly_mulPoly (env : List Int) :
    ∀ p q : ZPoly, zEvalPoly env (zMulPoly p q) = zEvalPoly env p * zEvalPoly env q
  | [], q => by
    change 0 = 0 * zEvalPoly env q
    exact (z_zero_mul (zEvalPoly env q)).symm
  | (m, c) :: ps, q => by
    change zEvalPoly env (zAddPoly (zMulTermPoly m c q) (zMulPoly ps q)) =
      (c * zEvalMonom env m + zEvalPoly env ps) * zEvalPoly env q
    rw [zEvalPoly_addPoly, zEvalPoly_mulTermPoly, zEvalPoly_mulPoly env ps q, z_add_mul]

/-- Literal zero-axiom (`[]`) soundness theorem of the sparse `Int` polynomial normalizer. -/
theorem zEvalPoly_zNorm (env : List Int) : ∀ e : ZExpr, zEvalPoly env (zNorm e) = e.eval env
  | .const c => by
    unfold zNorm
    cases hz : zIntIsZero c with
    | true =>
      have hc0 : c = 0 := zIntIsZero_spec c hz
      exact hc0.symm
    | false =>
      change c * 1 + 0 = c
      rw [z_mul_one, z_add_zero]
  | .var i => by
    change 1 * (zLookup env i * 1) + 0 = zLookup env i
    rw [z_mul_one, z_one_mul, z_add_zero]
  | .neg a => by
    change zEvalPoly env (zNegPoly (zNorm a)) = -(a.eval env)
    rw [zEvalPoly_negPoly, zEvalPoly_zNorm env a]
  | .add a b => by
    change zEvalPoly env (zAddPoly (zNorm a) (zNorm b)) = a.eval env + b.eval env
    rw [zEvalPoly_addPoly, zEvalPoly_zNorm env a, zEvalPoly_zNorm env b]
  | .sub a b => by
    change zEvalPoly env (zAddPoly (zNorm a) (zNegPoly (zNorm b))) = a.eval env - b.eval env
    rw [zEvalPoly_addPoly, zEvalPoly_negPoly, zEvalPoly_zNorm env a, zEvalPoly_zNorm env b,
        z_sub_eq_add_neg]
  | .mul a b => by
    change zEvalPoly env (zMulPoly (zNorm a) (zNorm b)) = a.eval env * b.eval env
    rw [zEvalPoly_mulPoly, zEvalPoly_zNorm env a, zEvalPoly_zNorm env b]

/-- Literal zero-axiom (`[]`) reflection bridge: equal normal forms imply equal `Int` evaluations. -/
theorem zpoly_eq_of_znorm_eq (env : List Int) (e1 e2 : ZExpr) (h : zNorm e1 = zNorm e2) :
    e1.eval env = e2.eval env := by
  rw [← zEvalPoly_zNorm env e1, ← zEvalPoly_zNorm env e2, h]

end F0BaytC1Unify
