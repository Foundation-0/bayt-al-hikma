/-
SPDX-License-Identifier: Apache-2.0
EXP-HOROLOGY-OPERATORS-V1: Exact Horological Operators (O1-O6) & Constructive Obstructions.
Pure-Init Lean 4.36.0 library staged for Foundation-0/ground0.
Zero Mathlib, zero sorry, zero axiom, literal [] axioms on every public theorem,
verified by `leanchecker --fresh` (RC=0) and live `#print axioms`.
-/

namespace HorologyOperators

/-! ## Section 0: Axiom-Free Pure-Init Arithmetic Core (`Nat`, `Int`, Order, Reflective `ZExpr`) -/

def D (p n : Nat) : Int := Int.subNatNat p n

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

theorem nat_add_sub_cancel_af (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem nat_add_sub_of_le_af {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_add_left_cancel_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem nat_add_right_cancel_af {k a b : Nat} (h : a + k = b + k) : a = b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_add_left_cancel_af h

theorem nat_le_of_add_le_add_left_af {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_right_af {k a b : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_le_of_add_le_add_left_af h

theorem nat_lt_or_ge_af (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_le_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_le_add_both_af {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_lt_add_both_af {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have hs : (a + 1) + c ≤ b + c := Nat.add_le_add_right h1 c
  rw [Nat.succ_add] at hs
  exact Nat.le_trans hs (Nat.add_le_add_left h2 b)

theorem nat_zero_sub_af (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change (0 - b).pred = 0
      rw [ih]
      rfl

theorem nat_beq_true_eq_af {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ _ => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

theorem nat_mul_le_mul_both_af {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

theorem nat_mul_lt_mul_of_pos_right_af {a b c : Nat} (h1 : a < b) (hc : 0 < c) : a * c < b * c := by
  cases c with
  | zero => exact False.elim (Nat.not_lt_zero 0 hc)
  | succ c =>
      have hle : (a + 1) * (c + 1) ≤ b * (c + 1) := Nat.mul_le_mul_right (c + 1) h1
      rw [nat_add_mul_af a 1 (c + 1), Nat.one_mul] at hle
      have hstep : a * (c + 1) + 1 ≤ a * (c + 1) + (c + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le c)) (a * (c + 1))
      exact Nat.le_trans hstep hle

theorem d_pos (p : Nat) : D p 0 = Int.ofNat p := by
  unfold D Int.subNatNat
  rw [nat_zero_sub_af p]
  rfl

theorem d_neg_succ (n : Nat) : D 0 (n + 1) = Int.negSucc n := rfl

theorem d_succ_succ (p n : Nat) : D (p + 1) (n + 1) = D p n := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem d_add_add (k p n : Nat) : D (p + k) (n + k) = D p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ p k, Nat.add_succ n k, d_succ_succ]
      exact ih

theorem d_pos_shift (k n : Nat) : D (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := d_add_add n k 0
  rw [Nat.zero_add, d_pos] at h
  exact h

theorem d_neg_shift (p k : Nat) : D p (p + (k + 1)) = Int.negSucc k := by
  have h := d_add_add p 0 (k + 1)
  rw [Nat.zero_add, Nat.add_comm (k + 1) p] at h
  exact h

theorem d_self_zero (n : Nat) : D n n = 0 := by
  have h := d_pos_shift 0 n
  rw [Nat.add_zero] at h
  exact h

theorem d_eq_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 = p2 + n1) : D p1 n1 = D p2 n2 := by
  have h1 : D (p1 + n2) (n1 + n2) = D p1 n1 := d_add_add n2 p1 n1
  have h2 : D (p2 + n1) (n2 + n1) = D p2 n2 := d_add_add n1 p2 n2
  rw [← h1, ← h2, h, Nat.add_comm n1 n2]

theorem d_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ D p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ D p n = Int.negSucc k) := by
  cases nat_lt_or_ge_af p n with
  | inl hlt =>
      have hsub : p + (n - p) = n := nat_add_sub_of_le_af (Nat.le_of_lt hlt)
      cases hd : n - p with
      | zero =>
          rw [hd, Nat.add_zero] at hsub
          rw [hsub] at hlt
          exact False.elim (Nat.lt_irrefl n hlt)
      | succ k =>
          rw [hd] at hsub
          refine Or.inr ⟨k, hsub.symm, ?_⟩
          have h1 := d_neg_shift p k
          rw [hsub] at h1
          exact h1
  | inr hge =>
      have hsub : n + (p - n) = p := nat_add_sub_of_le_af hge
      refine Or.inl ⟨p - n, hsub.symm, ?_⟩
      have h1 := d_pos_shift (p - n) n
      rw [hsub] at h1
      exact h1

theorem int_eq_D (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat k => exact ⟨k, 0, (d_pos k).symm⟩
  | negSucc k => exact ⟨0, k + 1, rfl⟩

theorem d_cross_of_eq {p1 n1 p2 n2 : Nat} (h : D p1 n1 = D p2 n2) : p1 + n2 = p2 + n1 := by
  cases d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2] at h
          have hk : k1 = k2 := Int.ofNat.inj h
          rw [hp1, hp2, hk]
          rw [Nat.add_assoc n1 k2 n2, Nat.add_comm k2 n2, ← Nat.add_assoc n1 n2 k2,
              Nat.add_comm n1 n2, Nat.add_assoc n2 n1 k2, Nat.add_comm n1 k2, ← Nat.add_assoc n2 k2 n1]
      | inr h2 =>
          rcases h2 with ⟨k2, _, hd2⟩
          rw [hd1, hd2] at h
          cases h
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, _, hd2⟩
          rw [hd1, hd2] at h
          cases h
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2] at h
          have hk : k1 = k2 := Int.negSucc.inj h
          rw [hn1, hn2, hk]
          rw [Nat.add_comm p1 (p2 + (k2 + 1)), Nat.add_assoc p2 (k2 + 1) p1,
              Nat.add_comm (k2 + 1) p1, ← Nat.add_assoc p2 p1 (k2 + 1), Nat.add_assoc p2 p1 (k2 + 1)]

theorem d_add (p1 n1 p2 n2 : Nat) : D p1 n1 + D p2 n2 = D (p1 + p2) (n1 + n2) := by
  cases d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hp1, hp2]
          have hsum : (n1 + k1) + (n2 + k2) = (n1 + n2) + (k1 + k2) := nat_add_four_swap n1 k1 n2 k2
          rw [hsum, d_pos_shift (k1 + k2) (n1 + n2)]
          rfl
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hp1, hn2]
          change D k1 (k2 + 1) = D (n1 + k1 + p2) (n1 + (p2 + (k2 + 1)))
          apply d_eq_of_cross
          have e1 : k1 + (n1 + (p2 + (k2 + 1))) = (k1 + n1) + (p2 + (k2 + 1)) :=
            (Nat.add_assoc k1 n1 (p2 + (k2 + 1))).symm
          have e2 : (k1 + n1) + (p2 + (k2 + 1)) = (n1 + k1) + (p2 + (k2 + 1)) := by
            rw [Nat.add_comm k1 n1]
          have e3 : (n1 + k1) + (p2 + (k2 + 1)) = (n1 + k1 + p2) + (k2 + 1) :=
            (Nat.add_assoc (n1 + k1) p2 (k2 + 1)).symm
          exact (e1.trans e2).trans e3
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hn1, hp2]
          change D k2 (k1 + 1) = D (p1 + (n2 + k2)) (p1 + (k1 + 1) + n2)
          apply d_eq_of_cross
          have e1 : k2 + (p1 + (k1 + 1) + n2) = (p1 + (k1 + 1) + n2) + k2 :=
            Nat.add_comm k2 (p1 + (k1 + 1) + n2)
          have e2 : (p1 + (k1 + 1) + n2) + k2 = (p1 + (k1 + 1)) + (n2 + k2) :=
            Nat.add_assoc (p1 + (k1 + 1)) n2 k2
          have e3 : (p1 + (k1 + 1)) + (n2 + k2) = p1 + ((k1 + 1) + (n2 + k2)) :=
            Nat.add_assoc p1 (k1 + 1) (n2 + k2)
          have e4 : p1 + ((k1 + 1) + (n2 + k2)) = p1 + ((n2 + k2) + (k1 + 1)) := by
            rw [Nat.add_comm (k1 + 1) (n2 + k2)]
          have e5 : p1 + ((n2 + k2) + (k1 + 1)) = (p1 + (n2 + k2)) + (k1 + 1) :=
            (Nat.add_assoc p1 (n2 + k2) (k1 + 1)).symm
          exact (((e1.trans e2).trans e3).trans e4).trans e5
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hn1, hn2]
          have hinner : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
            rw [← Nat.add_assoc (k1 + 1) k2 1, Nat.add_assoc k1 1 k2,
                Nat.add_comm 1 k2, ← Nat.add_assoc k1 k2 1]
          have hsum : (p1 + (k1 + 1)) + (p2 + (k2 + 1)) = (p1 + p2) + ((k1 + k2 + 1) + 1) := by
            rw [nat_add_four_swap p1 (k1 + 1) p2 (k2 + 1), hinner]
          rw [hsum, d_neg_shift (p1 + p2) (k1 + k2 + 1)]
          rfl

theorem d_neg (p n : Nat) : -(D p n) = D n p := by
  cases d_decomp p n with
  | inl h =>
      rcases h with ⟨k, hp, hd⟩
      rw [hd, hp]
      cases k with
      | zero =>
          rw [Nat.add_zero, d_self_zero]
          rfl
      | succ k =>
          rw [d_neg_shift n k]
          rfl
  | inr h =>
      rcases h with ⟨k, hn, hd⟩
      rw [hd, hn, d_pos_shift (k + 1) p]
      rfl

theorem d_sub (p1 n1 p2 n2 : Nat) : D p1 n1 - D p2 n2 = D (p1 + n2) (n1 + p2) := by
  change D p1 n1 + -(D p2 n2) = D (p1 + n2) (n1 + p2)
  rw [d_neg, d_add]

theorem negOfNat_eq_D (k : Nat) : Int.negOfNat k = D 0 k := by
  cases k with
  | zero => rfl
  | succ k => rfl

theorem d_mul (p1 n1 p2 n2 : Nat) :
    D p1 n1 * D p2 n2 = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  cases d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hp1, hp2]
          have hl : Int.ofNat k1 * Int.ofNat k2 = D (k1 * k2) 0 := (d_pos (k1 * k2)).symm
          rw [hl]
          apply d_eq_of_cross
          rw [Nat.add_zero, nat_add_mul_af n1 k1 (n2 + k2), Nat.mul_add n1 n2 k2, Nat.mul_add k1 n2 k2,
              nat_add_mul_af n1 k1 n2]
          rw [← Nat.add_assoc (n1 * n2 + n1 * k2) (k1 * n2) (k1 * k2)]
          rw [Nat.add_comm (k1 * k2) _, ← Nat.add_assoc (n1 * n2 + k1 * n2) (n1 * n2) (n1 * k2)]
          rw [Nat.add_assoc (n1 * n2) (k1 * n2) (n1 * n2), Nat.add_comm (k1 * n2) (n1 * n2),
              ← Nat.add_assoc (n1 * n2) (n1 * n2) (k1 * n2)]
          rw [Nat.add_assoc (n1 * n2 + n1 * n2) (k1 * n2) (n1 * k2), Nat.add_comm (k1 * n2) (n1 * k2),
              ← Nat.add_assoc (n1 * n2 + n1 * n2) (n1 * k2) (k1 * n2)]
          rw [Nat.add_assoc (n1 * n2) (n1 * n2) (n1 * k2), Nat.add_comm (n1 * n2) (n1 * k2),
              ← Nat.add_assoc (n1 * n2) (n1 * k2) (n1 * n2)]
          rw [Nat.add_assoc (n1 * n2 + n1 * k2) (n1 * n2) (k1 * n2), Nat.add_comm (n1 * n2) (k1 * n2),
              ← Nat.add_assoc (n1 * n2 + n1 * k2) (k1 * n2) (n1 * n2)]
          rw [Nat.add_assoc (n1 * n2 + n1 * k2 + k1 * n2) (n1 * n2) (k1 * k2),
              Nat.add_comm (n1 * n2) (k1 * k2), ← Nat.add_assoc (n1 * n2 + n1 * k2 + k1 * n2) (k1 * k2) (n1 * n2),
              Nat.add_comm (n1 * n2) (n1 * k2)]
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hp1, hn2]
          change Int.negOfNat (k1 * (k2 + 1)) = _
          rw [negOfNat_eq_D]
          apply d_eq_of_cross
          rw [Nat.zero_add, nat_add_mul_af n1 k1 p2, Nat.mul_add n1 p2 (k2 + 1),
              nat_add_mul_af n1 k1 (p2 + (k2 + 1)), Nat.mul_add n1 p2 (k2 + 1), Nat.mul_add k1 p2 (k2 + 1)]
          rw [← Nat.add_assoc (n1 * p2 + n1 * (k2 + 1)) (k1 * p2) (k1 * (k2 + 1)),
              Nat.add_assoc (n1 * p2 + n1 * (k2 + 1) + k1 * p2) (k1 * (k2 + 1)) (n1 * p2),
              Nat.add_comm (k1 * (k2 + 1)) (n1 * p2),
              ← Nat.add_assoc (n1 * p2 + n1 * (k2 + 1) + k1 * p2) (n1 * p2) (k1 * (k2 + 1))]
          apply congrArg (· + k1 * (k2 + 1))
          rw [Nat.add_comm (n1 * p2 + n1 * (k2 + 1)) (k1 * p2),
              Nat.add_assoc (k1 * p2) (n1 * p2 + n1 * (k2 + 1)) (n1 * p2),
              Nat.add_comm (n1 * p2 + n1 * (k2 + 1)) (n1 * p2),
              ← Nat.add_assoc (k1 * p2) (n1 * p2) (n1 * p2 + n1 * (k2 + 1)),
              Nat.add_comm (k1 * p2) (n1 * p2)]
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hn1, hp2]
          change Int.negOfNat ((k1 + 1) * k2) = _
          rw [negOfNat_eq_D]
          apply d_eq_of_cross
          rw [Nat.zero_add, Nat.mul_add p1 n2 k2, nat_add_mul_af p1 (k1 + 1) n2,
              nat_add_mul_af p1 (k1 + 1) (n2 + k2), Nat.mul_add p1 n2 k2, Nat.mul_add (k1 + 1) n2 k2]
          rw [← Nat.add_assoc (p1 * n2 + p1 * k2) ((k1 + 1) * n2) ((k1 + 1) * k2),
              ← Nat.add_assoc (p1 * n2) (p1 * n2 + p1 * k2 + (k1 + 1) * n2) ((k1 + 1) * k2)]
          apply congrArg (· + (k1 + 1) * k2)
          rw [← Nat.add_assoc (p1 * n2) (p1 * n2 + p1 * k2) ((k1 + 1) * n2),
              Nat.add_comm (p1 * n2) (p1 * n2 + p1 * k2),
              Nat.add_assoc (p1 * n2 + p1 * k2) (p1 * n2) ((k1 + 1) * n2)]
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hn1, hn2]
          have hl : Int.negSucc k1 * Int.negSucc k2 = D ((k1 + 1) * (k2 + 1)) 0 :=
            (d_pos ((k1 + 1) * (k2 + 1))).symm
          rw [hl]
          apply d_eq_of_cross
          rw [Nat.add_zero, Nat.mul_add p1 p2 (k2 + 1), nat_add_mul_af p1 (k1 + 1) p2,
              nat_add_mul_af p1 (k1 + 1) (p2 + (k2 + 1)), Nat.mul_add p1 p2 (k2 + 1),
              Nat.mul_add (k1 + 1) p2 (k2 + 1)]
          rw [← Nat.add_assoc (p1 * p2 + p1 * (k2 + 1)) ((k1 + 1) * p2) ((k1 + 1) * (k2 + 1)),
              ← Nat.add_assoc (p1 * p2) (p1 * p2 + p1 * (k2 + 1) + (k1 + 1) * p2) ((k1 + 1) * (k2 + 1)),
              Nat.add_comm ((k1 + 1) * (k2 + 1)) _]
          apply congrArg (· + (k1 + 1) * (k2 + 1))
          rw [← Nat.add_assoc (p1 * p2) (p1 * p2 + p1 * (k2 + 1)) ((k1 + 1) * p2),
              Nat.add_comm (p1 * p2) (p1 * p2 + p1 * (k2 + 1)),
              Nat.add_assoc (p1 * p2 + p1 * (k2 + 1)) (p1 * p2) ((k1 + 1) * p2)]

/-! ### Core Axiom-Free `Int` Ring & Order Laws -/

theorem zadd_comm (a b : Int) : a + b = b + a := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_add, d_add, Nat.add_comm p1 p2, Nat.add_comm n1 n2]

theorem zadd_assoc (a b c : Int) : (a + b) + c = a + (b + c) := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rw [d_add, d_add, d_add, d_add, Nat.add_assoc p1 p2 p3, Nat.add_assoc n1 n2 n3]

theorem zzero_add (a : Int) : 0 + a = a := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D 0 0 + D p n = D p n
  rw [d_add, Nat.zero_add, Nat.zero_add]

theorem zadd_zero (a : Int) : a + 0 = a := by
  rw [zadd_comm, zzero_add]

theorem zadd_neg_self (a : Int) : a + -a = 0 := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  rw [d_neg, d_add, Nat.add_comm n p, d_self_zero]

theorem zneg_add_self (a : Int) : -a + a = 0 := by
  rw [zadd_comm, zadd_neg_self]

theorem zsub_eq_add_neg (a b : Int) : a - b = a + -b := rfl

theorem zsub_self (a : Int) : a - a = 0 := zadd_neg_self a

theorem zsub_zero (a : Int) : a - 0 = a := zadd_zero a

theorem zneg_neg (a : Int) : -(-a) = a := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  rw [d_neg, d_neg]

theorem zneg_add (a b : Int) : -(a + b) = -a + -b := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_add, d_neg, d_neg, d_neg, d_add]

theorem zmul_comm (a b : Int) : a * b = b * a := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_mul, d_mul, Nat.mul_comm p1 p2, Nat.mul_comm n1 n2,
      Nat.mul_comm p1 n2, Nat.mul_comm n1 p2, Nat.add_comm (n2 * p1) (p2 * n1)]

theorem zmul_zero (a : Int) : a * 0 = 0 := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D p n * D 0 0 = 0
  rw [d_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  rfl

theorem zzero_mul (a : Int) : 0 * a = 0 := by
  rw [zmul_comm, zmul_zero]

theorem zmul_one (a : Int) : a * 1 = a := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D p n * D 1 0 = D p n
  rw [d_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem zone_mul (a : Int) : 1 * a = a := by
  rw [zmul_comm, zmul_one]

theorem zmul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_neg, d_mul, d_mul, d_neg]

theorem zneg_mul (a b : Int) : (-a) * b = -(a * b) := by
  rw [zmul_comm, zmul_neg, zmul_comm]

theorem zmul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rw [d_add, d_mul, d_mul, d_mul, d_add,
      Nat.mul_add p1 p2 p3, Nat.mul_add n1 n2 n3,
      Nat.mul_add p1 n2 n3, Nat.mul_add n1 p2 p3,
      nat_add_four_swap (p1 * p2) (p1 * p3) (n1 * n2) (n1 * n3),
      nat_add_four_swap (p1 * n2) (p1 * n3) (n1 * p2) (n1 * p3)]

theorem zadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [zmul_comm, zmul_add, zmul_comm c a, zmul_comm c b]

theorem zmul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [zsub_eq_add_neg, zmul_add, zmul_neg, ← zsub_eq_add_neg]

theorem zsub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [zmul_comm, zmul_sub, zmul_comm c a, zmul_comm c b]

theorem zmul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rw [d_mul, d_mul, d_mul, d_mul,
      nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af,
      nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  apply d_eq_of_cross
  have h1 : (p1 * (p2 * p3) + n1 * (n2 * p3)) + (p1 * (n2 * n3) + n1 * (p2 * n3))
          = (p1 * (p2 * p3) + p1 * (n2 * n3)) + (n1 * (p2 * n3) + n1 * (n2 * p3)) := by
    rw [nat_add_four_swap (p1 * (p2 * p3)) (n1 * (n2 * p3)) (p1 * (n2 * n3)) (n1 * (p2 * n3)),
        Nat.add_comm (n1 * (n2 * p3)) (n1 * (p2 * n3))]
  have h2 : (p1 * (p2 * n3) + n1 * (n2 * n3)) + (p1 * (n2 * p3) + n1 * (p2 * p3))
          = (p1 * (p2 * n3) + p1 * (n2 * p3)) + (n1 * (p2 * p3) + n1 * (n2 * n3)) := by
    rw [nat_add_four_swap (p1 * (p2 * n3)) (n1 * (n2 * n3)) (p1 * (n2 * p3)) (n1 * (p2 * p3)),
        Nat.add_comm (n1 * (n2 * n3)) (n1 * (p2 * p3))]
  rw [h1, h2]

theorem zadd_left_cancel {k a b : Int} (h : k + a = k + b) : a = b := by
  have h2 : (-k) + (k + a) = (-k) + (k + b) := congrArg ((-k) + ·) h
  rw [← zadd_assoc, ← zadd_assoc, zneg_add_self, zzero_add, zzero_add] at h2
  exact h2

theorem zadd_right_cancel {k a b : Int} (h : a + k = b + k) : a = b := by
  rw [zadd_comm a k, zadd_comm b k] at h
  exact zadd_left_cancel h

theorem zsub_eq_zero_of_eq {a b : Int} (h : a = b) : a - b = 0 := by
  rw [h, zsub_self]

theorem zeq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h2 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero, zzero_add] at h2
  exact h2

theorem d_le_of_nonneg {p n : Nat} (hnn : Int.NonNeg (D p n)) : n ≤ p := by
  cases d_decomp p n with
  | inl h =>
      rcases h with ⟨k, hp, _⟩
      rw [hp]
      exact Nat.le_add_right n k
  | inr h =>
      rcases h with ⟨k, _, hd⟩
      rw [hd] at hnn
      cases hnn

theorem d_nonneg_of_le {p n : Nat} (hle : n ≤ p) : Int.NonNeg (D p n) := by
  have hsub : n + (p - n) = p := nat_add_sub_of_le_af hle
  have hd : D p n = Int.ofNat (p - n) := by
    have h1 := d_pos_shift (p - n) n
    rw [hsub] at h1
    exact h1
  rw [hd]
  exact Int.NonNeg.mk (p - n)

theorem d_cross_of_le {p1 n1 p2 n2 : Nat} (h : D p1 n1 ≤ D p2 n2) : p1 + n2 ≤ p2 + n1 := by
  change Int.NonNeg (D p2 n2 - D p1 n1) at h
  rw [d_sub] at h
  have hle := d_le_of_nonneg h
  rw [Nat.add_comm n2 p1] at hle
  exact hle

theorem d_le_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 ≤ p2 + n1) : D p1 n1 ≤ D p2 n2 := by
  change Int.NonNeg (D p2 n2 - D p1 n1)
  rw [d_sub]
  rw [Nat.add_comm p1 n2] at h
  exact d_nonneg_of_le h

theorem d_cross_of_lt {p1 n1 p2 n2 : Nat} (h : D p1 n1 < D p2 n2) : p1 + n2 < p2 + n1 := by
  change Int.NonNeg (D p2 n2 - (D p1 n1 + D 1 0)) at h
  rw [d_add, Nat.add_zero, d_sub] at h
  have hle := d_le_of_nonneg h
  have h1 : n2 + (p1 + 1) = (p1 + n2) + 1 := by
    rw [Nat.add_comm n2 (p1 + 1), Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1]
  rw [h1, Nat.add_zero] at hle
  exact hle

theorem d_lt_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 < p2 + n1) : D p1 n1 < D p2 n2 := by
  change Int.NonNeg (D p2 n2 - (D p1 n1 + D 1 0))
  rw [d_add, Nat.add_zero, d_sub]
  have h1 : n2 + (p1 + 1) = (p1 + n2) + 1 := by
    rw [Nat.add_comm n2 (p1 + 1), Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1]
  have hle : n2 + (p1 + 1) ≤ p2 + (n1 + 0) := by
    rw [h1, Nat.add_zero]
    exact h
  exact d_nonneg_of_le hle

theorem zlt_add_right {a b : Int} (c : Int) (h : a < b) : a + c < b + c := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  have hc := d_cross_of_lt h
  rw [d_add, d_add]
  apply d_lt_of_cross
  rw [nat_add_four_swap p1 p3 n2 n3, nat_add_four_swap p2 p3 n1 n3]
  exact nat_lt_add_both_af hc (Nat.le_refl (p3 + n3))

theorem zlt_trans {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  have hc1 := d_cross_of_lt h1
  have hc2 := d_cross_of_lt h2
  apply d_lt_of_cross
  have hsum : (p1 + n2) + (p2 + n3) < (p2 + n1) + (p3 + n2) :=
    nat_lt_add_both_af hc1 (Nat.le_of_lt hc2)
  have hl : (p1 + n2) + (p2 + n3) = (p1 + n3) + (p2 + n2) := by
    rw [nat_add_four_swap p1 n2 p2 n3, Nat.add_comm n2 n3, ← nat_add_four_swap p1 n3 p2 n2]
  have hr : (p2 + n1) + (p3 + n2) = (p3 + n1) + (p2 + n2) := by
    rw [nat_add_four_swap p2 n1 p3 n2, Nat.add_comm p2 p3, ← nat_add_four_swap p3 n1 p2 n2]
  rw [hl, hr] at hsum
  have hle : ((p1 + n3) + 1) + (p2 + n2) ≤ (p3 + n1) + (p2 + n2) := by
    rw [Nat.succ_add]
    exact hsum
  exact nat_le_of_add_le_add_right_af hle

theorem zlt_irrefl (a : Int) : ¬ (a < a) := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  intro h
  exact Nat.lt_irrefl (p + n) (d_cross_of_lt h)

theorem zne_of_lt {a b : Int} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact zlt_irrefl b h

theorem zne_of_gt {a b : Int} (h : b < a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact zlt_irrefl b h

theorem zpos_of_nat_pos {a : Int} (h : 0 < a) : ∃ k : Nat, a = Int.ofNat (k + 1) := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D 0 0 < D p n at h
  have hc := d_cross_of_lt h
  rw [Nat.zero_add, Nat.add_zero] at hc
  have hsub : n + (p - n) = p := nat_add_sub_of_le_af (Nat.le_of_lt hc)
  cases hd : p - n with
  | zero =>
      rw [hd, Nat.add_zero] at hsub
      rw [hsub] at hc
      exact False.elim (Nat.lt_irrefl p hc)
  | succ k =>
      rw [hd] at hsub
      refine ⟨k, ?_⟩
      have hs := d_pos_shift (k + 1) n
      rw [hsub] at hs
      exact hs

theorem zmul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases zpos_of_nat_pos ha with ⟨k1, rfl⟩
  rcases zpos_of_nat_pos hb with ⟨k2, rfl⟩
  change D 0 0 < Int.ofNat ((k1 + 1) * (k2 + 1))
  rw [← d_pos ((k1 + 1) * (k2 + 1))]
  apply d_lt_of_cross
  rw [Nat.zero_add, Nat.add_zero, Nat.mul_succ, Nat.add_succ]
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem zmul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hdiff : 0 < b - a := by
    have h1 := zlt_add_right (-a) hab
    rw [zadd_neg_self] at h1
    exact h1
  have hprod : 0 < (b - a) * c := zmul_pos_of_pos hdiff hc
  rw [zsub_mul] at hprod
  have h2 := zlt_add_right (a * c) hprod
  rw [zzero_add, zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero] at h2
  exact h2

theorem zmul_lt_mul_of_pos_left {a b c : Int} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [zmul_comm c a, zmul_comm c b]
  exact zmul_lt_mul_of_pos_right hab hc

theorem zpos_add_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : b < a + b := by
    have t := zlt_add_right b ha
    rw [zzero_add] at t
    exact t
  exact zlt_trans hb h1

theorem zadd_le_add_both {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rcases int_eq_D d with ⟨p4, n4, rfl⟩
  have hc1 := d_cross_of_le h1
  have hc2 := d_cross_of_le h2
  rw [d_add, d_add]
  apply d_le_of_cross
  rw [nat_add_four_swap p1 p3 n2 n4, nat_add_four_swap p2 p4 n1 n3]
  exact nat_le_add_both_af hc1 hc2

theorem zmul_le_mul_of_pos_left {k a b : Int} (hk : 0 < k) (hab : a ≤ b) : k * a ≤ k * b := by
  rcases zpos_of_nat_pos hk with ⟨m, rfl⟩
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  have hc := d_cross_of_le hab
  rw [← d_pos (m + 1), d_mul, d_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  apply d_le_of_cross
  have h1 : (m + 1) * p1 + 0 + ((m + 1) * n2 + 0) = (m + 1) * (p1 + n2) := by
    rw [Nat.add_zero ((m + 1) * p1), Nat.add_zero ((m + 1) * n2), Nat.mul_add]
  have h2 : (m + 1) * p2 + 0 + ((m + 1) * n1 + 0) = (m + 1) * (p2 + n1) := by
    rw [Nat.add_zero ((m + 1) * p2), Nat.add_zero ((m + 1) * n1), Nat.mul_add]
  rw [h1, h2]
  exact Nat.mul_le_mul_left (m + 1) hc

theorem zpos_of_succ (m : Nat) : (0 : Int) < Int.ofNat (m + 1) := by
  change Int.ofNat 0 < Int.ofNat (m + 1)
  rw [← d_pos 0, ← d_pos (m + 1)]
  apply d_lt_of_cross
  rw [Nat.zero_add, Nat.add_zero]
  exact Nat.succ_le_succ (Nat.zero_le m)

theorem zlt_to_succ_le {a b : Int} (h : a < b) : a + 1 ≤ b := h

theorem zsq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k => exact Int.NonNeg.mk (k * k)
  | negSucc k => exact Int.NonNeg.mk ((k + 1) * (k + 1))

theorem zmul_ne_zero_of_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  cases a with
  | ofNat m =>
      cases m with
      | zero => exact False.elim (ha rfl)
      | succ m =>
          cases b with
          | ofNat n =>
              cases n with
              | zero => exact False.elim (hb rfl)
              | succ n =>
                  intro h
                  have hm : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
                  rw [Nat.mul_succ, Nat.add_succ] at hm
                  cases hm
          | negSucc n =>
              intro h
              change Int.negOfNat ((m + 1) * (n + 1)) = 0 at h
              rw [Nat.mul_succ, Nat.add_succ] at h
              cases h
  | negSucc m =>
      cases b with
      | ofNat n =>
          cases n with
          | zero => exact False.elim (hb rfl)
          | succ n =>
              intro h
              change Int.negOfNat ((m + 1) * (n + 1)) = 0 at h
              rw [Nat.mul_succ, Nat.add_succ] at h
              cases h
      | negSucc n =>
          intro h
          have hm : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
          rw [Nat.mul_succ, Nat.add_succ] at hm
          cases hm

theorem zmul_left_cancel_of_ne_zero {k a b : Int} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  have hs : k * (a - b) = 0 := by
    rw [zmul_sub]
    exact zsub_eq_zero_of_eq h
  have hd : a - b = 0 := by
    cases hcases : a - b with
    | ofNat m =>
        cases m with
        | zero => rfl
        | succ m =>
            have hne : a - b ≠ 0 := by
              rw [hcases]
              intro he
              cases he
            exact False.elim (zmul_ne_zero_of_ne_zero hk hne hs)
    | negSucc m =>
        have hne : a - b ≠ 0 := by
          rw [hcases]
          intro he
          cases he
        exact False.elim (zmul_ne_zero_of_ne_zero hk hne hs)
  exact zeq_of_sub_eq_zero hd

/-! ### Axiom-Free Reflective Multivariate Polynomial Ring Checker (`ZExpr`) -/

inductive ZExpr where
  | const (c : Int) : ZExpr
  | var (i : Nat) : ZExpr
  | add (a b : ZExpr) : ZExpr
  | sub (a b : ZExpr) : ZExpr
  | neg (a : ZExpr) : ZExpr
  | mul (a b : ZExpr) : ZExpr

def evalExpr (env : Nat → Int) : ZExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .neg a => -(evalExpr env a)
  | .mul a b => evalExpr env a * evalExpr env b

def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: rest => env i * evalMono env rest

def insertVar (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      match Nat.ble x y with
      | true => x :: y :: ys
      | false => y :: insertVar x ys

theorem evalMono_insertVar (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMono env (insertVar x ys) = env x * evalMono env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      unfold insertVar
      cases Nat.ble x y with
      | true => rfl
      | false =>
          change env y * evalMono env (insertVar x ys) = env x * (env y * evalMono env ys)
          rw [ih, ← zmul_assoc, zmul_comm (env y) (env x), zmul_assoc]

def mulMono : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (mulMono xs ys)

theorem evalMono_mulMono (env : Nat → Int) (xs ys : List Nat) :
    evalMono env (mulMono xs ys) = evalMono env xs * evalMono env ys := by
  induction xs with
  | nil =>
      unfold mulMono
      change evalMono env ys = 1 * evalMono env ys
      exact (zone_mul (evalMono env ys)).symm
  | cons x xs ih =>
      unfold mulMono
      change evalMono env (insertVar x (mulMono xs ys)) = (env x * evalMono env xs) * evalMono env ys
      rw [evalMono_insertVar, ih, zmul_assoc]

inductive MonoCmp where
  | lt : MonoCmp
  | eq : MonoCmp
  | gt : MonoCmp

def cmpNat (a b : Nat) : MonoCmp :=
  match Nat.beq a b with
  | true => .eq
  | false =>
      match Nat.ble a b with
      | true => .lt
      | false => .gt

theorem cmpNat_eq_sound {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  cases hb : Nat.beq a b with
  | true => exact nat_beq_true_eq_af hb
  | false =>
      rw [hb] at h
      cases hle : Nat.ble a b with
      | true =>
          rw [hle] at h
          cases h
      | false =>
          rw [hle] at h
          cases h

def cmpMono : List Nat → List Nat → MonoCmp
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match cmpNat x y with
      | .lt => .lt
      | .gt => .gt
      | .eq => cmpMono xs ys

theorem cmpMono_eq_sound {xs ys : List Nat} (h : cmpMono xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          unfold cmpMono at h
          cases hc : cmpNat x y with
          | lt =>
              rw [hc] at h
              cases h
          | gt =>
              rw [hc] at h
              cases h
          | eq =>
              rw [hc] at h
              have hxy : x = y := cmpNat_eq_sound hc
              have hrest : xs = ys := ih h
              rw [hxy, hrest]

def intIsZero : Int → Bool
  | Int.ofNat Nat.zero => true
  | Int.ofNat (Nat.succ _) => false
  | Int.negSucc _ => false

theorem intIsZero_sound {c : Int} (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | negSucc _ => cases h

def evalPoly (env : Nat → Int) : List (Int × List Nat) → Int
  | [] => 0
  | (c, m) :: rest => c * evalMono env m + evalPoly env rest

def insertTermNZ (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => [(c, m)]
  | (c2, m2) :: rest =>
      match cmpMono m m2 with
      | .lt => (c, m) :: (c2, m2) :: rest
      | .gt => (c2, m2) :: insertTermNZ c m rest
      | .eq =>
          match intIsZero (c + c2) with
          | true => rest
          | false => (c + c2, m2) :: rest

def insertTerm (c : Int) (m : List Nat) (p : List (Int × List Nat)) : List (Int × List Nat) :=
  match intIsZero c with
  | true => p
  | false => insertTermNZ c m p

theorem evalPoly_insertTermNZ (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPoly env (insertTermNZ c m p) = c * evalMono env m + evalPoly env p := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c2, m2⟩
      unfold insertTermNZ
      cases hcmp : cmpMono m m2 with
      | lt => rfl
      | gt =>
          change c2 * evalMono env m2 + evalPoly env (insertTermNZ c m rest) =
                 c * evalMono env m + (c2 * evalMono env m2 + evalPoly env rest)
          rw [ih, ← zadd_assoc, zadd_comm (c2 * evalMono env m2) (c * evalMono env m), zadd_assoc]
      | eq =>
          have hm : m = m2 := cmpMono_eq_sound hcmp
          cases hsz : intIsZero (c + c2) with
          | true =>
              have hs : c + c2 = 0 := intIsZero_sound hsz
              rw [hm]
              change evalPoly env rest =
                     c * evalMono env m2 + (c2 * evalMono env m2 + evalPoly env rest)
              rw [← zadd_assoc, ← zadd_mul, hs, zzero_mul, zzero_add]
          | false =>
              rw [hm]
              change (c + c2) * evalMono env m2 + evalPoly env rest =
                     c * evalMono env m2 + (c2 * evalMono env m2 + evalPoly env rest)
              rw [zadd_mul, zadd_assoc]

theorem evalPoly_insertTerm (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPoly env (insertTerm c m p) = c * evalMono env m + evalPoly env p := by
  unfold insertTerm
  cases hz : intIsZero c with
  | true =>
      have hc : c = 0 := intIsZero_sound hz
      rw [hc, zzero_mul, zzero_add]
  | false =>
      exact evalPoly_insertTermNZ env c m p

def addPoly (p1 p2 : List (Int × List Nat)) : List (Int × List Nat) :=
  match p1 with
  | [] => p2
  | (c, m) :: rest => insertTerm c m (addPoly rest p2)

theorem evalPoly_addPoly (env : Nat → Int) (p1 p2 : List (Int × List Nat)) :
    evalPoly env (addPoly p1 p2) = evalPoly env p1 + evalPoly env p2 := by
  induction p1 with
  | nil =>
      change evalPoly env p2 = 0 + evalPoly env p2
      exact (zzero_add (evalPoly env p2)).symm
  | cons hd rest ih =>
      rcases hd with ⟨c, m⟩
      change evalPoly env (insertTerm c m (addPoly rest p2)) =
             (c * evalMono env m + evalPoly env rest) + evalPoly env p2
      rw [evalPoly_insertTerm, ih, zadd_assoc]

def negPoly : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | (c, m) :: rest => (-c, m) :: negPoly rest

theorem evalPoly_negPoly (env : Nat → Int) (p : List (Int × List Nat)) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c, m⟩
      change (-c) * evalMono env m + evalPoly env (negPoly rest) =
             -(c * evalMono env m + evalPoly env rest)
      rw [ih, zneg_mul, zneg_add]

def mulTermPoly (c : Int) (m : List Nat) (p : List (Int × List Nat)) : List (Int × List Nat) :=
  match p with
  | [] => []
  | (c2, m2) :: rest => insertTerm (c * c2) (mulMono m m2) (mulTermPoly c m rest)

theorem evalPoly_mulTermPoly (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPoly env (mulTermPoly c m p) = (c * evalMono env m) * evalPoly env p := by
  induction p with
  | nil =>
      change 0 = (c * evalMono env m) * 0
      exact (zmul_zero (c * evalMono env m)).symm
  | cons hd rest ih =>
      rcases hd with ⟨c2, m2⟩
      change evalPoly env (insertTerm (c * c2) (mulMono m m2) (mulTermPoly c m rest)) =
             (c * evalMono env m) * (c2 * evalMono env m2 + evalPoly env rest)
      rw [evalPoly_insertTerm, ih, evalMono_mulMono, zmul_add]
      apply congrArg (· + (c * evalMono env m) * evalPoly env rest)
      rw [zmul_assoc, zmul_assoc, ← zmul_assoc c2 (evalMono env m) (evalMono env m2),
          zmul_comm c2 (evalMono env m), zmul_assoc (evalMono env m) c2 (evalMono env m2)]

def mulPoly (p1 p2 : List (Int × List Nat)) : List (Int × List Nat) :=
  match p1 with
  | [] => []
  | (c, m) :: rest => addPoly (mulTermPoly c m p2) (mulPoly rest p2)

theorem evalPoly_mulPoly (env : Nat → Int) (p1 p2 : List (Int × List Nat)) :
    evalPoly env (mulPoly p1 p2) = evalPoly env p1 * evalPoly env p2 := by
  induction p1 with
  | nil =>
      change 0 = 0 * evalPoly env p2
      exact (zzero_mul (evalPoly env p2)).symm
  | cons hd rest ih =>
      rcases hd with ⟨c, m⟩
      change evalPoly env (addPoly (mulTermPoly c m p2) (mulPoly rest p2)) =
             (c * evalMono env m + evalPoly env rest) * evalPoly env p2
      rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, zadd_mul]

def normExpr : ZExpr → List (Int × List Nat)
  | .const c => insertTerm c [] []
  | .var i => [(1, [i])]
  | .add a b => addPoly (normExpr a) (normExpr b)
  | .sub a b => addPoly (normExpr a) (negPoly (normExpr b))
  | .neg a => negPoly (normExpr a)
  | .mul a b => mulPoly (normExpr a) (normExpr b)

theorem evalExpr_eq_normExpr (env : Nat → Int) (e : ZExpr) :
    evalExpr env e = evalPoly env (normExpr e) := by
  induction e with
  | const c =>
      change c = evalPoly env (insertTerm c [] [])
      rw [evalPoly_insertTerm]
      change c = c * 1 + 0
      rw [zmul_one, zadd_zero]
  | var i =>
      change env i = 1 * (env i * 1) + 0
      rw [zmul_one, zone_mul, zadd_zero]
  | add a b iha ihb =>
      change evalExpr env a + evalExpr env b = evalPoly env (addPoly (normExpr a) (normExpr b))
      rw [evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
      change evalExpr env a - evalExpr env b = evalPoly env (addPoly (normExpr a) (negPoly (normExpr b)))
      rw [evalPoly_addPoly, evalPoly_negPoly, iha, ihb, zsub_eq_add_neg]
  | neg a iha =>
      change -(evalExpr env a) = evalPoly env (negPoly (normExpr a))
      rw [evalPoly_negPoly, iha]
  | mul a b iha ihb =>
      change evalExpr env a * evalExpr env b = evalPoly env (mulPoly (normExpr a) (normExpr b))
      rw [evalPoly_mulPoly, iha, ihb]

theorem zring_eq (env : Nat → Int) (e1 e2 : ZExpr) (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [evalExpr_eq_normExpr env e1, evalExpr_eq_normExpr env e2, h]

def env1 (x0 : Int) : Nat → Int
  | 0 => x0 | _ => 0

def env2 (x0 x1 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | _ => 0

def env3 (x0 x1 x2 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | _ => 0

def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => 0

def env5 (x0 x1 x2 x3 x4 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => 0

def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => 0

def env7 (x0 x1 x2 x3 x4 x5 x6 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => 0

def env8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => 0

def env9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | _ => 0

def v0 : ZExpr := .var 0
def v1 : ZExpr := .var 1
def v2 : ZExpr := .var 2
def v3 : ZExpr := .var 3
def v4 : ZExpr := .var 4
def v5 : ZExpr := .var 5
def v6 : ZExpr := .var 6
def v7 : ZExpr := .var 7
def v8 : ZExpr := .var 8
def zc (c : Int) : ZExpr := .const c
def za (a b : ZExpr) : ZExpr := .add a b
def zs (a b : ZExpr) : ZExpr := .sub a b
def zn (a : ZExpr) : ZExpr := .neg a
def zm (a b : ZExpr) : ZExpr := .mul a b

/-! ## Section 1 (O1): Breguet Tourbillon / Karussel — Cyclic Orbit Averaging & Resonance Obstructions -/

def rot180 (x y : Int) : Int × Int := (-x, -y)

def rot90 (x y : Int) : Int × Int := (-y, x)

def rot120 (u v : Int) : Int × Int := (-v, u - v)

def rot60 (u v : Int) : Int × Int := (u - v, u)

def eisensteinNorm (u v : Int) : Int := u * u - u * v + v * v

def tourb2Sum (f : Int → Int → Int) (x y : Int) : Int :=
  f x y + f (-x) (-y)

def tourb4Sum (f : Int → Int → Int) (x y : Int) : Int :=
  f x y + f (-y) x + f (-x) (-y) + f y (-x)

def tourb3Sum (f : Int → Int → Int) (u v : Int) : Int :=
  f u v + f (-v) (u - v) + f (v - u) (-u)

def tourb6Sum (f : Int → Int → Int) (u v : Int) : Int :=
  f u v + f (u - v) u + f (-v) (u - v) + f (-u) (-v) + f (v - u) (-u) + f v (v - u)

def tourbSO3Sum (f : Int → Int → Int → Int) (x y z : Int) : Int :=
  f x y z + f y z x + f z x y

def repeatSum : Nat → Int → Int
  | 0, _ => 0
  | k + 1, c => c + repeatSum k c

def rot180p (p : Int × Int) : Int × Int := (-p.1, -p.2)
def rot90p (p : Int × Int) : Int × Int := (-p.2, p.1)
def rot120p (p : Int × Int) : Int × Int := (-p.2, p.1 - p.2)
def rot60p (p : Int × Int) : Int × Int := (p.1 - p.2, p.1)

theorem rot180_order2 (x y : Int) :
    rot180p (rot180p (x, y)) = (x, y) := by
  unfold rot180p
  rw [zneg_neg, zneg_neg]

theorem rot90_order4 (x y : Int) :
    rot90p (rot90p (rot90p (rot90p (x, y)))) = (x, y) := by
  unfold rot90p
  rw [zneg_neg, zneg_neg]

theorem rot90_preserves_norm_sq (x y : Int) :
    (-y) * (-y) + x * x = x * x + y * y :=
  zring_eq (env2 x y) (za (zm (zn v1) (zn v1)) (zm v0 v0)) (za (zm v0 v0) (zm v1 v1)) rfl

theorem rot120_order3 (u v : Int) :
    rot120p (rot120p (rot120p (u, v))) = (u, v) := by
  unfold rot120p
  have h2 : -v - (u - v) = -u := zring_eq (env2 u v) (zs (zn v1) (zs v0 v1)) (zn v0) rfl
  have h3 : -(-u) = u := zneg_neg u
  have h4 : -(u - v) - (-u) = v := zring_eq (env2 u v) (zs (zn (zs v0 v1)) (zn v0)) v1 rfl
  rw [h2, h3, h4]

theorem rot120_preserves_eisenstein_norm (u v : Int) :
    eisensteinNorm (-v) (u - v) = eisensteinNorm u v := by
  unfold eisensteinNorm
  exact zring_eq (env2 u v)
    (za (zs (zm (zn v1) (zn v1)) (zm (zn v1) (zs v0 v1))) (zm (zs v0 v1) (zs v0 v1)))
    (za (zs (zm v0 v0) (zm v0 v1)) (zm v1 v1)) rfl

theorem rot60_order6 (u v : Int) :
    rot60p (rot60p (rot60p (rot60p (rot60p (rot60p (u, v)))))) = (u, v) := by
  unfold rot60p
  have h1 : (u - v) - u = -v := zring_eq (env2 u v) (zs (zs v0 v1) v0) (zn v1) rfl
  have h2 : -v - (u - v) = -u := zring_eq (env2 u v) (zs (zn v1) (zs v0 v1)) (zn v0) rfl
  have h3 : -u - (-v) = v - u := zring_eq (env2 u v) (zs (zn v0) (zn v1)) (zs v1 v0) rfl
  have h4 : (v - u) - (-u) = v := zring_eq (env2 u v) (zs (zs v1 v0) (zn v0)) v1 rfl
  have h5 : v - (v - u) = u := zring_eq (env2 u v) (zs v1 (zs v1 v0)) v0 rfl
  rw [h1, h2, h3, h4, h5]

theorem rot60_preserves_eisenstein_norm (u v : Int) :
    eisensteinNorm (u - v) u = eisensteinNorm u v := by
  unfold eisensteinNorm
  exact zring_eq (env2 u v)
    (za (zs (zm (zs v0 v1) (zs v0 v1)) (zm (zs v0 v1) v0)) (zm v0 v0))
    (za (zs (zm v0 v0) (zm v0 v1)) (zm v1 v1)) rfl

theorem tourb2_linear_dipole_cancel (a b x y : Int) :
    tourb2Sum (fun px py => a * px + b * py) x y = 0 := by
  unfold tourb2Sum
  exact zring_eq (env4 a b x y)
    (za (za (zm v0 v2) (zm v1 v3)) (za (zm v0 (zn v2)) (zm v1 (zn v3)))) (zc 0) rfl

theorem zneg_mul_neg (a b : Int) : (-a) * (-b) = a * b := by
  rw [zneg_mul, zmul_neg, zneg_neg]

theorem zneg_cube (x : Int) : (-x) * (-x) * (-x) = -(x * x * x) := by
  rw [zneg_mul_neg, zmul_neg]

theorem zneg_sq (x : Int) : (-x) * (-x) = x * x :=
  zneg_mul_neg x x

theorem zmul4_neg (c x y z : Int) : c * (-x) * (-y) * (-z) = -(c * x * y * z) := by
  rw [zmul_neg (c * (-x) * (-y)) z, zmul_neg (c * (-x)) y, zneg_mul, zmul_neg c x, zneg_neg, zneg_mul, zneg_mul]

theorem tourb2_cubic_k3_cancel (a b x y : Int) :
    tourb2Sum (fun px py => a * (px * px * px - 3 * px * py * py) + b * (3 * px * px * py - py * py * py)) x y = 0 := by
  unfold tourb2Sum
  have hodd : ∀ px py : Int,
      a * ((-px) * (-px) * (-px) - 3 * (-px) * (-py) * (-py)) +
      b * (3 * (-px) * (-px) * (-py) - (-py) * (-py) * (-py)) =
      -(a * (px * px * px - 3 * px * py * py) + b * (3 * px * px * py - py * py * py)) := by
    intro px py
    rw [zneg_cube px, zneg_cube py, zmul4_neg 3 px py py, zmul4_neg 3 px px py]
    exact zring_eq (env6 a b (px * px * px) (3 * px * py * py) (3 * px * px * py) (py * py * py))
      (za (zm v0 (zs (zn v2) (zn v3))) (zm v1 (zs (zn v4) (zn v5))))
      (zn (za (zm v0 (zs v2 v3)) (zm v1 (zs v4 v5)))) rfl
  change (a * (x * x * x - 3 * x * y * y) + b * (3 * x * x * y - y * y * y)) +
         (a * ((-x) * (-x) * (-x) - 3 * (-x) * (-y) * (-y)) + b * (3 * (-x) * (-x) * (-y) - (-y) * (-y) * (-y))) = 0
  rw [hodd x y, zadd_neg_self]

theorem tourb4_linear_dipole_cancel (a b x y : Int) :
    tourb4Sum (fun px py => a * px + b * py) x y = 0 := by
  unfold tourb4Sum
  exact zring_eq (env4 a b x y)
    (za (za (za (za (zm v0 v2) (zm v1 v3)) (za (zm v0 (zn v3)) (zm v1 v2)))
            (za (zm v0 (zn v2)) (zm v1 (zn v3))))
        (za (zm v0 v3) (zm v1 (zn v2))))
    (zc 0) rfl

theorem tourb4_quadrupole_k2_cancel (a b x y : Int) :
    tourb4Sum (fun px py => a * (px * px - py * py) + b * (2 * px * py)) x y = 0 := by
  unfold tourb4Sum
  have hpair : ∀ px py : Int,
      (a * (px * px - py * py) + b * (2 * px * py)) +
      (a * ((-py) * (-py) - px * px) + b * (2 * (-py) * px)) = 0 := fun px py =>
    zring_eq (env4 a b px py)
      (za (za (zm v0 (zs (zm v2 v2) (zm v3 v3))) (zm v1 (zm (zm (zc 2) v2) v3)))
          (za (zm v0 (zs (zm (zn v3) (zn v3)) (zm v2 v2))) (zm v1 (zm (zm (zc 2) (zn v3)) v2))))
      (zc 0) rfl
  have h1 := hpair x y
  have h2 := hpair (-x) (-y)
  rw [zneg_neg] at h2
  have hs : ∀ p1 p2 p3 p4 : Int, p1 + p2 = 0 → p3 + p4 = 0 → p1 + p2 + p3 + p4 = 0 := by
    intro p1 p2 p3 p4 e1 e2
    rw [e1, zzero_add, e2]
  exact hs _ _ _ _ h1 h2

theorem tourb4_octupole_k3_cancel (a b x y : Int) :
    tourb4Sum (fun px py => a * (px * px * px - 3 * px * py * py) + b * (3 * px * px * py - py * py * py)) x y = 0 := by
  unfold tourb4Sum
  have h1 : (a * (x * x * x - 3 * x * y * y) + b * (3 * x * x * y - y * y * y)) +
            (a * ((-x) * (-x) * (-x) - 3 * (-x) * (-y) * (-y)) + b * (3 * (-x) * (-x) * (-y) - (-y) * (-y) * (-y))) = 0 :=
    tourb2_cubic_k3_cancel a b x y
  have h2 : (a * ((-y) * (-y) * (-y) - 3 * (-y) * x * x) + b * (3 * (-y) * (-y) * x - x * x * x)) +
            (a * (y * y * y - 3 * y * (-x) * (-x)) + b * (3 * y * y * (-x) - (-x) * (-x) * (-x))) = 0 := by
    have t := tourb2_cubic_k3_cancel a b (-y) x
    unfold tourb2Sum at t
    rw [zneg_neg] at t
    exact t
  have hrearr : ∀ p1 p2 p3 p4 : Int, p1 + p3 = 0 → p2 + p4 = 0 → p1 + p2 + p3 + p4 = 0 := by
    intro p1 p2 p3 p4 e1 e2
    have hr : p1 + p2 + p3 + p4 = (p1 + p3) + (p2 + p4) :=
      zring_eq (env4 p1 p2 p3 p4) (za (za (za v0 v1) v2) v3) (za (za v0 v2) (za v1 v3)) rfl
    rw [hr, e1, e2, zadd_zero]
  exact hrearr _ _ _ _ h1 h2

theorem tourb3_eisenstein_dipole_cancel (a b u v : Int) :
    tourb3Sum (fun pu pv => a * pu + b * pv) u v = 0 := by
  unfold tourb3Sum
  exact zring_eq (env4 a b u v)
    (za (za (za (zm v0 v2) (zm v1 v3)) (za (zm v0 (zn v3)) (zm v1 (zs v2 v3))))
        (za (zm v0 (zs v3 v2)) (zm v1 (zn v2))))
    (zc 0) rfl

theorem tourb3_eisenstein_quadrupole_k2_cancel (a b u v : Int) :
    tourb3Sum (fun pu pv => a * (pu * pu - 2 * pu * pv) + b * (2 * pu * pv - pv * pv)) u v = 0 := by
  unfold tourb3Sum
  have ha : (u * u - 2 * u * v) + ((-v) * (-v) - 2 * (-v) * (u - v)) + ((v - u) * (v - u) - 2 * (v - u) * (-u)) = 0 :=
    zring_eq (env2 u v)
      (za (za (zs (zm v0 v0) (zm (zm (zc 2) v0) v1))
              (zs (zm (zn v1) (zn v1)) (zm (zm (zc 2) (zn v1)) (zs v0 v1))))
          (zs (zm (zs v1 v0) (zs v1 v0)) (zm (zm (zc 2) (zs v1 v0)) (zn v0))))
      (zc 0) rfl
  have hb : (2 * u * v - v * v) + (2 * (-v) * (u - v) - (u - v) * (u - v)) + (2 * (v - u) * (-u) - (-u) * (-u)) = 0 :=
    zring_eq (env2 u v)
      (za (za (zs (zm (zm (zc 2) v0) v1) (zm v1 v1))
              (zs (zm (zm (zc 2) (zn v1)) (zs v0 v1)) (zm (zs v0 v1) (zs v0 v1))))
          (zs (zm (zm (zc 2) (zs v1 v0)) (zn v0)) (zm (zn v0) (zn v0))))
      (zc 0) rfl
  have hlin : ∀ x1 y1 x2 y2 x3 y3 : Int,
      x1 + x2 + x3 = 0 → y1 + y2 + y3 = 0 →
      (a * x1 + b * y1) + (a * x2 + b * y2) + (a * x3 + b * y3) = 0 := by
    intro x1 y1 x2 y2 x3 y3 hx hy
    have hr : (a * x1 + b * y1) + (a * x2 + b * y2) + (a * x3 + b * y3) =
              a * (x1 + x2 + x3) + b * (y1 + y2 + y3) :=
      zring_eq (env8 a b x1 y1 x2 y2 x3 y3)
        (za (za (za (zm v0 v2) (zm v1 v3)) (za (zm v0 v4) (zm v1 v5))) (za (zm v0 v6) (zm v1 v7)))
        (za (zm v0 (za (za v2 v4) v6)) (zm v1 (za (za v3 v5) v7))) rfl
    rw [hr, hx, hy, zmul_zero, zmul_zero, zadd_zero]
  exact hlin _ _ _ _ _ _ ha hb

theorem tourb6_eisenstein_k1_cancel (a b u v : Int) :
    tourb6Sum (fun pu pv => a * pu + b * pv) u v = 0 := by
  unfold tourb6Sum
  have h1 := tourb3_eisenstein_dipole_cancel a b u v
  have h2 := tourb3_eisenstein_dipole_cancel a b (-u) (-v)
  unfold tourb3Sum at h1 h2
  have e1 : -(-v) = v := zneg_neg v
  have e2 : (-u) - (-v) = v - u := zring_eq (env2 u v) (zs (zn v0) (zn v1)) (zs v1 v0) rfl
  have e3 : (-v) - (-u) = u - v := zring_eq (env2 u v) (zs (zn v1) (zn v0)) (zs v0 v1) rfl
  have e4 : -(-u) = u := zneg_neg u
  rw [e1, e2, e3, e4] at h2
  have hrearr : ∀ p1 p2 p3 p4 p5 p6 : Int, p1 + p3 + p5 = 0 → p4 + p6 + p2 = 0 → p1 + p2 + p3 + p4 + p5 + p6 = 0 := by
    intro p1 p2 p3 p4 p5 p6 s1 s2
    have hr : p1 + p2 + p3 + p4 + p5 + p6 = (p1 + p3 + p5) + (p4 + p6 + p2) :=
      zring_eq (env6 p1 p2 p3 p4 p5 p6) (za (za (za (za (za v0 v1) v2) v3) v4) v5)
        (za (za (za v0 v2) v4) (za (za v3 v5) v1)) rfl
    rw [hr, s1, s2, zadd_zero]
  exact hrearr _ _ _ _ _ _ h1 h2

theorem tourb6_eisenstein_k2_cancel (a b u v : Int) :
    tourb6Sum (fun pu pv => a * (pu * pu - 2 * pu * pv) + b * (2 * pu * pv - pv * pv)) u v = 0 := by
  unfold tourb6Sum
  have h1 := tourb3_eisenstein_quadrupole_k2_cancel a b u v
  have h2 := tourb3_eisenstein_quadrupole_k2_cancel a b (-u) (-v)
  unfold tourb3Sum at h1 h2
  have e1 : -(-v) = v := zneg_neg v
  have e2 : (-u) - (-v) = v - u := zring_eq (env2 u v) (zs (zn v0) (zn v1)) (zs v1 v0) rfl
  have e3 : (-v) - (-u) = u - v := zring_eq (env2 u v) (zs (zn v1) (zn v0)) (zs v0 v1) rfl
  have e4 : -(-u) = u := zneg_neg u
  rw [e1, e2, e3, e4] at h2
  have hrearr : ∀ p1 p2 p3 p4 p5 p6 : Int, p1 + p3 + p5 = 0 → p4 + p6 + p2 = 0 → p1 + p2 + p3 + p4 + p5 + p6 = 0 := by
    intro p1 p2 p3 p4 p5 p6 s1 s2
    have hr : p1 + p2 + p3 + p4 + p5 + p6 = (p1 + p3 + p5) + (p4 + p6 + p2) :=
      zring_eq (env6 p1 p2 p3 p4 p5 p6) (za (za (za (za (za v0 v1) v2) v3) v4) v5)
        (za (za (za v0 v2) v4) (za (za v3 v5) v1)) rfl
    rw [hr, s1, s2, zadd_zero]
  exact hrearr _ _ _ _ _ _ h1 h2

theorem tourb6_eisenstein_k3_cancel (u v : Int) :
    tourb6Sum (fun pu pv => 2 * pu * pu * pu - 3 * pu * pu * pv - 3 * pu * pv * pv + 2 * pv * pv * pv) u v = 0 := by
  unfold tourb6Sum
  have hodd : ∀ pu pv : Int,
      (2 * pu * pu * pu - 3 * pu * pu * pv - 3 * pu * pv * pv + 2 * pv * pv * pv) +
      (2 * (-pu) * (-pu) * (-pu) - 3 * (-pu) * (-pu) * (-pv) - 3 * (-pu) * (-pv) * (-pv) + 2 * (-pv) * (-pv) * (-pv)) = 0 := by
    intro pu pv
    rw [zmul4_neg 2 pu pu pu, zmul4_neg 3 pu pu pv, zmul4_neg 3 pu pv pv, zmul4_neg 2 pv pv pv]
    exact zring_eq (env4 (2 * pu * pu * pu) (3 * pu * pu * pv) (3 * pu * pv * pv) (2 * pv * pv * pv))
      (za (za (zs (zs v0 v1) v2) v3) (za (zs (zs (zn v0) (zn v1)) (zn v2)) (zn v3))) (zc 0) rfl
  have p14 := hodd u v
  have p25 := hodd (u - v) u
  have p36 := hodd (-v) (u - v)
  have en1 : -(u - v) = v - u := zring_eq (env2 u v) (zn (zs v0 v1)) (zs v1 v0) rfl
  have en2 : -(-v) = v := zneg_neg v
  rw [en1] at p25
  rw [en2, en1] at p36
  have hrearr : ∀ a1 a2 a3 a4 a5 a6 : Int, a1 + a4 = 0 → a2 + a5 = 0 → a3 + a6 = 0 → a1 + a2 + a3 + a4 + a5 + a6 = 0 := by
    intro a1 a2 a3 a4 a5 a6 e1 e2 e3
    have hr : a1 + a2 + a3 + a4 + a5 + a6 = (a1 + a4) + (a2 + a5) + (a3 + a6) :=
      zring_eq (env6 a1 a2 a3 a4 a5 a6) (za (za (za (za (za v0 v1) v2) v3) v4) v5)
        (za (za (za v0 v3) (za v1 v4)) (za v2 v5)) rfl
    rw [hr, e1, e2, e3, zadd_zero, zadd_zero]
  exact hrearr _ _ _ _ _ _ p14 p25 p36

theorem tourb_so3_traceless_diag_cancel (d1 d2 d3 x y z : Int) (htr : d1 + d2 + d3 = 0) :
    tourbSO3Sum (fun px py pz => d1 * (px * px) + d2 * (py * py) + d3 * (pz * pz)) x y z = 0 := by
  unfold tourbSO3Sum
  have hid :
      (d1 * (x * x) + d2 * (y * y) + d3 * (z * z)) +
      (d1 * (y * y) + d2 * (z * z) + d3 * (x * x)) +
      (d1 * (z * z) + d2 * (x * x) + d3 * (y * y)) =
      (d1 + d2 + d3) * (x * x + y * y + z * z) :=
    zring_eq (env6 d1 d2 d3 x y z)
      (za (za (za (za (zm v0 (zm v3 v3)) (zm v1 (zm v4 v4))) (zm v2 (zm v5 v5)))
              (za (za (zm v0 (zm v4 v4)) (zm v1 (zm v5 v5))) (zm v2 (zm v3 v3))))
          (za (za (zm v0 (zm v5 v5)) (zm v1 (zm v3 v3))) (zm v2 (zm v4 v4))))
      (zm (za (za v0 v1) v2) (za (za (zm v3 v3) (zm v4 v4)) (zm v5 v5))) rfl
  rw [hid, htr, zzero_mul]

theorem tourb_so3_octahedral_linear_cancel (a b c x y z : Int) :
    tourbSO3Sum (fun px py pz => a * px + b * py + c * pz) x y z +
    tourbSO3Sum (fun px py pz => a * px + b * py + c * pz) (-x) (-y) (-z) = 0 := by
  unfold tourbSO3Sum
  exact zring_eq (env6 a b c x y z)
    (za
      (za (za (za (za (zm v0 v3) (zm v1 v4)) (zm v2 v5))
              (za (za (zm v0 v4) (zm v1 v5)) (zm v2 v3)))
          (za (za (zm v0 v5) (zm v1 v3)) (zm v2 v4)))
      (za (za (za (za (zm v0 (zn v3)) (zm v1 (zn v4))) (zm v2 (zn v5)))
              (za (za (zm v0 (zn v4)) (zm v1 (zn v5))) (zm v2 (zn v3))))
          (za (za (zm v0 (zn v5)) (zm v1 (zn v3))) (zm v2 (zn v4)))))
    (zc 0) rfl

theorem tourb4_dc_k0_obstruction (c x y : Int) (hc : c ≠ 0) :
    tourb4Sum (fun _ _ => c) x y ≠ 0 := by
  unfold tourb4Sum
  have h4 : c + c + c + c = 4 * c :=
    zring_eq (env1 c) (za (za (za v0 v0) v0) v0) (zm (zc 4) v0) rfl
  rw [h4]
  have h4ne : (4 : Int) ≠ 0 := by
    intro h
    cases h
  exact zmul_ne_zero_of_ne_zero h4ne hc

theorem tourb_general_dc_positive_obstruction (n : Nat) (c : Int) (hn : 0 < n) (hc : 0 < c) :
    0 < repeatSum n c := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ k =>
      induction k with
      | zero =>
          unfold repeatSum
          unfold repeatSum
          rw [zadd_zero]
          exact hc
      | succ m ih =>
          unfold repeatSum
          exact zpos_add_pos hc (ih (Nat.succ_le_succ (Nat.zero_le m)))

theorem tourb2_k2_resonance_obstruction (x y : Int) :
    tourb2Sum (fun px py => px * px - py * py) x y = 2 * (x * x - y * y) := by
  unfold tourb2Sum
  exact zring_eq (env2 x y)
    (za (zs (zm v0 v0) (zm v1 v1)) (zs (zm (zn v0) (zn v0)) (zm (zn v1) (zn v1))))
    (zm (zc 2) (zs (zm v0 v0) (zm v1 v1))) rfl

theorem tourb4_k4_resonance_obstruction (x y : Int) :
    tourb4Sum (fun px py => px * px * px * px - 6 * px * px * py * py + py * py * py * py) x y =
    4 * (x * x * x * x - 6 * x * x * y * y + y * y * y * y) := by
  unfold tourb4Sum
  have hrot : ∀ px py : Int,
      (-py) * (-py) * (-py) * (-py) - 6 * (-py) * (-py) * px * px + px * px * px * px =
      px * px * px * px - 6 * px * px * py * py + py * py * py * py := by
    intro px py
    have h4 : (-py) * (-py) * (-py) * (-py) = py * py * py * py := by
      rw [zneg_sq py, zmul_neg (py * py) py, zneg_mul, zmul_neg, zneg_neg]
    have h6 : 6 * (-py) * (-py) * px * px = 6 * py * py * px * px := by
      rw [zmul_neg 6 py, zneg_mul, zmul_neg, zneg_neg]
    rw [h4, h6]
    have h6c : 6 * py * py * px * px = 6 * px * px * py * py :=
      zring_eq (env2 px py)
        (zm (zm (zm (zm (zc 6) v1) v1) v0) v0)
        (zm (zm (zm (zm (zc 6) v0) v0) v1) v1) rfl
    rw [h6c]
    exact zring_eq (env3 (px * px * px * px) (6 * px * px * py * py) (py * py * py * py))
      (za (zs v2 v1) v0) (za (zs v0 v1) v2) rfl
  have r1 := hrot x y
  have r2 := hrot (-y) x
  have r3 := hrot (-x) (-y)
  rw [zneg_neg] at r3
  have e2 := r2.trans r1
  have e3 := r3.trans e2
  have hsum4 : ∀ a b c d : Int, b = a → c = a → d = a → a + b + c + d = 4 * a := by
    intro a b c d hb hc hd
    rw [hb, hc, hd]
    exact zring_eq (env1 a) (za (za (za v0 v0) v0) v0) (zm (zc 4) v0) rfl
  exact hsum4 _ _ _ _ r1 e2 e3

theorem tourb3_k3_resonance_obstruction (u v : Int) :
    tourb3Sum (fun pu pv => 2 * pu * pu * pu - 3 * pu * pu * pv - 3 * pu * pv * pv + 2 * pv * pv * pv) u v =
    3 * (2 * u * u * u - 3 * u * u * v - 3 * u * v * v + 2 * v * v * v) := by
  unfold tourb3Sum
  have hrot : ∀ pu pv : Int,
      2 * (-pv) * (-pv) * (-pv) - 3 * (-pv) * (-pv) * (pu - pv) -
      3 * (-pv) * (pu - pv) * (pu - pv) + 2 * (pu - pv) * (pu - pv) * (pu - pv) =
      2 * pu * pu * pu - 3 * pu * pu * pv - 3 * pu * pv * pv + 2 * pv * pv * pv := fun pu pv =>
    zring_eq (env2 pu pv)
      (za (zs (zs (zm (zm (zm (zc 2) (zn v1)) (zn v1)) (zn v1))
                  (zm (zm (zm (zc 3) (zn v1)) (zn v1)) (zs v0 v1)))
              (zm (zm (zm (zc 3) (zn v1)) (zs v0 v1)) (zs v0 v1)))
          (zm (zm (zm (zc 2) (zs v0 v1)) (zs v0 v1)) (zs v0 v1)))
      (za (zs (zs (zm (zm (zm (zc 2) v0) v0) v0) (zm (zm (zm (zc 3) v0) v0) v1))
              (zm (zm (zm (zc 3) v0) v1) v1))
          (zm (zm (zm (zc 2) v1) v1) v1)) rfl
  have r1 := hrot u v
  have r2 := hrot (-v) (u - v)
  have en1 : -(u - v) = v - u := zring_eq (env2 u v) (zn (zs v0 v1)) (zs v1 v0) rfl
  have en2 : -v - (u - v) = -u := zring_eq (env2 u v) (zs (zn v1) (zs v0 v1)) (zn v0) rfl
  rw [en1, en2] at r2
  have hsum3 : ∀ a b c : Int, b = a → c = a → a + b + c = 3 * a := by
    intro a b c hb hc
    rw [hb, hc]
    exact zring_eq (env1 a) (za (za v0 v0) v0) (zm (zc 3) v0) rfl
  exact hsum3 _ _ _ r1 (r2.trans r1)

theorem tourb_resonance_witnesses_nonzero :
    tourb2Sum (fun px py => px * px - py * py) 1 0 = 2 ∧
    tourb4Sum (fun px py => px * px * px * px - 6 * px * px * py * py + py * py * py * py) 1 0 = 4 ∧
    tourb3Sum (fun pu pv => 2 * pu * pu * pu - 3 * pu * pu * pv - 3 * pu * pv * pv + 2 * pv * pv * pv) 1 0 = 6 := by
  decide

/-! ## Section 2 (O2): Brocot (1860) Stern-Brocot Mediant & Unimodular `SL(2,Z)` Gear Trains -/

def brocotDet (a b c d : Int) : Int := b * c - a * d

structure BrocotState where
  a : Int
  b : Int
  c : Int
  d : Int

def brocotLeft (s : BrocotState) : BrocotState :=
  ⟨s.a, s.b, s.a + s.c, s.b + s.d⟩

def brocotRight (s : BrocotState) : BrocotState :=
  ⟨s.a + s.c, s.b + s.d, s.c, s.d⟩

def brocotWalk (s : BrocotState) : List Bool → BrocotState
  | [] => s
  | false :: rest => brocotWalk (brocotLeft s) rest
  | true :: rest => brocotWalk (brocotRight s) rest

structure Mat2 where
  m11 : Int
  m12 : Int
  m21 : Int
  m22 : Int

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21, A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21, A.m21 * B.m12 + A.m22 * B.m22⟩

def mat2Det (A : Mat2) : Int := A.m11 * A.m22 - A.m12 * A.m21

def mat2Trans (A : Mat2) : Mat2 := ⟨A.m11, A.m21, A.m12, A.m22⟩

def matI : Mat2 := ⟨1, 0, 0, 1⟩
def matL : Mat2 := ⟨1, 0, 1, 1⟩
def matR : Mat2 := ⟨1, 1, 0, 1⟩

def matWord : List Bool → Mat2
  | [] => matI
  | false :: rest => mat2Mul matL (matWord rest)
  | true :: rest => mat2Mul matR (matWord rest)

def DividesZ (g x : Int) : Prop := ∃ k : Int, x = g * k

theorem brocot_mediant_strict_left (a b c d : Int) (h : a * d < b * c) :
    a * (b + d) < (a + c) * b := by
  have h1 := zlt_add_right (a * b) h
  have hl : a * d + a * b = a * (b + d) :=
    zring_eq (env4 a b c d) (za (zm v0 v3) (zm v0 v1)) (zm v0 (za v1 v3)) rfl
  have hr : b * c + a * b = (a + c) * b :=
    zring_eq (env4 a b c d) (za (zm v1 v2) (zm v0 v1)) (zm (za v0 v2) v1) rfl
  rw [hl, hr] at h1
  exact h1

theorem brocot_mediant_strict_right (a b c d : Int) (h : a * d < b * c) :
    (a + c) * d < c * (b + d) := by
  have h1 := zlt_add_right (c * d) h
  have hl : a * d + c * d = (a + c) * d :=
    zring_eq (env4 a b c d) (za (zm v0 v3) (zm v2 v3)) (zm (za v0 v2) v3) rfl
  have hr : b * c + c * d = c * (b + d) :=
    zring_eq (env4 a b c d) (za (zm v1 v2) (zm v2 v3)) (zm v2 (za v1 v3)) rfl
  rw [hl, hr] at h1
  exact h1

theorem brocot_left_preserves_det (a b c d : Int) :
    brocotDet a b (a + c) (b + d) = brocotDet a b c d := by
  unfold brocotDet
  exact zring_eq (env4 a b c d)
    (zs (zm v1 (za v0 v2)) (zm v0 (za v1 v3))) (zs (zm v1 v2) (zm v0 v3)) rfl

theorem brocot_right_preserves_det (a b c d : Int) :
    brocotDet (a + c) (b + d) c d = brocotDet a b c d := by
  unfold brocotDet
  exact zring_eq (env4 a b c d)
    (zs (zm (za v1 v3) v2) (zm (za v0 v2) v3)) (zs (zm v1 v2) (zm v0 v3)) rfl

theorem brocot_walk_preserves_det (s : BrocotState) (path : List Bool) :
    brocotDet (brocotWalk s path).a (brocotWalk s path).b
              (brocotWalk s path).c (brocotWalk s path).d =
    brocotDet s.a s.b s.c s.d := by
  induction path generalizing s with
  | nil => rfl
  | cons dir rest ih =>
      cases dir with
      | false =>
          unfold brocotWalk
          rw [ih (brocotLeft s)]
          exact brocot_left_preserves_det s.a s.b s.c s.d
      | true =>
          unfold brocotWalk
          rw [ih (brocotRight s)]
          exact brocot_right_preserves_det s.a s.b s.c s.d

theorem brocot_root_det_one : brocotDet 0 1 1 0 = 1 := rfl

theorem brocot_walk_from_root_det_one (path : List Bool) :
    brocotDet (brocotWalk ⟨0, 1, 1, 0⟩ path).a (brocotWalk ⟨0, 1, 1, 0⟩ path).b
              (brocotWalk ⟨0, 1, 1, 0⟩ path).c (brocotWalk ⟨0, 1, 1, 0⟩ path).d = 1 :=
  brocot_walk_preserves_det ⟨0, 1, 1, 0⟩ path

theorem brocot_left_preserves_pos_denoms (s : BrocotState) (hb : 0 < s.b) (hd : 0 < s.d) :
    0 < (brocotLeft s).b ∧ 0 < (brocotLeft s).d :=
  ⟨hb, zpos_add_pos hb hd⟩

theorem brocot_right_preserves_pos_denoms (s : BrocotState) (hb : 0 < s.b) (hd : 0 < s.d) :
    0 < (brocotRight s).b ∧ 0 < (brocotRight s).d :=
  ⟨zpos_add_pos hb hd, hd⟩

theorem brocot_walk_preserves_pos_denoms (s : BrocotState) (path : List Bool)
    (hb : 0 < s.b) (hd : 0 < s.d) :
    0 < (brocotWalk s path).b ∧ 0 < (brocotWalk s path).d := by
  induction path generalizing s with
  | nil => exact ⟨hb, hd⟩
  | cons dir rest ih =>
      cases dir with
      | false => exact ih (brocotLeft s) hb (zpos_add_pos hb hd)
      | true => exact ih (brocotRight s) (zpos_add_pos hb hd) hd

theorem brocot_unimodular_left_coprime (a b c d g : Int)
    (hdet : brocotDet a b c d = 1) (ha : DividesZ g a) (hb : DividesZ g b) : DividesZ g 1 := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  refine ⟨kb * c - ka * d, ?_⟩
  unfold brocotDet at hdet
  rw [← hdet]
  exact zring_eq (env5 g ka kb c d)
    (zs (zm (zm v0 v2) v3) (zm (zm v0 v1) v4))
    (zm v0 (zs (zm v2 v3) (zm v1 v4))) rfl

theorem brocot_unimodular_right_coprime (a b c d g : Int)
    (hdet : brocotDet a b c d = 1) (hc : DividesZ g c) (hd : DividesZ g d) : DividesZ g 1 := by
  rcases hc with ⟨kc, rfl⟩
  rcases hd with ⟨kd, rfl⟩
  refine ⟨b * kc - a * kd, ?_⟩
  unfold brocotDet at hdet
  rw [← hdet]
  exact zring_eq (env5 g kc kd a b)
    (zs (zm v4 (zm v0 v1)) (zm v3 (zm v0 v2)))
    (zm v0 (zs (zm v4 v1) (zm v3 v2))) rfl

theorem brocot_unimodular_mediant_irreducible (a b c d g : Int)
    (hdet : brocotDet a b c d = 1)
    (hnum : DividesZ g (a + c)) (hden : DividesZ g (b + d)) : DividesZ g 1 := by
  have hdet2 : brocotDet (a + c) (b + d) c d = 1 := by
    rw [brocot_right_preserves_det, hdet]
  exact brocot_unimodular_left_coprime (a + c) (b + d) c d g hdet2 hnum hden

theorem mat2_det_mul (A B : Mat2) : mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  unfold mat2Det mat2Mul
  exact zring_eq (env8 A.m11 A.m12 A.m21 A.m22 B.m11 B.m12 B.m21 B.m22)
    (zs (zm (za (zm v0 v4) (zm v1 v6)) (za (zm v2 v5) (zm v3 v7)))
        (zm (za (zm v0 v5) (zm v1 v7)) (za (zm v2 v4) (zm v3 v6))))
    (zm (zs (zm v0 v3) (zm v1 v2)) (zs (zm v4 v7) (zm v5 v6))) rfl

theorem brocot_matL_det_one : mat2Det matL = 1 := rfl

theorem brocot_matR_det_one : mat2Det matR = 1 := rfl

theorem brocot_matWord_det_one (w : List Bool) : mat2Det (matWord w) = 1 := by
  induction w with
  | nil => rfl
  | cons dir rest ih =>
      cases dir with
      | false =>
          unfold matWord
          rw [mat2_det_mul, brocot_matL_det_one, ih]
          rfl
      | true =>
          unfold matWord
          rw [mat2_det_mul, brocot_matR_det_one, ih]
          rfl

theorem brocot_best_approx_denom_lower_bound (a b c d p q : Int)
    (hdet : brocotDet a b c d = 1) (hb : 0 < b) (hd : 0 < d)
    (hl : a * q < p * b) (hr : p * d < c * q) : b + d ≤ q := by
  have h1 : 1 ≤ p * b - a * q := by
    have t := zlt_add_right (-(a * q)) hl
    rw [zadd_neg_self] at t
    have h01 : (0 : Int) + 1 = 1 := rfl
    have t2 := zlt_to_succ_le t
    rw [h01] at t2
    exact t2
  have h2 : 1 ≤ c * q - p * d := by
    have t := zlt_add_right (-(p * d)) hr
    rw [zadd_neg_self] at t
    have h01 : (0 : Int) + 1 = 1 := rfl
    have t2 := zlt_to_succ_le t
    rw [h01] at t2
    exact t2
  have hq : q = d * (p * b - a * q) + b * (c * q - p * d) := by
    have hid : q * brocotDet a b c d = d * (p * b - a * q) + b * (c * q - p * d) := by
      unfold brocotDet
      exact zring_eq (env6 a b c d p q)
        (zm v5 (zs (zm v1 v2) (zm v0 v3)))
        (za (zm v3 (zs (zm v4 v1) (zm v0 v5))) (zm v1 (zs (zm v2 v5) (zm v4 v3)))) rfl
    rw [hdet, zmul_one] at hid
    exact hid
  have hd_ge : d ≤ d * (p * b - a * q) := by
    have t := zmul_le_mul_of_pos_left hd h1
    rw [zmul_one] at t
    exact t
  have hb_ge : b ≤ b * (c * q - p * d) := by
    have t := zmul_le_mul_of_pos_left hb h2
    rw [zmul_one] at t
    exact t
  rw [hq, zadd_comm b d]
  exact zadd_le_add_both hd_ge hb_ge

theorem gear_train_cascade_mul_exact (n1 d1 n2 d2 n3 d3 : Int) :
    ((n1 * n2) * n3) * (d1 * (d2 * d3)) = (n1 * (n2 * n3)) * ((d1 * d2) * d3) :=
  zring_eq (env6 n1 d1 n2 d2 n3 d3)
    (zm (zm (zm v0 v2) v4) (zm v1 (zm v3 v5)))
    (zm (zm v0 (zm v2 v4)) (zm (zm v1 v3) v5)) rfl

theorem gear_train_inverse_cancel (n d : Int) : (n * d) - (d * n) = 0 :=
  zring_eq (env2 n d) (zs (zm v0 v1) (zm v1 v0)) (zc 0) rfl

theorem brocot_cayley_pythagorean_unit (p q : Int) :
    (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q) =
    (q * q + p * p) * (q * q + p * p) :=
  zring_eq (env2 p q)
    (za (zm (zs (zm v1 v1) (zm v0 v0)) (zs (zm v1 v1) (zm v0 v0)))
        (zm (zm (zm (zc 2) v0) v1) (zm (zm (zc 2) v0) v1)))
    (zm (za (zm v1 v1) (zm v0 v0)) (za (zm v1 v1) (zm v0 v0))) rfl

theorem biruni_and_zu_chongzhi_unimodular_witnesses :
    brocotDet 355 113 22 7 = 1 ∧
    brocotDet 29 1 59 2 = 1 ∧
    brocotDet 235 19 99 8 = 1 ∧
    48 * 1 = 24 * 2 := by
  decide

theorem nat_mul3_ne_mul3_add1 (k q : Nat) : 3 * k ≠ 3 * q + 1 := by
  induction k generalizing q with
  | zero =>
      intro h
      cases h
  | succ k' ih =>
      cases q with
      | zero =>
          intro h
          rw [Nat.mul_succ, Nat.mul_zero, Nat.zero_add] at h
          have h1 : 3 * k' + 2 + 1 = 0 + 1 := h
          have h2 : 3 * k' + 2 = 0 := Nat.succ.inj h1
          cases h2
      | succ q' =>
          intro h
          rw [Nat.mul_succ, Nat.mul_succ] at h
          have h1 : 3 * k' + 3 = (3 * q' + 1) + 3 := by
            rw [Nat.add_assoc (3 * q') 3 1, Nat.add_comm 3 1, ← Nat.add_assoc (3 * q') 1 3] at h
            exact h
          exact ih q' (nat_add_right_cancel_af h1)

theorem nat_mul3_ne_mul3_add2 (k q : Nat) : 3 * k ≠ 3 * q + 2 := by
  induction k generalizing q with
  | zero =>
      intro h
      cases h
  | succ k' ih =>
      cases q with
      | zero =>
          intro h
          rw [Nat.mul_succ, Nat.mul_zero, Nat.zero_add] at h
          have h1 : 3 * k' + 1 + 2 = 0 + 2 := h
          have h2 : 3 * k' + 1 = 0 := nat_add_right_cancel_af h1
          cases h2
      | succ q' =>
          intro h
          rw [Nat.mul_succ, Nat.mul_succ] at h
          have h1 : 3 * k' + 3 = (3 * q' + 2) + 3 := by
            rw [Nat.add_assoc (3 * q') 3 2, Nat.add_comm 3 2, ← Nat.add_assoc (3 * q') 2 3] at h
            exact h
          exact ih q' (nat_add_right_cancel_af h1)

theorem pow2_not_mul3_decomp (m : Nat) :
    (∃ q : Nat, 2 ^ m = 3 * q + 1) ∨ (∃ q : Nat, 2 ^ m = 3 * q + 2) := by
  induction m with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ k ih =>
      have hstep : 2 ^ (k + 1) = (2 ^ k) * 2 := rfl
      rw [hstep]
      cases ih with
      | inl h1 =>
          rcases h1 with ⟨q, hq⟩
          refine Or.inr ⟨2 * q, ?_⟩
          rw [hq, nat_add_mul_af, Nat.mul_comm (3 * q) 2, ← nat_mul_assoc_af,
              Nat.mul_comm 2 3, nat_mul_assoc_af]
      | inr h2 =>
          rcases h2 with ⟨q, hq⟩
          refine Or.inl ⟨2 * q + 1, ?_⟩
          rw [hq, nat_add_mul_af, Nat.mul_add, Nat.mul_one,
              Nat.mul_comm (3 * q) 2, ← nat_mul_assoc_af,
              Nat.mul_comm 2 3, nat_mul_assoc_af]

theorem brocot_dyadic_third_obstruction (k m : Nat) : 3 * k ≠ 2 ^ m := by
  intro heq
  cases pow2_not_mul3_decomp m with
  | inl h1 =>
      rcases h1 with ⟨q, hq⟩
      rw [hq] at heq
      exact nat_mul3_ne_mul3_add1 k q heq
  | inr h2 =>
      rcases h2 with ⟨q, hq⟩
      rw [hq] at heq
      exact nat_mul3_ne_mul3_add2 k q heq

/-! ## Section 3 (O3): Willis Epicyclic Differential & Multi-Wheel Modular CRT -/

def willisEq (ws wc wr rn rd : Int) : Prop :=
  rd * (ws - wc) = -(rn * (wr - wc))

def DividesN (d n : Nat) : Prop := ∃ k : Nat, n = d * k

def IsLcmN (m n L : Nat) : Prop :=
  DividesN m L ∧ DividesN n L ∧ ∀ t : Nat, DividesN m t → DividesN n t → DividesN L t

def BezoutCoprime (m n : Nat) : Prop :=
  ∃ x y : Int, x * Int.ofNat m + y * Int.ofNat n = 1

theorem willis_carrier_shift_invariance (ws wc wr rn rd delta : Int)
    (h : willisEq ws wc wr rn rd) :
    willisEq (ws + delta) (wc + delta) (wr + delta) rn rd := by
  unfold willisEq at h ⊢
  have hs : (ws + delta) - (wc + delta) = ws - wc :=
    zring_eq (env3 ws wc delta) (zs (za v0 v2) (za v1 v2)) (zs v0 v1) rfl
  have hr : (wr + delta) - (wc + delta) = wr - wc :=
    zring_eq (env3 wr wc delta) (zs (za v0 v2) (za v1 v2)) (zs v0 v1) rfl
  rw [hs, hr]
  exact h

theorem willis_scale_invariance (ws wc wr rn rd s : Int)
    (h : willisEq ws wc wr rn rd) :
    willisEq (s * ws) (s * wc) (s * wr) rn rd := by
  unfold willisEq at h ⊢
  have hl : rd * (s * ws - s * wc) = s * (rd * (ws - wc)) :=
    zring_eq (env4 ws wc rd s) (zm v2 (zs (zm v3 v0) (zm v3 v1))) (zm v3 (zm v2 (zs v0 v1))) rfl
  have hr : -(rn * (s * wr - s * wc)) = s * (-(rn * (wr - wc))) :=
    zring_eq (env4 wr wc rn s) (zn (zm v2 (zs (zm v3 v0) (zm v3 v1)))) (zm v3 (zn (zm v2 (zs v0 v1)))) rfl
  rw [hl, hr, h]

theorem willis_sign_reversal (ws wc wr rn rd : Int)
    (h : willisEq ws wc wr rn rd) :
    willisEq (-ws) (-wc) (-wr) rn rd := by
  have h1 := willis_scale_invariance ws wc wr rn rd (-1) h
  have e1 : (-1) * ws = -ws := zring_eq (env1 ws) (zm (zc (-1)) v0) (zn v0) rfl
  have e2 : (-1) * wc = -wc := zring_eq (env1 wc) (zm (zc (-1)) v0) (zn v0) rfl
  have e3 : (-1) * wr = -wr := zring_eq (env1 wr) (zm (zc (-1)) v0) (zn v0) rfl
  rw [e1, e2, e3] at h1
  exact h1

theorem willis_superposition_add (ws1 wc1 wr1 ws2 wc2 wr2 rn rd : Int)
    (h1 : willisEq ws1 wc1 wr1 rn rd) (h2 : willisEq ws2 wc2 wr2 rn rd) :
    willisEq (ws1 + ws2) (wc1 + wc2) (wr1 + wr2) rn rd := by
  unfold willisEq at h1 h2 ⊢
  have hl : rd * ((ws1 + ws2) - (wc1 + wc2)) = rd * (ws1 - wc1) + rd * (ws2 - wc2) :=
    zring_eq (env5 ws1 wc1 ws2 wc2 rd)
      (zm v4 (zs (za v0 v2) (za v1 v3))) (za (zm v4 (zs v0 v1)) (zm v4 (zs v2 v3))) rfl
  have hr : -(rn * ((wr1 + wr2) - (wc1 + wc2))) = -(rn * (wr1 - wc1)) + -(rn * (wr2 - wc2)) :=
    zring_eq (env5 wr1 wc1 wr2 wc2 rn)
      (zn (zm v4 (zs (za v0 v2) (za v1 v3)))) (za (zn (zm v4 (zs v0 v1))) (zn (zm v4 (zs v2 v3)))) rfl
  rw [hl, hr, h1, h2]

theorem willis_fixed_carrier (ws wr rn rd : Int) :
    willisEq ws 0 wr rn rd ↔ rd * ws = -(rn * wr) := by
  unfold willisEq
  rw [zsub_zero, zsub_zero]

theorem willis_locked_rigid_body (w rn rd : Int) : willisEq w w w rn rd := by
  unfold willisEq
  rw [zsub_self, zmul_zero, zmul_zero]
  rfl

theorem willis_fixed_ring_planetary_gain (ws wc rn rd : Int)
    (h : willisEq ws wc 0 rn rd) : rd * ws = (rd + rn) * wc := by
  unfold willisEq at h
  have h1 : rd * ws - (rd + rn) * wc = rd * (ws - wc) - -(rn * (0 - wc)) :=
    zring_eq (env4 ws wc rn rd)
      (zs (zm v3 v0) (zm (za v3 v2) v1))
      (zs (zm v3 (zs v0 v1)) (zn (zm v2 (zs (zc 0) v1)))) rfl
  rw [h, zsub_self] at h1
  exact zeq_of_sub_eq_zero h1

theorem willis_fixed_sun_planetary_gain (wc wr rn rd : Int)
    (h : willisEq 0 wc wr rn rd) : (rd + rn) * wc = rn * wr := by
  unfold willisEq at h
  have h1 : (rd + rn) * wc - rn * wr = -(rd * (0 - wc) - -(rn * (wr - wc))) :=
    zring_eq (env4 wc wr rn rd)
      (zs (zm (za v3 v2) v0) (zm v2 v1))
      (zn (zs (zm v3 (zs (zc 0) v0)) (zn (zm v2 (zs v1 v0))))) rfl
  rw [h, zsub_self] at h1
  exact zeq_of_sub_eq_zero h1

theorem willis_bevel_differential_midpoint (ws wc wr r : Int) (hr : r ≠ 0)
    (h : willisEq ws wc wr r r) : ws + wr = 2 * wc := by
  unfold willisEq at h
  have hmul : r * (ws + wr) = r * (2 * wc) := by
    have hd : r * (ws + wr) - r * (2 * wc) = r * (ws - wc) - -(r * (wr - wc)) :=
      zring_eq (env4 ws wc wr r)
        (zs (zm v3 (za v0 v2)) (zm v3 (zm (zc 2) v1)))
        (zs (zm v3 (zs v0 v1)) (zn (zm v3 (zs v2 v1)))) rfl
    rw [h, zsub_self] at hd
    exact zeq_of_sub_eq_zero hd
  exact zmul_left_cancel_of_ne_zero hr hmul

theorem willis_ratio_rescale_invariance (ws wc wr rn rd k : Int)
    (h : willisEq ws wc wr rn rd) :
    willisEq ws wc wr (k * rn) (k * rd) := by
  unfold willisEq at h ⊢
  have hl : (k * rd) * (ws - wc) = k * (rd * (ws - wc)) := zmul_assoc k rd (ws - wc)
  have hr : -((k * rn) * (wr - wc)) = k * (-(rn * (wr - wc))) :=
    zring_eq (env4 wr wc rn k) (zn (zm (zm v3 v2) (zs v0 v1))) (zm v3 (zn (zm v2 (zs v0 v1)))) rfl
  rw [hl, hr, h]

theorem tusi_couple_zero_transverse (r s : Int) : r * s + r * (-s) = 0 :=
  zring_eq (env2 r s) (za (zm v0 v1) (zm v0 (zn v1))) (zc 0) rfl

theorem tusi_couple_weierstrass_rectilinear (r t : Int) :
    (r * (1 - t * t) + r * (1 - t * t) = 2 * r * (1 - t * t)) ∧
    (r * (2 * t) + r * (-(2 * t)) = 0) := by
  constructor
  · exact zring_eq (env2 r t)
      (za (zm v0 (zs (zc 1) (zm v1 v1))) (zm v0 (zs (zc 1) (zm v1 v1))))
      (zm (zm (zc 2) v0) (zs (zc 1) (zm v1 v1))) rfl
  · exact zring_eq (env2 r t)
      (za (zm v0 (zm (zc 2) v1)) (zm v0 (zn (zm (zc 2) v1)))) (zc 0) rfl

theorem dividesN_trans {a b c : Nat} (h1 : DividesN a b) (h2 : DividesN b c) : DividesN a c := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k1 * k2, nat_mul_assoc_af a k1 k2⟩

theorem dividesN_antisymm {a b : Nat} (h1 : DividesN a b) (h2 : DividesN b a) : a = b := by
  rcases h1 with ⟨k1, hb⟩
  rcases h2 with ⟨k2, ha⟩
  cases a with
  | zero =>
      rw [Nat.zero_mul] at hb
      exact hb.symm
  | succ a' =>
      rw [hb, nat_mul_assoc_af] at ha
      cases k1 with
      | zero =>
          rw [Nat.zero_mul, Nat.mul_zero] at ha
          cases ha
      | succ k1' =>
          cases k1' with
          | zero =>
              rw [Nat.mul_one] at hb
              exact hb.symm
          | succ k1'' =>
              cases k2 with
              | zero =>
                  rw [Nat.mul_zero, Nat.mul_zero] at ha
                  cases ha
              | succ k2' =>
                  have hge : (a' + 1) * 2 ≤ (a' + 1) * ((k1'' + 2) * (k2' + 1)) := by
                    have h2le : 2 ≤ (k1'' + 2) * (k2' + 1) := by
                      rw [Nat.mul_succ]
                      exact Nat.le_trans (Nat.le_add_left 2 k1'') (Nat.le_add_left (k1'' + 2) _)
                    exact Nat.mul_le_mul_left (a' + 1) h2le
                  rw [← ha] at hge
                  have hlt : a' + 1 < (a' + 1) * 2 := by
                    rw [Nat.mul_succ, Nat.mul_one]
                    have hpos : 0 < a' + 1 := Nat.succ_le_succ (Nat.zero_le a')
                    have hadd := nat_lt_add_both_af hpos (Nat.le_refl (a' + 1))
                    rw [Nat.zero_add] at hadd
                    exact hadd
                  exact False.elim (Nat.lt_irrefl (a' + 1) (Nat.lt_of_lt_of_le hlt hge))

theorem wheel_lcm_common_multiple_iff (m n L t : Nat) (hlcm : IsLcmN m n L) :
    (DividesN m t ∧ DividesN n t) ↔ DividesN L t := by
  rcases hlcm with ⟨hm, hn, hmin⟩
  constructor
  · intro ⟨hmt, hnt⟩
    exact hmin t hmt hnt
  · intro hlt
    exact ⟨dividesN_trans hm hlt, dividesN_trans hn hlt⟩

theorem wheel_lcm_unique (m n L1 L2 : Nat) (h1 : IsLcmN m n L1) (h2 : IsLcmN m n L2) :
    L1 = L2 :=
  dividesN_antisymm (h1.2.2 L2 h2.1 h2.2.1) (h2.2.2 L1 h1.1 h1.2.1)

theorem wheel_bezout_coprime_divides_prod (m n t : Nat)
    (hcop : BezoutCoprime m n) (hm : DividesN m t) (hn : DividesN n t) :
    DividesN (m * n) t := by
  rcases hcop with ⟨x, y, hbez⟩
  rcases hm with ⟨k1, hk1⟩
  rcases hn with ⟨k2, hk2⟩
  have hzt : Int.ofNat t = Int.ofNat (m * n) * (x * Int.ofNat k2 + y * Int.ofNat k1) := by
    have h1 : Int.ofNat t = Int.ofNat t * (x * Int.ofNat m + y * Int.ofNat n) := by
      rw [hbez, zmul_one]
    have h2 : Int.ofNat t * (x * Int.ofNat m + y * Int.ofNat n) =
              x * Int.ofNat m * Int.ofNat t + y * Int.ofNat n * Int.ofNat t :=
      zring_eq (env5 (Int.ofNat t) x y (Int.ofNat m) (Int.ofNat n))
        (zm v0 (za (zm v1 v3) (zm v2 v4)))
        (za (zm (zm v1 v3) v0) (zm (zm v2 v4) v0)) rfl
    have hm_z : Int.ofNat t = Int.ofNat m * Int.ofNat k1 := by
      rw [hk1]
      rfl
    have hn_z : Int.ofNat t = Int.ofNat n * Int.ofNat k2 := by
      rw [hk2]
      rfl
    rw [h1, h2]
    have ht1 : x * Int.ofNat m * Int.ofNat t = x * Int.ofNat m * (Int.ofNat n * Int.ofNat k2) := by
      rw [hn_z]
    have ht2 : y * Int.ofNat n * Int.ofNat t = y * Int.ofNat n * (Int.ofNat m * Int.ofNat k1) := by
      rw [hm_z]
    rw [ht1, ht2]
    have hmn : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl
    rw [hmn]
    exact zring_eq (env6 x y (Int.ofNat m) (Int.ofNat n) (Int.ofNat k1) (Int.ofNat k2))
      (za (zm (zm v0 v2) (zm v3 v5)) (zm (zm v1 v3) (zm v2 v4)))
      (zm (zm v2 v3) (za (zm v0 v5) (zm v1 v4))) rfl
  cases hq : (x * Int.ofNat k2 + y * Int.ofNat k1) with
  | ofNat q =>
      rw [hq] at hzt
      exact ⟨q, Int.ofNat.inj hzt⟩
  | negSucc q =>
      rw [hq] at hzt
      cases hmn0 : m * n with
      | zero =>
          rw [hmn0] at hzt
          change Int.ofNat t = 0 * Int.negSucc q at hzt
          rw [zzero_mul] at hzt
          exact ⟨0, Int.ofNat.inj hzt⟩
      | succ p =>
          rw [hmn0] at hzt
          change Int.ofNat t = Int.negOfNat ((p + 1) * (q + 1)) at hzt
          rw [Nat.mul_succ, Nat.add_succ] at hzt
          cases hzt

theorem wheel_bezout_coprime_lcm_eq_prod (m n : Nat) (hcop : BezoutCoprime m n) :
    IsLcmN m n (m * n) :=
  ⟨⟨n, rfl⟩, ⟨m, Nat.mul_comm m n⟩, fun t hm hn => wheel_bezout_coprime_divides_prod m n t hcop hm hn⟩

theorem wheel_crt_injective_below_prod (m n t1 t2 : Nat)
    (hcop : BezoutCoprime m n) (hle : t1 ≤ t2) (ht2 : t2 < m * n)
    (hm : DividesN m (t2 - t1)) (hn : DividesN n (t2 - t1)) : t1 = t2 := by
  have hdiv : DividesN (m * n) (t2 - t1) := wheel_bezout_coprime_divides_prod m n (t2 - t1) hcop hm hn
  rcases hdiv with ⟨q, hq⟩
  cases q with
  | zero =>
      rw [Nat.mul_zero] at hq
      have hs := nat_add_sub_of_le_af hle
      rw [hq, Nat.add_zero] at hs
      exact hs
  | succ q' =>
      have hge : m * n ≤ t2 - t1 := by
        rw [hq, Nat.mul_succ]
        exact Nat.le_add_left (m * n) (m * n * q')
      have hsuble : t2 - t1 ≤ t2 := by
        have hs := nat_add_sub_of_le_af hle
        have hl : t2 - t1 ≤ t1 + (t2 - t1) := Nat.le_add_left (t2 - t1) t1
        rw [hs] at hl
        exact hl
      exact False.elim (Nat.lt_irrefl (m * n) (Nat.lt_of_le_of_lt (Nat.le_trans hge hsuble) ht2))

theorem wheel_three_stage_lcm_period (m n p L1 L2 t : Nat)
    (h1 : IsLcmN m n L1) (h2 : IsLcmN L1 p L2) :
    (DividesN m t ∧ DividesN n t ∧ DividesN p t) ↔ DividesN L2 t := by
  constructor
  · intro ⟨hm, hn, hp⟩
    exact h2.2.2 t (h1.2.2 t hm hn) hp
  · intro hl2
    have hl1 : DividesN L1 t := dividesN_trans h2.1 hl2
    exact ⟨dividesN_trans h1.1 hl1, dividesN_trans h1.2.1 hl1, dividesN_trans h2.2.1 hl2⟩

theorem wheel_horology_coprime_witnesses :
    BezoutCoprime 59 60 ∧ BezoutCoprime 19 24 ∧ BezoutCoprime 7 19 :=
  ⟨⟨-1, 1, rfl⟩, ⟨-5, 4, rfl⟩, ⟨11, -4, rfl⟩⟩

theorem wheel_noncoprime_period_collapse_obstruction (g a b : Nat)
    (hg : 1 < g) (ha : 0 < a) (hb : 0 < b) :
    DividesN (g * a) (g * a * b) ∧ DividesN (g * b) (g * a * b) ∧
    g * a * b < (g * a) * (g * b) := by
  refine ⟨⟨b, rfl⟩, ⟨a, ?_⟩, ?_⟩
  · rw [nat_mul_assoc_af, Nat.mul_comm a b, ← nat_mul_assoc_af]
  · have hpos : 0 < g * a * b := by
      have hg0 : 0 < g := Nat.lt_trans (Nat.succ_le_succ (Nat.zero_le 0)) hg
      have hga : 0 < g * a := by
        have := nat_mul_lt_mul_of_pos_right_af hg0 ha
        rw [Nat.zero_mul] at this
        exact this
      have := nat_mul_lt_mul_of_pos_right_af hga hb
      rw [Nat.zero_mul] at this
      exact this
    have hlt := nat_mul_lt_mul_of_pos_right_af hg hpos
    rw [Nat.one_mul] at hlt
    have heq : g * (g * a * b) = (g * a) * (g * b) := by
      rw [← nat_mul_assoc_af g (g * a) b, Nat.mul_comm g (g * a),
          nat_mul_assoc_af (g * a) g b]
    rw [heq] at hlt
    exact hlt

theorem wheel_maya_and_horology_collapse_witnesses :
    Nat.gcd 12 18 = 6 ∧ 36 < 12 * 18 ∧
    Nat.gcd 260 365 = 5 ∧ 18980 < 260 * 365 ∧
    18980 % 260 = 0 ∧ 18980 % 365 = 0 := by
  decide

/-! ## Section 4 (O4): Airy's Escapement Phase-Symmetry Theorem & Off-Phase Obstructions -/

def airyFirstOrderDrift (u dv : Int) : Int := -(u * dv)

def airyAmpSqDelta (v dv : Int) : Int := 2 * v * dv + dv * dv

def airyRotRe (u v dv : Int) : Int := u * u + v * (v + dv)

def airyRotIm (u _v dv : Int) : Int := u * dv

def zComplexMulRe (r1 i1 r2 i2 : Int) : Int := r1 * r2 - i1 * i2

def zComplexMulIm (r1 i1 r2 i2 : Int) : Int := r1 * i2 + i1 * r2

def airyPairNetRe (u1 v1 dv1 u2 v2 dv2 : Int) : Int :=
  zComplexMulRe (airyRotRe u1 v1 dv1) (airyRotIm u1 v1 dv1)
                (airyRotRe u2 v2 dv2) (airyRotIm u2 v2 dv2)

def airyPairNetIm (u1 v1 dv1 u2 v2 dv2 : Int) : Int :=
  zComplexMulIm (airyRotRe u1 v1 dv1) (airyRotIm u1 v1 dv1)
                (airyRotRe u2 v2 dv2) (airyRotIm u2 v2 dv2)

theorem airy_equilibrium_zero_first_order (dv : Int) :
    airyFirstOrderDrift 0 dv = 0 := by
  unfold airyFirstOrderDrift
  rw [zzero_mul]
  rfl

theorem airy_equilibrium_exact_zero_im (_v dv : Int) :
    airyRotIm 0 _v dv = 0 := by
  unfold airyRotIm
  exact zzero_mul dv

theorem airy_equilibrium_positive_re (v dv : Int) (hv : 0 < v) (hdv : 0 < dv) :
    0 < airyRotRe 0 v dv := by
  unfold airyRotRe
  rw [zzero_mul, zzero_add]
  exact zmul_pos_of_pos hv (zpos_add_pos hv hdv)

theorem airy_symmetric_pair_zero_first_order (u dv : Int) :
    airyFirstOrderDrift (-u) dv + airyFirstOrderDrift u dv = 0 := by
  unfold airyFirstOrderDrift
  exact zring_eq (env2 u dv) (za (zn (zm (zn v0) v1)) (zn (zm v0 v1))) (zc 0) rfl

theorem airy_symmetric_pair_conjugate_re (u v dv : Int) :
    airyRotRe (-u) v dv = airyRotRe u v dv := by
  unfold airyRotRe
  exact zring_eq (env3 u v dv)
    (za (zm (zn v0) (zn v0)) (zm v1 (za v1 v2)))
    (za (zm v0 v0) (zm v1 (za v1 v2))) rfl

theorem airy_symmetric_pair_conjugate_im (u v dv : Int) :
    airyRotIm (-u) v dv = -(airyRotIm u v dv) := by
  unfold airyRotIm
  exact zring_eq (env2 u dv) (zm (zn v0) v1) (zn (zm v0 v1)) rfl

theorem airy_symmetric_pair_exact_zero_net_im (u v dv : Int) :
    airyPairNetIm (-u) v dv u v dv = 0 := by
  unfold airyPairNetIm zComplexMulIm airyRotRe airyRotIm
  exact zring_eq (env3 u v dv)
    (za (zm (za (zm (zn v0) (zn v0)) (zm v1 (za v1 v2))) (zm v0 v2))
        (zm (zm (zn v0) v2) (za (zm v0 v0) (zm v1 (za v1 v2)))))
    (zc 0) rfl

theorem airy_symmetric_pair_exact_norm_sq_re (u v dv : Int) :
    airyPairNetRe (-u) v dv u v dv =
    airyRotRe u v dv * airyRotRe u v dv + airyRotIm u v dv * airyRotIm u v dv := by
  unfold airyPairNetRe zComplexMulRe airyRotRe airyRotIm
  exact zring_eq (env3 u v dv)
    (zs (zm (za (zm (zn v0) (zn v0)) (zm v1 (za v1 v2)))
            (za (zm v0 v0) (zm v1 (za v1 v2))))
        (zm (zm (zn v0) v2) (zm v0 v2)))
    (za (zm (za (zm v0 v0) (zm v1 (za v1 v2)))
            (za (zm v0 v0) (zm v1 (za v1 v2))))
        (zm (zm v0 v2) (zm v0 v2))) rfl

theorem airy_symmetric_pair_strictly_positive_re (u v dv : Int) (hu : 0 < u) (hdv : 0 < dv) :
    0 < airyPairNetRe (-u) v dv u v dv := by
  rw [airy_symmetric_pair_exact_norm_sq_re]
  have him_pos : 0 < airyRotIm u v dv := zmul_pos_of_pos hu hdv
  have him_sq : 0 < airyRotIm u v dv * airyRotIm u v dv := zmul_pos_of_pos him_pos him_pos
  have hre_nn : 0 ≤ airyRotRe u v dv * airyRotRe u v dv := zsq_nonneg (airyRotRe u v dv)
  have hsum := zadd_le_add_both hre_nn (zlt_to_succ_le him_sq)
  rw [zzero_add] at hsum
  exact hsum

theorem airy_symmetric_pair_positive_energy_replenishment (v dv : Int) (hv : 0 < v) (hdv : 0 < dv) :
    0 < airyAmpSqDelta v dv + airyAmpSqDelta v dv := by
  unfold airyAmpSqDelta
  have h2 : (0 : Int) < 2 := by decide
  have h1 : 0 < 2 * v * dv := zmul_pos_of_pos (zmul_pos_of_pos h2 hv) hdv
  have h3 : 0 < dv * dv := zmul_pos_of_pos hdv hdv
  have h4 : 0 < 2 * v * dv + dv * dv := zpos_add_pos h1 h3
  exact zpos_add_pos h4 h4

theorem airy_norm_product_identity (u v dv : Int) :
    airyRotRe u v dv * airyRotRe u v dv + airyRotIm u v dv * airyRotIm u v dv =
    (u * u + v * v) * (u * u + (v + dv) * (v + dv)) := by
  unfold airyRotRe airyRotIm
  exact zring_eq (env3 u v dv)
    (za (zm (za (zm v0 v0) (zm v1 (za v1 v2))) (za (zm v0 v0) (zm v1 (za v1 v2))))
        (zm (zm v0 v2) (zm v0 v2)))
    (zm (za (zm v0 v0) (zm v1 v1)) (za (zm v0 v0) (zm (za v1 v2) (za v1 v2)))) rfl

theorem airy_return_stroke_symmetry_cancel (u dv : Int) :
    airyFirstOrderDrift u dv + airyFirstOrderDrift u (-dv) = 0 := by
  unfold airyFirstOrderDrift
  exact zring_eq (env2 u dv) (za (zn (zm v0 v1)) (zn (zm v0 (zn v1)))) (zc 0) rfl

theorem airy_off_equilibrium_nonzero_drift (u dv : Int) (hu : u ≠ 0) (hdv : dv ≠ 0) :
    airyFirstOrderDrift u dv ≠ 0 := by
  unfold airyFirstOrderDrift
  intro h
  have hneg : -(-(u * dv)) = -(0 : Int) := congrArg (fun z => -z) h
  rw [zneg_neg] at hneg
  exact zmul_ne_zero_of_ne_zero hu hdv hneg

theorem airy_off_equilibrium_exact_im_nonzero (u v dv : Int) (hu : u ≠ 0) (hdv : dv ≠ 0) :
    airyRotIm u v dv ≠ 0 :=
  zmul_ne_zero_of_ne_zero hu hdv

theorem airy_early_impulse_advances_phase (u dv : Int) (hu : u < 0) (hdv : 0 < dv) :
    0 < airyFirstOrderDrift u dv := by
  unfold airyFirstOrderDrift
  have hnu : 0 < -u := by
    have t := zlt_add_right (-u) hu
    rw [zadd_neg_self, zzero_add] at t
    exact t
  have hrew : -(u * dv) = (-u) * dv := zring_eq (env2 u dv) (zn (zm v0 v1)) (zm (zn v0) v1) rfl
  rw [hrew]
  exact zmul_pos_of_pos hnu hdv

theorem airy_late_impulse_retards_phase (u dv : Int) (hu : 0 < u) (hdv : 0 < dv) :
    airyFirstOrderDrift u dv < 0 := by
  unfold airyFirstOrderDrift
  have hp : 0 < u * dv := zmul_pos_of_pos hu hdv
  have t := zlt_add_right (-(u * dv)) hp
  rw [zzero_add, zadd_neg_self] at t
  exact t

theorem airy_asymmetric_pair_mismatch_nonzero (u dv1 dv2 : Int) (hu : u ≠ 0) (hne : dv1 ≠ dv2) :
    airyFirstOrderDrift (-u) dv1 + airyFirstOrderDrift u dv2 ≠ 0 := by
  unfold airyFirstOrderDrift
  have hrew : -((-u) * dv1) + -(u * dv2) = u * (dv1 - dv2) :=
    zring_eq (env3 u dv1 dv2) (za (zn (zm (zn v0) v1)) (zn (zm v0 v2))) (zm v0 (zs v1 v2)) rfl
  rw [hrew]
  have hdne : dv1 - dv2 ≠ 0 := fun hz => hne (zeq_of_sub_eq_zero hz)
  exact zmul_ne_zero_of_ne_zero hu hdne

theorem airy_same_side_pair_negative_drift (u1 u2 dv : Int)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hdv : 0 < dv) :
    airyFirstOrderDrift u1 dv + airyFirstOrderDrift u2 dv < 0 := by
  have h1 : airyFirstOrderDrift u1 dv < 0 := airy_late_impulse_retards_phase u1 dv hu1 hdv
  have h2 : airyFirstOrderDrift u2 dv < 0 := airy_late_impulse_retards_phase u2 dv hu2 hdv
  have h3 := zlt_add_right (airyFirstOrderDrift u2 dv) h1
  rw [zzero_add] at h3
  exact zlt_trans h3 h2

theorem airy_concrete_asymmetric_vs_symmetric_witness :
    airyRotIm 3 4 1 = 3 ∧
    airyPairNetIm (-3) 4 1 3 4 1 = 0 ∧
    airyAmpSqDelta 4 1 + airyAmpSqDelta 4 1 = 18 := by
  decide

theorem airy_sphere_tangent_perp_energy_delta (u v dv wperp : Int) :
    (u * u + (v + dv) * (v + dv) + wperp * wperp) - (u * u + v * v + wperp * wperp) =
    airyAmpSqDelta v dv := by
  unfold airyAmpSqDelta
  exact zring_eq (env4 u v dv wperp)
    (zs (za (za (zm v0 v0) (zm (za v1 v2) (za v1 v2))) (zm v3 v3))
        (za (za (zm v0 v0) (zm v1 v1)) (zm v3 v3)))
    (za (zm (zm (zc 2) v1) v2) (zm v2 v2)) rfl

theorem airy_cayley_sphere_norm_preserve (x y z p q : Int) :
    ((q * q - p * p) * x - (2 * p * q) * y) * ((q * q - p * p) * x - (2 * p * q) * y) +
    ((2 * p * q) * x + (q * q - p * p) * y) * ((2 * p * q) * x + (q * q - p * p) * y) +
    ((q * q + p * p) * z) * ((q * q + p * p) * z) =
    ((q * q + p * p) * (q * q + p * p)) * (x * x + y * y + z * z) := by
  have hrot : ∀ c s : Int,
      (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) =
      (c * c + s * s) * (x * x + y * y) := fun c s =>
    zring_eq (env4 c s x y)
      (za (zm (zs (zm v0 v2) (zm v1 v3)) (zs (zm v0 v2) (zm v1 v3)))
          (zm (za (zm v1 v2) (zm v0 v3)) (za (zm v1 v2) (zm v0 v3))))
      (zm (za (zm v0 v0) (zm v1 v1)) (za (zm v2 v2) (zm v3 v3))) rfl
  rw [hrot (q * q - p * p) (2 * p * q), brocot_cayley_pythagorean_unit p q]
  exact zring_eq (env4 (q * q + p * p) x y z)
    (za (zm (zm v0 v0) (za (zm v1 v1) (zm v2 v2))) (zm (zm v0 v3) (zm v0 v3)))
    (zm (zm v0 v0) (za (za (zm v1 v1) (zm v2 v2)) (zm v3 v3))) rfl

theorem airy_general_odd_impulse_cancel (f : Int → Int) (hodd : ∀ u : Int, f (-u) = -(f u)) (u : Int) :
    f (-u) + f u = 0 := by
  rw [hodd u, zneg_add_self]

/-! ## Section 5 (O5): Fusee Inverse Equalization & Harrison Gridiron Nullspace + Quadratic MTE Obstruction -/

def gridironSpan2 (L1 L2 : Int) : Int := L1 - L2

def gridironLin2 (a1 a2 L1 L2 : Int) : Int := a1 * L1 - a2 * L2

def gridironQuad2 (b1 b2 L1 L2 : Int) : Int := b1 * L1 - b2 * L2

def gridironEval2 (a1 a2 b1 b2 L1 L2 T : Int) : Int :=
  gridironSpan2 L1 L2 + gridironLin2 a1 a2 L1 L2 * T + gridironQuad2 b1 b2 L1 L2 * (T * T)

def gridironMatDet (a1 a2 b1 b2 : Int) : Int := a2 * b1 - a1 * b2

def cramerL1 (a2 a3 b2 b3 : Int) : Int := a2 * b3 - a3 * b2
def cramerL2 (a1 a3 b1 b3 : Int) : Int := a3 * b1 - a1 * b3
def cramerL3 (a1 a2 b1 b2 : Int) : Int := a1 * b2 - a2 * b1

theorem fusee_constant_output_eq (r1 tau1 r2 tau2 C : Int)
    (h1 : r1 * tau1 = C) (h2 : r2 * tau2 = C) : r1 * tau1 = r2 * tau2 :=
  h1.trans h2.symm

theorem fusee_rational_equalization (rn1 rd1 tau1 rn2 rd2 tau2 C : Int)
    (h1 : rn1 * tau1 = C * rd1) (h2 : rn2 * tau2 = C * rd2) :
    (rn1 * tau1) * rd2 = (rn2 * tau2) * rd1 := by
  rw [h1, h2]
  exact zring_eq (env3 C rd1 rd2) (zm (zm v0 v1) v2) (zm (zm v0 v2) v1) rfl

theorem fusee_hyperbolic_taper_monotone (r1 r2 tau1 tau2 : Int)
    (hr1 : 0 < r1) (htau2 : 0 < tau2) (hdroop : tau2 < tau1)
    (heq : r1 * tau1 = r2 * tau2) : r1 < r2 := by
  have hmul : r1 * tau2 < r1 * tau1 := zmul_lt_mul_of_pos_left hdroop hr1
  rw [heq] at hmul
  have hdiff : 0 < (r2 - r1) * tau2 := by
    have t := zlt_add_right (-(r1 * tau2)) hmul
    rw [zadd_neg_self] at t
    have hrw : r2 * tau2 + -(r1 * tau2) = (r2 - r1) * tau2 :=
      zring_eq (env3 r1 r2 tau2) (za (zm v1 v2) (zn (zm v0 v2))) (zm (zs v1 v0) v2) rfl
    rw [hrw] at t
    exact t
  -- Since (r2 - r1) * tau2 > 0 and tau2 > 0, r2 - r1 > 0:
  rcases zpos_of_nat_pos htau2 with ⟨kt, hkt⟩
  rw [hkt] at hdiff
  cases hcase : r2 - r1 with
  | ofNat m =>
      cases m with
      | zero =>
          rw [hcase] at hdiff
          change 0 < 0 * Int.ofNat (kt + 1) at hdiff
          rw [zzero_mul] at hdiff
          exact False.elim (zlt_irrefl 0 hdiff)
      | succ m' =>
          have hpos : 0 < r2 - r1 := by
            rw [hcase]
            exact zpos_of_succ m'
          have t := zlt_add_right r1 hpos
          rw [zzero_add] at t
          have hrw : (r2 - r1) + r1 = r2 :=
            zring_eq (env2 r1 r2) (za (zs v1 v0) v0) v1 rfl
          rw [hrw] at t
          exact t
  | negSucc m =>
      rw [hcase] at hdiff
      change Int.NonNeg (Int.negOfNat ((m + 1) * (kt + 1)) - 1) at hdiff
      rw [negOfNat_eq_D] at hdiff
      have hsub : D 0 ((m + 1) * (kt + 1)) - D 1 0 = D 0 ((m + 1) * (kt + 1) + 1) := by
        rw [d_sub, Nat.zero_add]
      change Int.NonNeg (D 0 ((m + 1) * (kt + 1)) - D 1 0) at hdiff
      rw [hsub] at hdiff
      cases hdiff

theorem fusee_unequalized_constant_radius_obstruction (r0 tau1 tau2 : Int)
    (hr0 : 0 < r0) (hdroop : tau2 < tau1) : r0 * tau2 < r0 * tau1 :=
  zmul_lt_mul_of_pos_left hdroop hr0

theorem fusee_block_gain_flattening (s1 m1 s2 m2 C : Int)
    (h1 : s1 * m1 = C) (h2 : s2 * m2 = C) : s1 * m1 - s2 * m2 = 0 := by
  rw [h1, h2, zsub_self]

theorem gridiron_linear_nullspace_cancel (a1 a2 L1 L2 : Int)
    (hnull : a1 * L1 = a2 * L2) : gridironLin2 a1 a2 L1 L2 = 0 := by
  unfold gridironLin2
  exact zsub_eq_zero_of_eq hnull

theorem gridiron_eval_when_linear_canceled (a1 a2 b1 b2 L1 L2 T : Int)
    (hnull : a1 * L1 = a2 * L2) :
    gridironEval2 a1 a2 b1 b2 L1 L2 T =
    gridironSpan2 L1 L2 + gridironQuad2 b1 b2 L1 L2 * (T * T) := by
  unfold gridironEval2
  rw [gridiron_linear_nullspace_cancel a1 a2 L1 L2 hnull, zzero_mul, zadd_zero]

theorem gridiron_positive_span_of_alpha_gap (a1 a2 L1 L2 : Int)
    (ha1 : 0 < a1) (hgap : a1 < a2) (hL1 : 0 < L1) (hnull : a1 * L1 = a2 * L2) :
    0 < gridironSpan2 L1 L2 := by
  unfold gridironSpan2
  have ha2 : 0 < a2 := zlt_trans ha1 hgap
  have h1 : a1 * L1 < a2 * L1 := zmul_lt_mul_of_pos_right hgap hL1
  rw [hnull] at h1
  have hlt : L2 < L1 := by
    have hdiff : 0 < a2 * (L1 - L2) := by
      have t := zlt_add_right (-(a2 * L2)) h1
      rw [zadd_neg_self] at t
      have hrw : a2 * L1 + -(a2 * L2) = a2 * (L1 - L2) :=
        zring_eq (env3 a2 L1 L2) (za (zm v0 v1) (zn (zm v0 v2))) (zm v0 (zs v1 v2)) rfl
      rw [hrw] at t
      exact t
    rcases zpos_of_nat_pos ha2 with ⟨ka, hka⟩
    rw [hka] at hdiff
    cases hcase : L1 - L2 with
    | ofNat m =>
        cases m with
        | zero =>
            rw [hcase] at hdiff
            change 0 < Int.ofNat (ka + 1) * 0 at hdiff
            rw [zmul_zero] at hdiff
            exact False.elim (zlt_irrefl 0 hdiff)
        | succ m' =>
            have hpos : 0 < L1 - L2 := by
              rw [hcase]
              exact zpos_of_succ m'
            have t := zlt_add_right L2 hpos
            rw [zzero_add] at t
            have hrw : (L1 - L2) + L2 = L1 := zring_eq (env2 L1 L2) (za (zs v0 v1) v1) v0 rfl
            rw [hrw] at t
            exact t
    | negSucc m =>
        rw [hcase] at hdiff
        change Int.NonNeg (Int.negOfNat ((ka + 1) * (m + 1)) - 1) at hdiff
        rw [negOfNat_eq_D] at hdiff
        have hsub : D 0 ((ka + 1) * (m + 1)) - D 1 0 = D 0 ((ka + 1) * (m + 1) + 1) := by
          rw [d_sub, Nat.zero_add]
        change Int.NonNeg (D 0 ((ka + 1) * (m + 1)) - D 1 0) at hdiff
        rw [hsub] at hdiff
        cases hdiff
  have t := zlt_add_right (-L2) hlt
  rw [zadd_neg_self] at t
  exact t

theorem gridiron_canonical_nullspace_lin_zero (a1 a2 k : Int) :
    gridironLin2 a1 a2 (a2 * k) (a1 * k) = 0 := by
  unfold gridironLin2
  exact zring_eq (env3 a1 a2 k) (zs (zm v0 (zm v1 v2)) (zm v1 (zm v0 v2))) (zc 0) rfl

theorem gridiron_canonical_nullspace_pos_span (a1 a2 k : Int) (hgap : a1 < a2) (hk : 0 < k) :
    0 < gridironSpan2 (a2 * k) (a1 * k) := by
  unfold gridironSpan2
  have h1 : a1 * k < a2 * k := zmul_lt_mul_of_pos_right hgap hk
  have t := zlt_add_right (-(a1 * k)) h1
  rw [zadd_neg_self] at t
  exact t

theorem gridiron_equal_alpha_span_collapse (a L1 L2 : Int)
    (ha : a ≠ 0) (hnull : a * L1 = a * L2) : gridironSpan2 L1 L2 = 0 := by
  unfold gridironSpan2
  exact zsub_eq_zero_of_eq (zmul_left_cancel_of_ne_zero ha hnull)

theorem gridiron_quadratic_master_identity (a1 a2 b1 b2 L1 L2 : Int) :
    a2 * gridironQuad2 b1 b2 L1 L2 - L1 * gridironMatDet a1 a2 b1 b2 =
    b2 * gridironLin2 a1 a2 L1 L2 := by
  unfold gridironQuad2 gridironMatDet gridironLin2
  exact zring_eq (env6 a1 a2 b1 b2 L1 L2)
    (zs (zm v1 (zs (zm v2 v4) (zm v3 v5))) (zm v4 (zs (zm v1 v2) (zm v0 v3))))
    (zm v3 (zs (zm v0 v4) (zm v1 v5))) rfl

theorem gridiron_middle_temperature_error_obstruction (a1 a2 b1 b2 L1 L2 : Int)
    (hnull : a1 * L1 = a2 * L2) (hL1 : L1 ≠ 0) (hdet : gridironMatDet a1 a2 b1 b2 ≠ 0) :
    gridironQuad2 b1 b2 L1 L2 ≠ 0 := by
  intro hq0
  have hid := gridiron_quadratic_master_identity a1 a2 b1 b2 L1 L2
  rw [hq0, zmul_zero, gridiron_linear_nullspace_cancel a1 a2 L1 L2 hnull, zmul_zero] at hid
  have hneg : -(L1 * gridironMatDet a1 a2 b1 b2) = 0 := by
    have hz : (0 : Int) - L1 * gridironMatDet a1 a2 b1 b2 = -(L1 * gridironMatDet a1 a2 b1 b2) :=
      zzero_add _
    rw [hz] at hid
    exact hid
  have hp : L1 * gridironMatDet a1 a2 b1 b2 = 0 := by
    have t := congrArg (fun z => -z) hneg
    rw [zneg_neg] at t
    exact t
  exact zmul_ne_zero_of_ne_zero hL1 hdet hp

theorem gridiron_mte_nonzero_at_nonzero_temp (a1 a2 b1 b2 L1 L2 T : Int)
    (hnull : a1 * L1 = a2 * L2) (hq : gridironQuad2 b1 b2 L1 L2 ≠ 0) (hT : T ≠ 0) :
    gridironEval2 a1 a2 b1 b2 L1 L2 T ≠ gridironSpan2 L1 L2 := by
  rw [gridiron_eval_when_linear_canceled a1 a2 b1 b2 L1 L2 T hnull]
  intro heq
  have hzero : gridironQuad2 b1 b2 L1 L2 * (T * T) = 0 := by
    have h2 : gridironSpan2 L1 L2 + gridironQuad2 b1 b2 L1 L2 * (T * T) =
              gridironSpan2 L1 L2 + 0 := by
      rw [zadd_zero]
      exact heq
    exact zadd_left_cancel h2
  exact zmul_ne_zero_of_ne_zero hq (zmul_ne_zero_of_ne_zero hT hT) hzero

theorem gridiron_steel_brass_concrete_witness :
    gridironLin2 11 19 19 11 = 0 ∧
    gridironSpan2 19 11 = 8 ∧
    gridironQuad2 5 4 19 11 = 51 ∧
    gridironMatDet 11 19 5 4 = 51 := by
  decide

theorem gridiron_cramer3_linear_cancel (a1 a2 a3 b1 b2 b3 : Int) :
    a1 * cramerL1 a2 a3 b2 b3 + a2 * cramerL2 a1 a3 b1 b3 + a3 * cramerL3 a1 a2 b1 b2 = 0 := by
  unfold cramerL1 cramerL2 cramerL3
  exact zring_eq (env6 a1 a2 a3 b1 b2 b3)
    (za (za (zm v0 (zs (zm v1 v5) (zm v2 v4)))
            (zm v1 (zs (zm v2 v3) (zm v0 v5))))
        (zm v2 (zs (zm v0 v4) (zm v1 v3))))
    (zc 0) rfl

theorem gridiron_cramer3_quadratic_cancel (a1 a2 a3 b1 b2 b3 : Int) :
    b1 * cramerL1 a2 a3 b2 b3 + b2 * cramerL2 a1 a3 b1 b3 + b3 * cramerL3 a1 a2 b1 b2 = 0 := by
  unfold cramerL1 cramerL2 cramerL3
  exact zring_eq (env6 a1 a2 a3 b1 b2 b3)
    (za (za (zm v3 (zs (zm v1 v5) (zm v2 v4)))
            (zm v4 (zs (zm v2 v3) (zm v0 v5))))
        (zm v5 (zs (zm v0 v4) (zm v1 v3))))
    (zc 0) rfl

theorem gridiron_cramer3_exact_zero_drift_all_T (a1 a2 a3 b1 b2 b3 T : Int) :
    (a1 * cramerL1 a2 a3 b2 b3 + a2 * cramerL2 a1 a3 b1 b3 + a3 * cramerL3 a1 a2 b1 b2) * T +
    (b1 * cramerL1 a2 a3 b2 b3 + b2 * cramerL2 a1 a3 b1 b3 + b3 * cramerL3 a1 a2 b1 b2) * (T * T) = 0 := by
  rw [gridiron_cramer3_linear_cancel, gridiron_cramer3_quadratic_cancel,
      zzero_mul, zzero_mul, zadd_zero]

theorem gridiron_cramer3_concrete_nondegenerate_witness :
    cramerL1 19 29 4 12 + cramerL2 11 29 5 12 + cramerL3 11 19 5 4 = 74 ∧
    11 * cramerL1 19 29 4 12 + 19 * cramerL2 11 29 5 12 + 29 * cramerL3 11 19 5 4 = 0 ∧
    5 * cramerL1 19 29 4 12 + 4 * cramerL2 11 29 5 12 + 12 * cramerL3 11 19 5 4 = 0 := by
  decide

theorem gridiron_miscalibration_linear_leakage (a1 a2 L1 L2 dL : Int)
    (hnull : a1 * L1 = a2 * L2) (ha2 : a2 ≠ 0) (hdL : dL ≠ 0) :
    gridironLin2 a1 a2 L1 (L2 + dL) ≠ 0 := by
  unfold gridironLin2
  have hrw : a1 * L1 - a2 * (L2 + dL) = (a1 * L1 - a2 * L2) - a2 * dL :=
    zring_eq (env5 a1 a2 L1 L2 dL)
      (zs (zm v0 v2) (zm v1 (za v3 v4)))
      (zs (zs (zm v0 v2) (zm v1 v3)) (zm v1 v4)) rfl
  rw [hrw, zsub_eq_zero_of_eq hnull]
  have hz : (0 : Int) - a2 * dL = -(a2 * dL) := zzero_add _
  rw [hz]
  intro h
  have h2 := congrArg (fun z => -z) h
  rw [zneg_neg] at h2
  exact zmul_ne_zero_of_ne_zero ha2 hdL h2

theorem pcwsc_benign_nullspace_isomorphism (g1 g2 w1 w2 : Int)
    (hnull : g1 * w1 + g2 * w2 = 0) :
    gridironLin2 g1 g2 w1 (-w2) = 0 := by
  unfold gridironLin2
  have hrw : g1 * w1 - g2 * (-w2) = g1 * w1 + g2 * w2 :=
    zring_eq (env4 g1 g2 w1 w2) (zs (zm v0 v2) (zm v1 (zn v3))) (za (zm v0 v2) (zm v1 v3)) rfl
  rw [hrw]
  exact hnull

theorem pcwsc_second_order_curvature_obstruction (h1 h2 w1 w2 : Int)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hw1 : w1 ≠ 0) :
    0 < h1 * (w1 * w1) + h2 * (w2 * w2) := by
  have hw1_sq : 0 < w1 * w1 := by
    cases w1 with
    | ofNat m =>
        cases m with
        | zero => exact False.elim (hw1 rfl)
        | succ m' => exact zmul_pos_of_pos (zpos_of_succ m') (zpos_of_succ m')
    | negSucc m =>
        have hpos : 0 < Int.ofNat (m + 1) := zpos_of_succ m
        change 0 < Int.ofNat ((m + 1) * (m + 1))
        exact zmul_pos_of_pos hpos hpos
  have ht1 : 0 < h1 * (w1 * w1) := zmul_pos_of_pos hh1 hw1_sq
  have ht2 : 0 ≤ h2 * (w2 * w2) := by
    have hnn := zmul_le_mul_of_pos_left hh2 (zsq_nonneg w2)
    rw [zmul_zero] at hnn
    exact hnn
  have hsum := zadd_le_add_both (zlt_to_succ_le ht1) ht2
  rw [zadd_zero] at hsum
  exact hsum

/-! ## Section 6 (O6): Euler Involute Conjugate Contact, Huygens Isochronism & Intertwiner Bridge -/

def conjugateVelEq (w1 w2 rb1 rb2 : Int) : Prop := w1 * rb1 = w2 * rb2

def torqueTransferEq (t1 t2 rb1 rb2 : Int) : Prop := t1 * rb2 = t2 * rb1

def harmRestoring (k s : Int) : Int := -(k * s)

def circStiffness (k c3 s : Int) : Int := k - c3 * (s * s)

def harmEnergy2 (k s v : Int) : Int := v * v + k * (s * s)

def vec2Dot (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2

def mat2Apply (M : Mat2) (v : Int × Int) : Int × Int :=
  (M.m11 * v.1 + M.m12 * v.2, M.m21 * v.1 + M.m22 * v.2)

def IsIntertwiner2 (P A B : Mat2) : Prop := mat2Mul P A = mat2Mul B P

def IsScaledOrth2 (P : Mat2) (c : Int) : Prop :=
  mat2Mul (mat2Trans P) P = ⟨c, 0, 0, c⟩

theorem euler_conjugate_ratio_sweep_invariant (w1a w2a w1b w2b rb1 rb2 : Int)
    (ha : conjugateVelEq w1a w2a rb1 rb2) (hb : conjugateVelEq w1b w2b rb1 rb2)
    (hrb : rb1 ≠ 0) : w1a * w2b = w1b * w2a := by
  unfold conjugateVelEq at ha hb
  have hmul : rb1 * (w1a * w2b) = rb1 * (w1b * w2a) := by
    have h1 : rb1 * (w1a * w2b) = (w1a * rb1) * w2b :=
      zring_eq (env3 rb1 w1a w2b) (zm v0 (zm v1 v2)) (zm (zm v1 v0) v2) rfl
    have h2 : rb1 * (w1b * w2a) = (w1b * rb1) * w2a :=
      zring_eq (env3 rb1 w1b w2a) (zm v0 (zm v1 v2)) (zm (zm v1 v0) v2) rfl
    rw [h1, h2, ha, hb]
    exact zring_eq (env3 w2a w2b rb2) (zm (zm v0 v2) v1) (zm (zm v1 v2) v0) rfl
  exact zmul_left_cancel_of_ne_zero hrb hmul

theorem euler_involute_center_distance_invariance (w1 w2 rb1 rb2 C dC : Int)
    (h : conjugateVelEq w1 w2 rb1 rb2) :
    (C + dC - dC = C) ∧ conjugateVelEq w1 w2 rb1 rb2 :=
  ⟨zring_eq (env2 C dC) (zs (za v0 v1) v1) v0 rfl, h⟩

theorem euler_non_involute_pitch_perturbation_obstruction (w1 w2 r1 r2 dr : Int)
    (h : conjugateVelEq w1 w2 r1 r2) (hw1 : w1 ≠ 0) (hdr : dr ≠ 0) :
    ¬ conjugateVelEq w1 w2 (r1 + dr) r2 := by
  unfold conjugateVelEq at h ⊢
  intro hbad
  rw [zmul_add, h] at hbad
  have hz : w1 * dr = 0 := by
    have h2 : w2 * r2 + w1 * dr = w2 * r2 + 0 := by
      rw [zadd_zero]
      exact hbad
    exact zadd_left_cancel h2
  exact zmul_ne_zero_of_ne_zero hw1 hdr hz

theorem euler_power_conservation (w1 w2 t1 t2 rb1 rb2 : Int)
    (hvel : conjugateVelEq w1 w2 rb1 rb2) (htrq : torqueTransferEq t1 t2 rb1 rb2)
    (hrb1 : rb1 ≠ 0) (hrb2 : rb2 ≠ 0) : w1 * t1 = w2 * t2 := by
  unfold conjugateVelEq at hvel
  unfold torqueTransferEq at htrq
  have hmul : (rb1 * rb2) * (w1 * t1) = (rb1 * rb2) * (w2 * t2) := by
    have hl : (rb1 * rb2) * (w1 * t1) = (w1 * rb1) * (t1 * rb2) :=
      zring_eq (env4 rb1 rb2 w1 t1) (zm (zm v0 v1) (zm v2 v3)) (zm (zm v2 v0) (zm v3 v1)) rfl
    have hr : (rb1 * rb2) * (w2 * t2) = (w2 * rb2) * (t2 * rb1) :=
      zring_eq (env4 rb1 rb2 w2 t2) (zm (zm v0 v1) (zm v2 v3)) (zm (zm v2 v1) (zm v3 v0)) rfl
    rw [hl, hr, hvel, htrq]
  exact zmul_left_cancel_of_ne_zero (zmul_ne_zero_of_ne_zero hrb1 hrb2) hmul

theorem euler_line_of_action_orthogonality (a b : Int) :
    vec2Dot (a, b) (-b, a) = 0 := by
  unfold vec2Dot
  exact zring_eq (env2 a b) (za (zm v0 (zn v1)) (zm v1 v0)) (zc 0) rfl

theorem euler_cascade_conjugate_transitivity (w1 w2 w3 rb1 rb2 rb3 : Int)
    (h12 : conjugateVelEq w1 w2 rb1 rb2) (h23 : conjugateVelEq w2 w3 rb2 rb3) :
    conjugateVelEq w1 w3 rb1 rb3 :=
  h12.trans h23

theorem huygens_cycloid_stiffness_constant (k s1 s2 : Int) :
    s2 * harmRestoring k s1 = s1 * harmRestoring k s2 := by
  unfold harmRestoring
  exact zring_eq (env3 k s1 s2) (zm v2 (zn (zm v0 v1))) (zm v1 (zn (zm v0 v2))) rfl

theorem huygens_energy_homogeneous_scaling (k s v lam : Int) :
    harmEnergy2 k (lam * s) (lam * v) = (lam * lam) * harmEnergy2 k s v := by
  unfold harmEnergy2
  exact zring_eq (env4 k s v lam)
    (za (zm (zm v3 v2) (zm v3 v2)) (zm v0 (zm (zm v3 v1) (zm v3 v1))))
    (zm (zm v3 v3) (za (zm v2 v2) (zm v0 (zm v1 v1)))) rfl

theorem huygens_circular_amplitude_softening_obstruction (k c3 s1 s2 : Int)
    (hc3 : 0 < c3) (hs1 : 0 < s1) (hlt : s1 < s2) :
    circStiffness k c3 s2 < circStiffness k c3 s1 := by
  unfold circStiffness
  have hs2 : 0 < s2 := zlt_trans hs1 hlt
  have hsq1 : s1 * s1 < s1 * s2 := zmul_lt_mul_of_pos_left hlt hs1
  have hsq2 : s1 * s2 < s2 * s2 := zmul_lt_mul_of_pos_right hlt hs2
  have hsq : s1 * s1 < s2 * s2 := zlt_trans hsq1 hsq2
  have hc : c3 * (s1 * s1) < c3 * (s2 * s2) := zmul_lt_mul_of_pos_left hsq hc3
  have hneg : -(c3 * (s2 * s2)) < -(c3 * (s1 * s1)) := by
    have t1 := zlt_add_right (-(c3 * (s1 * s1)) + -(c3 * (s2 * s2))) hc
    have hl : c3 * (s1 * s1) + (-(c3 * (s1 * s1)) + -(c3 * (s2 * s2))) = -(c3 * (s2 * s2)) :=
      zring_eq (env2 (c3 * (s1 * s1)) (c3 * (s2 * s2))) (za v0 (za (zn v0) (zn v1))) (zn v1) rfl
    have hr : c3 * (s2 * s2) + (-(c3 * (s1 * s1)) + -(c3 * (s2 * s2))) = -(c3 * (s1 * s1)) :=
      zring_eq (env2 (c3 * (s1 * s1)) (c3 * (s2 * s2))) (za v1 (za (zn v0) (zn v1))) (zn v0) rfl
    rw [hl, hr] at t1
    exact t1
  have t := zlt_add_right k hneg
  rw [zadd_comm (-(c3 * (s2 * s2))) k, zadd_comm (-(c3 * (s1 * s1))) k] at t
  exact t

theorem huygens_circular_concrete_witness :
    circStiffness 100 1 3 = 91 ∧ circStiffness 100 1 1 = 99 ∧
    circStiffness 100 1 3 < circStiffness 100 1 1 := by
  decide

theorem mat2_mul_assoc (A B C : Mat2) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  unfold mat2Mul
  have e11 : (A.m11 * B.m11 + A.m12 * B.m21) * C.m11 + (A.m11 * B.m12 + A.m12 * B.m22) * C.m21 =
             A.m11 * (B.m11 * C.m11 + B.m12 * C.m21) + A.m12 * (B.m21 * C.m11 + B.m22 * C.m21) :=
    zring_eq (env8 A.m11 A.m12 B.m11 B.m12 B.m21 B.m22 C.m11 C.m21)
      (za (zm (za (zm v0 v2) (zm v1 v4)) v6) (zm (za (zm v0 v3) (zm v1 v5)) v7))
      (za (zm v0 (za (zm v2 v6) (zm v3 v7))) (zm v1 (za (zm v4 v6) (zm v5 v7)))) rfl
  have e12 : (A.m11 * B.m11 + A.m12 * B.m21) * C.m12 + (A.m11 * B.m12 + A.m12 * B.m22) * C.m22 =
             A.m11 * (B.m11 * C.m12 + B.m12 * C.m22) + A.m12 * (B.m21 * C.m12 + B.m22 * C.m22) :=
    zring_eq (env8 A.m11 A.m12 B.m11 B.m12 B.m21 B.m22 C.m12 C.m22)
      (za (zm (za (zm v0 v2) (zm v1 v4)) v6) (zm (za (zm v0 v3) (zm v1 v5)) v7))
      (za (zm v0 (za (zm v2 v6) (zm v3 v7))) (zm v1 (za (zm v4 v6) (zm v5 v7)))) rfl
  have e21 : (A.m21 * B.m11 + A.m22 * B.m21) * C.m11 + (A.m21 * B.m12 + A.m22 * B.m22) * C.m21 =
             A.m21 * (B.m11 * C.m11 + B.m12 * C.m21) + A.m22 * (B.m21 * C.m11 + B.m22 * C.m21) :=
    zring_eq (env8 A.m21 A.m22 B.m11 B.m12 B.m21 B.m22 C.m11 C.m21)
      (za (zm (za (zm v0 v2) (zm v1 v4)) v6) (zm (za (zm v0 v3) (zm v1 v5)) v7))
      (za (zm v0 (za (zm v2 v6) (zm v3 v7))) (zm v1 (za (zm v4 v6) (zm v5 v7)))) rfl
  have e22 : (A.m21 * B.m11 + A.m22 * B.m21) * C.m12 + (A.m21 * B.m12 + A.m22 * B.m22) * C.m22 =
             A.m21 * (B.m11 * C.m12 + B.m12 * C.m22) + A.m22 * (B.m21 * C.m12 + B.m22 * C.m22) :=
    zring_eq (env8 A.m21 A.m22 B.m11 B.m12 B.m21 B.m22 C.m12 C.m22)
      (za (zm (za (zm v0 v2) (zm v1 v4)) v6) (zm (za (zm v0 v3) (zm v1 v5)) v7))
      (za (zm v0 (za (zm v2 v6) (zm v3 v7))) (zm v1 (za (zm v4 v6) (zm v5 v7)))) rfl
  rw [e11, e12, e21, e22]

theorem mat2_apply_mul (A B : Mat2) (v : Int × Int) :
    mat2Apply (mat2Mul A B) v = mat2Apply A (mat2Apply B v) := by
  unfold mat2Apply mat2Mul
  have e1 : (A.m11 * B.m11 + A.m12 * B.m21) * v.1 + (A.m11 * B.m12 + A.m12 * B.m22) * v.2 =
            A.m11 * (B.m11 * v.1 + B.m12 * v.2) + A.m12 * (B.m21 * v.1 + B.m22 * v.2) :=
    zring_eq (env8 A.m11 A.m12 B.m11 B.m12 B.m21 B.m22 v.1 v.2)
      (za (zm (za (zm v0 v2) (zm v1 v4)) v6) (zm (za (zm v0 v3) (zm v1 v5)) v7))
      (za (zm v0 (za (zm v2 v6) (zm v3 v7))) (zm v1 (za (zm v4 v6) (zm v5 v7)))) rfl
  have e2 : (A.m21 * B.m11 + A.m22 * B.m21) * v.1 + (A.m21 * B.m12 + A.m22 * B.m22) * v.2 =
            A.m21 * (B.m11 * v.1 + B.m12 * v.2) + A.m22 * (B.m21 * v.1 + B.m22 * v.2) :=
    zring_eq (env8 A.m21 A.m22 B.m11 B.m12 B.m21 B.m22 v.1 v.2)
      (za (zm (za (zm v0 v2) (zm v1 v4)) v6) (zm (za (zm v0 v3) (zm v1 v5)) v7))
      (za (zm v0 (za (zm v2 v6) (zm v3 v7))) (zm v1 (za (zm v4 v6) (zm v5 v7)))) rfl
  rw [e1, e2]

theorem mat2_apply_zero (A : Mat2) : mat2Apply A (0, 0) = (0, 0) := by
  unfold mat2Apply
  rw [zmul_zero, zmul_zero, zmul_zero, zmul_zero]
  rfl

theorem intertwiner_compose (P Q A B C : Mat2)
    (h1 : IsIntertwiner2 P A B) (h2 : IsIntertwiner2 Q B C) :
    IsIntertwiner2 (mat2Mul Q P) A C := by
  unfold IsIntertwiner2 at h1 h2 ⊢
  rw [mat2_mul_assoc Q P A, h1, ← mat2_mul_assoc Q B P, h2, mat2_mul_assoc C Q P]

theorem intertwiner_preserves_kernel (P A B : Mat2) (v : Int × Int)
    (hI : IsIntertwiner2 P A B) (hker : mat2Apply A v = (0, 0)) :
    mat2Apply B (mat2Apply P v) = (0, 0) := by
  rw [← mat2_apply_mul B P v, ← hI, mat2_apply_mul P A v, hker, mat2_apply_zero]

theorem intertwiner_preserves_eigenvector (P A B : Mat2) (v : Int × Int) (lam : Int)
    (hI : IsIntertwiner2 P A B) (heig : mat2Apply A v = (lam * v.1, lam * v.2)) :
    mat2Apply B (mat2Apply P v) = (lam * (mat2Apply P v).1, lam * (mat2Apply P v).2) := by
  rw [← mat2_apply_mul B P v, ← hI, mat2_apply_mul P A v, heig]
  unfold mat2Apply
  have e1 : P.m11 * (lam * v.1) + P.m12 * (lam * v.2) = lam * (P.m11 * v.1 + P.m12 * v.2) :=
    zring_eq (env5 P.m11 P.m12 lam v.1 v.2)
      (za (zm v0 (zm v2 v3)) (zm v1 (zm v2 v4)))
      (zm v2 (za (zm v0 v3) (zm v1 v4))) rfl
  have e2 : P.m21 * (lam * v.1) + P.m22 * (lam * v.2) = lam * (P.m21 * v.1 + P.m22 * v.2) :=
    zring_eq (env5 P.m21 P.m22 lam v.1 v.2)
      (za (zm v0 (zm v2 v3)) (zm v1 (zm v2 v4)))
      (zm v2 (za (zm v0 v3) (zm v1 v4))) rfl
  rw [e1, e2]

theorem intertwiner_idempotent_commute (P A B : Mat2)
    (hI : IsIntertwiner2 P A B) (hidem : mat2Mul A A = A) :
    mat2Mul (mat2Mul B B) P = mat2Mul B P := by
  unfold IsIntertwiner2 at hI
  rw [mat2_mul_assoc B B P, ← hI, ← mat2_mul_assoc B P A, ← hI, mat2_mul_assoc P A A, hidem, hI]

theorem scaled_orth_preserves_dot (P : Mat2) (c : Int) (u v : Int × Int)
    (horth : IsScaledOrth2 P c) :
    vec2Dot (mat2Apply P u) (mat2Apply P v) = c * vec2Dot u v := by
  unfold IsScaledOrth2 mat2Mul mat2Trans at horth
  cases horth_eq : P with
  | mk p11 p12 p21 p22 =>
      rw [horth_eq] at horth
      have h11 : p11 * p11 + p21 * p21 = c := congrArg Mat2.m11 horth
      have h12 : p11 * p12 + p21 * p22 = 0 := congrArg Mat2.m12 horth
      have h21 : p12 * p11 + p22 * p21 = 0 := congrArg Mat2.m21 horth
      have h22 : p12 * p12 + p22 * p22 = c := congrArg Mat2.m22 horth
      unfold vec2Dot mat2Apply
      have hdecomp :
          (p11 * u.1 + p12 * u.2) * (p11 * v.1 + p12 * v.2) +
          (p21 * u.1 + p22 * u.2) * (p21 * v.1 + p22 * v.2) =
          (p11 * p11 + p21 * p21) * (u.1 * v.1) +
          (p11 * p12 + p21 * p22) * (u.1 * v.2) +
          (p12 * p11 + p22 * p21) * (u.2 * v.1) +
          (p12 * p12 + p22 * p22) * (u.2 * v.2) := by
        have hrow : ∀ a b : Int,
            (a * u.1 + b * u.2) * (a * v.1 + b * v.2) =
            (a * a) * (u.1 * v.1) + (a * b) * (u.1 * v.2) + (b * a) * (u.2 * v.1) + (b * b) * (u.2 * v.2) := fun a b =>
          zring_eq (env6 a b u.1 u.2 v.1 v.2)
            (zm (za (zm v0 v2) (zm v1 v3)) (za (zm v0 v4) (zm v1 v5)))
            (za (za (za (zm (zm v0 v0) (zm v2 v4)) (zm (zm v0 v1) (zm v2 v5)))
                    (zm (zm v1 v0) (zm v3 v4)))
                (zm (zm v1 v1) (zm v3 v5))) rfl
        rw [hrow p11 p12, hrow p21 p22]
        have hcomb : ∀ x1 y1 x2 y2 x3 y3 x4 y4 : Int,
            (x1 + x2 + x3 + x4) + (y1 + y2 + y3 + y4) = (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) := fun x1 y1 x2 y2 x3 y3 x4 y4 =>
          zring_eq (env8 x1 y1 x2 y2 x3 y3 x4 y4)
            (za (za (za (za v0 v2) v4) v6) (za (za (za v1 v3) v5) v7))
            (za (za (za (za v0 v1) (za v2 v3)) (za v4 v5)) (za v6 v7)) rfl
        rw [hcomb, ← zadd_mul, ← zadd_mul, ← zadd_mul, ← zadd_mul]
      rw [hdecomp, h11, h12, h21, h22]
      exact zring_eq (env5 c u.1 u.2 v.1 v.2)
        (za (za (za (zm v0 (zm v1 v3)) (zm (zc 0) (zm v1 v4))) (zm (zc 0) (zm v2 v3))) (zm v0 (zm v2 v4)))
        (zm v0 (za (zm v1 v3) (zm v2 v4))) rfl

theorem scaled_orth_preserves_orthogonality (P : Mat2) (c : Int) (u v : Int × Int)
    (horth : IsScaledOrth2 P c) (hperp : vec2Dot u v = 0) :
    vec2Dot (mat2Apply P u) (mat2Apply P v) = 0 := by
  rw [scaled_orth_preserves_dot P c u v horth, hperp, zmul_zero]

theorem scaled_orth_intertwiner_preserves_projected_energy (P A B : Mat2) (c : Int) (v : Int × Int)
    (horth : IsScaledOrth2 P c) (hI : IsIntertwiner2 P A B) :
    vec2Dot (mat2Apply B (mat2Apply P v)) (mat2Apply B (mat2Apply P v)) =
    c * vec2Dot (mat2Apply A v) (mat2Apply A v) := by
  rw [← mat2_apply_mul B P v, ← hI, mat2_apply_mul P A v]
  exact scaled_orth_preserves_dot P c (mat2Apply A v) (mat2Apply A v) horth

theorem intertwiner_unique_on_basis (P Q : Mat2)
    (h1 : mat2Apply P (1, 0) = mat2Apply Q (1, 0))
    (h2 : mat2Apply P (0, 1) = mat2Apply Q (0, 1)) : P = Q := by
  cases P with
  | mk p11 p12 p21 p22 =>
      cases Q with
      | mk q11 q12 q21 q22 =>
          unfold mat2Apply at h1 h2
          rw [zmul_one, zmul_zero, zadd_zero, zmul_one, zmul_zero, zadd_zero,
              zmul_one, zmul_zero, zadd_zero, zmul_one, zmul_zero, zadd_zero] at h1
          rw [zmul_zero, zmul_one, zzero_add, zmul_zero, zmul_one, zzero_add,
              zmul_zero, zmul_one, zzero_add, zmul_zero, zmul_one, zzero_add] at h2
          have e11 : p11 = q11 := congrArg Prod.fst h1
          have e21 : p21 = q21 := congrArg Prod.snd h1
          have e12 : p12 = q12 := congrArg Prod.fst h2
          have e22 : p22 = q22 := congrArg Prod.snd h2
          rw [e11, e12, e21, e22]

theorem horology_six_operator_grand_synthesis
    (a b c d u v dv ws wc wr rn rd delta a1 a2 a3 b1 b2 b3 : Int)
    (P A B : Mat2) (vec : Int × Int)
    (hwillis : willisEq ws wc wr rn rd)
    (hI : IsIntertwiner2 P A B) (hker : mat2Apply A vec = (0, 0)) :
    (tourb4Sum (fun px py => a * px + b * py) u v = 0) ∧
    (brocotDet a b (a + c) (b + d) = brocotDet a b c d) ∧
    (willisEq (ws + delta) (wc + delta) (wr + delta) rn rd) ∧
    (airyPairNetIm (-u) v dv u v dv = 0) ∧
    (a1 * cramerL1 a2 a3 b2 b3 + a2 * cramerL2 a1 a3 b1 b3 + a3 * cramerL3 a1 a2 b1 b2 = 0 ∧
     b1 * cramerL1 a2 a3 b2 b3 + b2 * cramerL2 a1 a3 b1 b3 + b3 * cramerL3 a1 a2 b1 b2 = 0) ∧
    (mat2Apply B (mat2Apply P vec) = (0, 0)) :=
  ⟨tourb4_linear_dipole_cancel a b u v,
   brocot_left_preserves_det a b c d,
   willis_carrier_shift_invariance ws wc wr rn rd delta hwillis,
   airy_symmetric_pair_exact_zero_net_im u v dv,
   ⟨gridiron_cramer3_linear_cancel a1 a2 a3 b1 b2 b3,
    gridiron_cramer3_quadratic_cancel a1 a2 a3 b1 b2 b3⟩,
   intertwiner_preserves_kernel P A B vec hI hker⟩

end HorologyOperators

