-- SPDX-License-Identifier: Apache-2.0
-- Constructive arithmetic adapted from HorologyOperators in this repository.
namespace IbnSahlAnaclastic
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

-- Integer ring and order laws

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

-- Reflective multivariate polynomial checker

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

def v0 : ZExpr := .var 0
def v1 : ZExpr := .var 1
def v2 : ZExpr := .var 2
def v3 : ZExpr := .var 3
def v4 : ZExpr := .var 4
def v5 : ZExpr := .var 5
def v6 : ZExpr := .var 6
def v7 : ZExpr := .var 7

local instance : Add ZExpr := ⟨.add⟩
local instance : Sub ZExpr := ⟨.sub⟩
local instance : Neg ZExpr := ⟨.neg⟩
local instance : Mul ZExpr := ⟨.mul⟩
local instance (n : Nat) : OfNat ZExpr n := ⟨.const (Int.ofNat n)⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem zlt_or_ge (a b : Int) : a < b ∨ b ≤ a := by
  rcases int_eq_D a with ⟨i, j, rfl⟩
  rcases int_eq_D b with ⟨k, l, rfl⟩
  cases nat_lt_or_ge_af (i+l) (k+j) with
  | inl h => exact Or.inl (d_lt_of_cross h)
  | inr h => exact Or.inr (d_le_of_cross h)

theorem zlt_not_ge {a b : Int} (h : a < b) (g : b ≤ a) : False := by
  rcases int_eq_D a with ⟨i, j, rfl⟩
  rcases int_eq_D b with ⟨k, l, rfl⟩
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (d_cross_of_lt h) (d_cross_of_le g))

theorem zlt_of_le_ne {a b : Int} (h : a ≤ b) (n : a ≠ b) : a < b := by
  cases zlt_or_ge a b with
  | inl t => exact t
  | inr g =>
    rcases int_eq_D a with ⟨i, j, rfl⟩
    rcases int_eq_D b with ⟨k, l, rfl⟩
    exact False.elim (n (d_eq_of_cross (Nat.le_antisymm (d_cross_of_le h) (d_cross_of_le g))))

theorem zlt_le {a b c : Int} (h : a < b) (g : b ≤ c) : a < c := by
  cases decEq b c with
  | isTrue e => exact e ▸ h
  | isFalse e => exact zlt_trans h (zlt_of_le_ne g e)

theorem zsub_pos {a b : Int} (h : a < b) : 0 < b - a := by
  have t := zlt_add_right (-a) h
  rw [zadd_neg_self] at t
  exact t

theorem zlt_of_diff {a b : Int} (h : 0 < b - a) : a < b := by
  have t := zlt_add_right a h
  rw [zzero_add, zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero] at t
  exact t

theorem zsq_lt {a b : Int} (ha : 0 < a) (h : a < b) : a*a < b*b :=
  zlt_trans (zmul_lt_mul_of_pos_right h ha) (zmul_lt_mul_of_pos_left h (zlt_trans ha h))

theorem zsq_pos {a : Int} (h : a ≠ 0) : 0 < a*a :=
  zlt_of_le_ne (zsq_nonneg a) (fun e => zmul_ne_zero_of_ne_zero h h e.symm)

theorem zabs_sq (a : Int) : (a.natAbs : Int) * (a.natAbs : Int) = a*a := by
  cases a <;> rfl

theorem zlt_mul_cancel {a b k : Int} (hk : 0 < k) (h : k*a < k*b) : a < b := by
  cases zlt_or_ge a b with
  | inl t => exact t
  | inr g => exact False.elim (zlt_not_ge h (zmul_le_mul_of_pos_left hk g))

theorem zsub_scaled {a b c d k : Int} (h : c = d)
    (e : a - b = k * (c - d)) : a = b := by
  apply zeq_of_sub_eq_zero
  rw [e, h, zsub_self, zmul_zero]

-- 1. A shared opposite leg clears the sine denominators.
def triangles (h a₁ a₂ H₁ H₂ : Int) : Prop :=
  0 < h ∧ 0 < H₁ ∧ 0 < H₂ ∧ H₁*H₁ = a₁*a₁ + h*h ∧ H₂*H₂ = a₂*a₂ + h*h

variable {p q u y z h a₁ a₂ H₁ H₂ : Int}

theorem ibn_sahl_right_triangle_snell_iff (hh : 0 < h) :
    p*H₁ = q*H₂ ↔ p*(h*H₁) = q*(h*H₂) := by
  rw [← zmul_assoc, ← zmul_assoc, zmul_comm p h, zmul_comm q h, zmul_assoc, zmul_assoc]
  exact ⟨congrArg (h * ·), zmul_left_cancel_of_ne_zero (zne_of_gt hh)⟩

theorem ibn_sahl_squared_ratio (r : p*H₁ = q*H₂) :
    p*p*(H₁*H₁) = q*q*(H₂*H₂) := by
  have sq (a b : Int) : a*a*(b*b) = a*b*(a*b) := by
    exact zring_eq (env2 a b)
      (v0*v0*(v1*v1))
      (v0*v1*(v0*v1)) rfl
  rw [sq, sq q, r]

theorem ibn_sahl_hypotenuse_difference_identity (t : triangles h a₁ a₂ H₁ H₂)
    (r : p*H₁ = q*H₂) :
    q*q*(a₂*a₂ - a₁*a₁) = (p*p - q*q)*(a₁*a₁ + h*h) := by
  rcases t with ⟨_, _, _, e, f⟩
  have s := ibn_sahl_squared_ratio r
  rw [e, f] at s
  rw [zsub_mul, s]
  exact zring_eq (env4 q a₂ a₁ h)
    (v0*v0*(v1*v1 - v2*v2))
    (v0*v0*(v1*v1 + v3*v3) - v0*v0*(v2*v2 + v3*v3)) rfl

theorem ibn_sahl_crystal_bending_strict (t : triangles h a₁ a₂ H₁ H₂)
    (hq : 0 < q) (hp : q < p) (r : p*H₁ = q*H₂) : H₁ < H₂ ∧ a₁*a₁ < a₂*a₂ := by
  have b := zmul_lt_mul_of_pos_right hp t.2.1
  rw [r] at b
  refine ⟨zlt_mul_cancel hq b, zlt_of_diff (zlt_mul_cancel (zmul_pos_of_pos hq hq) ?_)⟩
  rw [zmul_zero, ibn_sahl_hypotenuse_difference_identity t r, ← t.2.2.2.1]
  exact zmul_pos_of_pos (zsub_pos (zsq_lt hq hp)) (zmul_pos_of_pos t.2.1 t.2.1)

-- 2. Glass to air, with axial incidence and an outward normal.
abbrev Vec := Int × Int × Int

def dot3 (a b : Vec) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def normSq3 (a : Vec) := dot3 a a
def cross3 (a b : Vec) : Vec :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)
def scale (k : Int) (a : Vec) : Vec := (k*a.1, k*a.2.1, k*a.2.2)
def B (p q : Int) := p*p - q*q
def onHyperboloid (p q u y z : Int) : Prop :=
  B p q*(u*u) - q*q*(y*y + z*z) = q*q*B p q
def hypNormal (p q u y z : Int) : Vec := (B p q*u, q*q*y, q*q*z)
def focal (p u y z : Int) : Vec := (u+p, -y, -z)

theorem index_gap_pos (hq : 0 < q) (hp : q < p) : 0 < B p q :=
  zsub_pos (zsq_lt hq hp)

theorem hyperboloid_focal_dist_sq_exact (t : onHyperboloid p q u y z) :
    q*q*((u+p)*(u+p) + y*y + z*z) = (p*u+q*q)*(p*u+q*q) := by
  apply zsub_scaled (k := -1) t
  exact zring_eq (env5 p q u y z)
    (v1*v1*((v2+v0)*(v2+v0)+v3*v3+v4*v4)-(v0*v2+v1*v1)*(v0*v2+v1*v1))
    (-1*((v0*v0-v1*v1)*(v2*v2)-v1*v1*(v3*v3+v4*v4)-v1*v1*(v0*v0-v1*v1))) rfl

theorem hyperboloid_focal_dist_pos (hq : 0 < q) (hp : q < p) (hu : q ≤ u) :
    0 < p*u + q*q :=
  zpos_add_pos (zmul_pos_of_pos (zlt_trans hq hp) (zlt_le hq hu)) (zmul_pos_of_pos hq hq)

theorem hyperboloid_opl_constant (p q X₀ u : Int) :
    p*(X₀-u) + (p*u+q*q) = p*X₀ + q*q := by
  exact zring_eq (env4 p q X₀ u)
    (v0*(v2-v3)+(v0*v3+v1*v1))
    (v0*v2+v1*v1) rfl

theorem hyperboloid_coplanarity_cross_x (q y z : Int) :
    (-y)*(q*q*z) - (-z)*(q*q*y) = 0 := by
  exact zring_eq (env3 q y z)
    ((-v1)*(v0*v0*v2)-(-v2)*(v0*v0*v1))
    (0) rfl

theorem hyperboloid_vector_snell_3d_y (p q u z : Int) :
    q*q*((-z)*(B p q*u)-(u+p)*(q*q*z)) = p*(p*u+q*q)*(0*(B p q*u)-1*(q*q*z)) := by
  exact zring_eq (env4 p q u z)
    (v1*v1*((-v3)*((v0*v0-v1*v1)*v2)-(v2+v0)*(v1*v1*v3)))
    (v0*(v0*v2+v1*v1)*(0*((v0*v0-v1*v1)*v2)-1*(v1*v1*v3))) rfl

theorem hyperboloid_vector_snell_3d_z (p q u y : Int) :
    q*q*((u+p)*(q*q*y)-(-y)*(B p q*u)) = p*(p*u+q*q)*(1*(q*q*y)-0*(B p q*u)) := by
  exact zring_eq (env4 p q u y)
    (v1*v1*((v2+v0)*(v1*v1*v3)-(-v3)*((v0*v0-v1*v1)*v2)))
    (v0*(v0*v2+v1*v1)*(1*(v1*v1*v3)-0*((v0*v0-v1*v1)*v2))) rfl

theorem hyperboloid_vector_snell_3d (p q u y z : Int) :
    scale (q*q) (cross3 (focal p u y z) (hypNormal p q u y z)) =
    scale (p*(p*u+q*q)) (cross3 (1,0,0) (hypNormal p q u y z)) := by
  refine Prod.ext ?_ (Prod.ext (hyperboloid_vector_snell_3d_y p q u z)
    (hyperboloid_vector_snell_3d_z p q u y))
  change q*q*((-y)*(q*q*z)-(-z)*(q*q*y)) = p*(p*u+q*q)*(0*(q*q*z)-0*(q*q*y))
  rw [hyperboloid_coplanarity_cross_x, zzero_mul, zzero_mul, zsub_self, zmul_zero, zmul_zero]

theorem hyperboloid_incident_dot_pos (hq : 0 < q) (hp : q < p) (hu : q ≤ u) :
    0 < dot3 (1,0,0) (hypNormal p q u y z) := by
  change 0 < 1*(B p q*u)+0*(q*q*y)+0*(q*q*z)
  rw [zone_mul, zzero_mul, zzero_mul, zadd_zero, zadd_zero]
  exact zmul_pos_of_pos (index_gap_pos hq hp) (zlt_le hq hu)

theorem hyperboloid_transmitted_dot_exact (t : onHyperboloid p q u y z) :
    dot3 (focal p u y z) (hypNormal p q u y z) = B p q*(p*u+q*q) := by
  apply zsub_scaled (k := 1) t
  exact zring_eq (env5 p q u y z)
    ((v2+v0)*((v0*v0-v1*v1)*v2)+(-v3)*(v1*v1*v3)+(-v4)*(v1*v1*v4)-(v0*v0-v1*v1)*(v0*v2+v1*v1))
    (1*((v0*v0-v1*v1)*(v2*v2)-v1*v1*(v3*v3+v4*v4)-v1*v1*(v0*v0-v1*v1))) rfl

theorem hyperboloid_transmitted_dot_pos (t : onHyperboloid p q u y z)
    (hq : 0 < q) (hp : q < p) (hu : q ≤ u) :
    0 < dot3 (focal p u y z) (hypNormal p q u y z) := by
  rw [hyperboloid_transmitted_dot_exact t]
  exact zmul_pos_of_pos (index_gap_pos hq hp) (hyperboloid_focal_dist_pos hq hp hu)

-- 3. The same quadratic form controls incidence on every level surface.
def tirMarginHyp (p q u y z : Int) :=
  q*q*normSq3 (hypNormal p q u y z) - p*p*normSq3 (cross3 (1,0,0) (hypNormal p q u y z))

theorem hyperboloid_tir_factor (p q u y z : Int) :
    tirMarginHyp p q u y z = q*q*B p q*(B p q*(u*u)-q*q*(y*y+z*z)) := by
  exact zring_eq (env5 p q u y z)
    (v1*v1*(((v0*v0-v1*v1)*v2)*((v0*v0-v1*v1)*v2)+(v1*v1*v3)*(v1*v1*v3)+(v1*v1*v4)*(v1*v1*v4)) -
     v0*v0*((0*(v1*v1*v4)-0*(v1*v1*v3))*(0*(v1*v1*v4)-0*(v1*v1*v3))+
       (0*((v0*v0-v1*v1)*v2)-1*(v1*v1*v4))*(0*((v0*v0-v1*v1)*v2)-1*(v1*v1*v4))+
       (1*(v1*v1*v3)-0*((v0*v0-v1*v1)*v2))*(1*(v1*v1*v3)-0*((v0*v0-v1*v1)*v2))))
    (v1*v1*(v0*v0-v1*v1)*((v0*v0-v1*v1)*(v2*v2)-v1*v1*(v3*v3+v4*v4))) rfl

theorem hyperboloid_tir_margin_constant (t : onHyperboloid p q u y z) :
    tirMarginHyp p q u y z = q*q*(q*q)*(B p q*B p q) := by
  unfold onHyperboloid at t
  rw [hyperboloid_tir_factor, t]
  exact zring_eq (env2 p q)
    (v1*v1*(v0*v0-v1*v1)*(v1*v1*(v0*v0-v1*v1)))
    (v1*v1*(v1*v1)*((v0*v0-v1*v1)*(v0*v0-v1*v1))) rfl

theorem hyperboloid_tir_immune_strict (t : onHyperboloid p q u y z)
    (hq : 0 < q) (hp : q < p) : 0 < tirMarginHyp p q u y z := by
  rw [hyperboloid_tir_margin_constant t]
  have a := zmul_pos_of_pos hq hq
  have b := index_gap_pos hq hp
  exact zmul_pos_of_pos (zmul_pos_of_pos a a) (zmul_pos_of_pos b b)

theorem asymptote_cone_tir_exact_zero (t : B p q*(u*u) = q*q*(y*y+z*z)) :
    tirMarginHyp p q u y z = 0 := by
  rw [hyperboloid_tir_factor, t, zsub_self, zmul_zero]

-- 4. Dual surface and conjugate pair.
def onEllipsoid (p q u y z : Int) : Prop :=
  B p q*(u*u) + p*p*(y*y + z*z) = p*p*B p q
def ellNormal (p q u y z : Int) : Vec := (B p q*u, -(p*p*y), -(p*p*z))

theorem ellipsoid_focal_dist_sq_exact (t : onEllipsoid p q u y z) :
    p*p*((q+u)*(q+u)+y*y+z*z) = (p*p+q*u)*(p*p+q*u) := by
  apply zsub_scaled (k := 1) t
  exact zring_eq (env5 p q u y z)
    (v0*v0*((v1+v2)*(v1+v2)+v3*v3+v4*v4)-(v0*v0+v1*v2)*(v0*v0+v1*v2))
    (1*((v0*v0-v1*v1)*(v2*v2)+v0*v0*(v3*v3+v4*v4)-v0*v0*(v0*v0-v1*v1))) rfl

theorem ellipsoid_focal_dist_pos (hq : 0 < q) (hp : q < p) (hu : 0 ≤ u) :
    0 < p*p+q*u := by
  have g := zmul_le_mul_of_pos_left hq hu
  rw [zmul_zero] at g
  have h := zadd_le_add_both (a := p*p) (b := p*p)
    (by change Int.NonNeg (p*p-p*p); rw [zsub_self]; exact Int.NonNeg.mk 0) g
  rw [zadd_zero] at h
  exact zlt_le (zmul_pos_of_pos (zlt_trans hq hp) (zlt_trans hq hp)) h

theorem ellipsoid_opl_constant (p q X₀ u : Int) :
    q*(X₀-u) + (p*p+q*u) = q*X₀+p*p := by
  exact zring_eq (env4 p q X₀ u)
    (v1*(v2-v3)+(v0*v0+v1*v3))
    (v1*v2+v0*v0) rfl

theorem ellipsoid_vector_snell_3d (p q u y z : Int) :
    scale (p*p) (cross3 (q+u,-y,-z) (ellNormal p q u y z)) =
    scale (q*(p*p+q*u)) (cross3 (1,0,0) (ellNormal p q u y z)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  ·
    exact zring_eq (env5 p q u y z)
      (v0*v0*((-v3)*(-(v0*v0*v4))-(-v4)*(-(v0*v0*v3))))
      (v1*(v0*v0+v1*v2)*(0*(-(v0*v0*v4))-0*(-(v0*v0*v3)))) rfl
  ·
    exact zring_eq (env4 p q u z)
      (v0*v0*((-v3)*((v0*v0-v1*v1)*v2)-(v1+v2)*(-(v0*v0*v3))))
      (v1*(v0*v0+v1*v2)*(0*((v0*v0-v1*v1)*v2)-1*(-(v0*v0*v3)))) rfl
  ·
    exact zring_eq (env4 p q u y)
      (v0*v0*((v1+v2)*(-(v0*v0*v3))-(-v3)*((v0*v0-v1*v1)*v2)))
      (v1*(v0*v0+v1*v2)*(1*(-(v0*v0*v3))-0*((v0*v0-v1*v1)*v2))) rfl

theorem ellipsoid_transmitted_dot_exact (t : onEllipsoid p q u y z) :
    dot3 (q+u,-y,-z) (ellNormal p q u y z) = B p q*(p*p+q*u) := by
  apply zsub_scaled (k := 1) t
  exact zring_eq (env5 p q u y z)
    ((v1+v2)*((v0*v0-v1*v1)*v2)+(-v3)*(-(v0*v0*v3))+(-v4)*(-(v0*v0*v4))-(v0*v0-v1*v1)*(v0*v0+v1*v2))
    (1*((v0*v0-v1*v1)*(v2*v2)+v0*v0*(v3*v3+v4*v4)-v0*v0*(v0*v0-v1*v1))) rfl

theorem ellipsoid_transmitted_dot_pos (t : onEllipsoid p q u y z)
    (hq : 0 < q) (hp : q < p) (hu : 0 ≤ u) :
    0 < dot3 (q+u,-y,-z) (ellNormal p q u y z) := by
  rw [ellipsoid_transmitted_dot_exact t]
  exact zmul_pos_of_pos (index_gap_pos hq hp) (ellipsoid_focal_dist_pos hq hp hu)

variable {s : Int}

theorem biconvex_scaled_focal_dist_sq
    (t : B p q*(u*u)-q*q*(y*y+z*z) = s*s*(q*q)*B p q) :
    q*q*((u+s*p)*(u+s*p)+y*y+z*z) = (p*u+s*(q*q))*(p*u+s*(q*q)) := by
  apply zsub_scaled (k := -1) t
  exact zring_eq (env6 p q u y z s)
    (v1*v1*((v2+v5*v0)*(v2+v5*v0)+v3*v3+v4*v4)-(v0*v2+v5*(v1*v1))*(v0*v2+v5*(v1*v1)))
    (-1*((v0*v0-v1*v1)*(v2*v2)-v1*v1*(v3*v3+v4*v4)-v5*v5*(v1*v1)*(v0*v0-v1*v1))) rfl

theorem biconvex_total_opl_constant (p q u₁ u₂ s₁ s₂ D₁ D₂ : Int) :
    (p*u₁+s₁*(q*q))+p*(D₁-u₁)+p*(D₂-u₂)+(p*u₂+s₂*(q*q)) =
      p*(D₁+D₂)+q*q*(s₁+s₂) := by
  exact zring_eq (env8 p q u₁ u₂ s₁ s₂ D₁ D₂)
    ((v0*v2+v4*(v1*v1))+v0*(v6-v2)+v0*(v7-v3)+(v0*v3+v5*(v1*v1)))
    (v0*(v6+v7)+v1*v1*(v4+v5)) rfl

-- Reflection in the axial coordinate followed by reversal changes both transverse signs.
theorem biconvex_scaled_snell (p q u y z s : Int) :
    scale (q*q) (cross3 (focal (s*p) u y z) (hypNormal p q u y z)) =
    scale (p*(p*u+s*(q*q))) (cross3 (1,0,0) (hypNormal p q u y z)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  ·
    exact zring_eq (env6 p q u y z s)
      (v1*v1*((-v3)*(v1*v1*v4)-(-v4)*(v1*v1*v3)))
      (v0*(v0*v2+v5*(v1*v1))*(0*(v1*v1*v4)-0*(v1*v1*v3))) rfl
  ·
    exact zring_eq (env5 p q u z s)
      (v1*v1*((-v3)*((v0*v0-v1*v1)*v2)-(v2+v4*v0)*(v1*v1*v3)))
      (v0*(v0*v2+v4*(v1*v1))*(0*((v0*v0-v1*v1)*v2)-1*(v1*v1*v3))) rfl
  ·
    exact zring_eq (env5 p q u y s)
      (v1*v1*((v2+v4*v0)*(v1*v1*v3)-(-v3)*((v0*v0-v1*v1)*v2)))
      (v0*(v0*v2+v4*(v1*v1))*(1*(v1*v1*v3)-0*((v0*v0-v1*v1)*v2))) rfl

theorem biconvex_conjugate_snell_both_faces (p q u₁ u₂ y z s₁ s₂ : Int) :
    scale (q*q) (cross3 (u₁+s₁*p,y,z) (hypNormal p q u₁ (-y) (-z))) =
      scale (p*(p*u₁+s₁*(q*q))) (cross3 (1,0,0) (hypNormal p q u₁ (-y) (-z))) ∧
    scale (p*(p*u₂+s₂*(q*q))) (cross3 (1,0,0) (hypNormal p q u₂ y z)) =
      scale (q*q) (cross3 (focal (s₂*p) u₂ y z) (hypNormal p q u₂ y z)) := by
  have a := biconvex_scaled_snell p q u₁ (-y) (-z) s₁
  unfold focal at a
  rw [zneg_neg, zneg_neg] at a
  exact ⟨a, (biconvex_scaled_snell p q u₂ y z s₂).symm⟩

-- 5. Equal vertex curvature does not preserve the focal ray.
def onOscSphere (p q u y : Int) : Prop :=
  (p*p-q*u)*(p*p-q*u)+q*q*(y*y) = B p q*B p q

theorem sphere_paraxial_focal_length_match (p q : Int) :
    onHyperboloid p q q 0 0 ∧ onOscSphere p q q 0 ∧ (p-q)*(p+q) = B p q := by
  refine ⟨?_, ?_, ?_⟩
  ·
    exact zring_eq (env2 p q)
      ((v0*v0-v1*v1)*(v1*v1)-v1*v1*(0*0+0*0))
      (v1*v1*(v0*v0-v1*v1)) rfl
  · unfold onOscSphere
    rw [zmul_zero, zmul_zero, zadd_zero]
    rfl
  ·
    exact zring_eq (env2 p q)
      ((v0-v1)*(v0+v1))
      (v0*v0-v1*v1) rfl

theorem sphere_hyperbola_residual_exact (t : onOscSphere p q u y) :
    B p q*(u*u)-q*q*(y*y)-q*q*B p q = p*p*((u-q)*(u-q)) := by
  apply zsub_scaled (k := -1) t
  exact zring_eq (env4 p q u y)
    ((v0*v0-v1*v1)*(v2*v2)-v1*v1*(v3*v3)-v1*v1*(v0*v0-v1*v1)-v0*v0*((v2-v1)*(v2-v1)))
    (-1*((v0*v0-v1*v2)*(v0*v0-v1*v2)+v1*v1*(v3*v3)-(v0*v0-v1*v1)*(v0*v0-v1*v1))) rfl

theorem sphere_hyperbola_residual_pos (t : onOscSphere p q u y)
    (hp : 0 < p) (hu : u ≠ q) :
    0 < B p q*(u*u)-q*q*(y*y)-q*q*B p q := by
  rw [sphere_hyperbola_residual_exact t]
  exact zmul_pos_of_pos (zmul_pos_of_pos hp hp) (zsq_pos (fun h => hu (zeq_of_sub_eq_zero h)))

theorem sphere_focal_dist_shortage_exact (t : onOscSphere p q u y) :
    q*q*((u+p)*(u+p)+y*y) = (p*u+q*q)*(p*u+q*q)-p*p*((u-q)*(u-q)) ∧
    q*q*((u+p)*(u+p)+y*y) = q*(p+q)*(2*p*u-p*q+q*q) := by
  constructor
  · apply zsub_scaled (k := 1) t
    exact zring_eq (env4 p q u y)
      (v1*v1*((v2+v0)*(v2+v0)+v3*v3)-((v0*v2+v1*v1)*(v0*v2+v1*v1)-v0*v0*((v2-v1)*(v2-v1))))
      (1*((v0*v0-v1*v2)*(v0*v0-v1*v2)+v1*v1*(v3*v3)-(v0*v0-v1*v1)*(v0*v0-v1*v1))) rfl
  · apply zsub_scaled (k := 1) t
    exact zring_eq (env4 p q u y)
      (v1*v1*((v2+v0)*(v2+v0)+v3*v3)-v1*(v0+v1)*(2*v0*v2-v0*v1+v1*v1))
      (1*((v0*v0-v1*v2)*(v0*v0-v1*v2)+v1*v1*(v3*v3)-(v0*v0-v1*v1)*(v0*v0-v1*v1))) rfl

theorem sphere_focal_dist_shortage_strict (t : onOscSphere p q u y)
    (hp : 0 < p) (hu : q < u) :
    q*q*((u+p)*(u+p)+y*y) < (p*u+q*q)*(p*u+q*q) := by
  rw [(sphere_focal_dist_shortage_exact t).1]
  apply zlt_of_diff
  have e (a b : Int) : a-(a-b) = b := by
    exact zring_eq (env2 a b)
      (v0-(v0-v1))
      (v1) rfl
  rw [e]
  exact zmul_pos_of_pos (zmul_pos_of_pos hp hp) (zmul_pos_of_pos (zsub_pos hu) (zsub_pos hu))

def aberration (p q u y : Int) :=
  q*q*(p*p*((u+p)*(u+p)+y*y)*((q*y)*(q*y)) -
    q*q*(((p+u)*(q*y)+y*(p*p-q*u))*((p+u)*(q*y)+y*(p*p-q*u))))

theorem sphere_aberration_impossibility_exact (t : onOscSphere p q u y) :
    aberration p q u y = 2*(p*p*p)*(q*q*q)*(y*y)*(p+q)*(u-q) := by
  apply zsub_scaled (k := q*q*(p*p)*(y*y)) t
  exact zring_eq (env4 p q u y)
    (v1*v1*(v0*v0*((v2+v0)*(v2+v0)+v3*v3)*((v1*v3)*(v1*v3)) -
      v1*v1*(((v0+v2)*(v1*v3)+v3*(v0*v0-v1*v2))*((v0+v2)*(v1*v3)+v3*(v0*v0-v1*v2)))) -
      2*(v0*v0*v0)*(v1*v1*v1)*(v3*v3)*(v0+v1)*(v2-v1))
    (v1*v1*(v0*v0)*(v3*v3)*((v0*v0-v1*v2)*(v0*v0-v1*v2)+v1*v1*(v3*v3)-(v0*v0-v1*v1)*(v0*v0-v1*v1))) rfl

theorem sphere_aberration_strict_pos (t : onOscSphere p q u y) (hq : 0 < q)
    (hp : q < p) (hy : y ≠ 0) (hu : q < u) : 0 < aberration p q u y := by
  rw [sphere_aberration_impossibility_exact t]
  have a := zlt_trans hq hp
  have cube {x : Int} (h : 0 < x) := zmul_pos_of_pos (zmul_pos_of_pos h h) h
  exact zmul_pos_of_pos (zmul_pos_of_pos (zmul_pos_of_pos
    (zmul_pos_of_pos (zmul_pos_of_pos (zpos_of_succ 1) (cube a)) (cube hq))
    (zsq_pos hy)) (zpos_add_pos a hq)) (zsub_pos hu)

def tirSphere (p q u y : Int) :=
  q*q*((p*p-q*u)*(p*p-q*u)+(q*y)*(q*y))-p*p*((q*y)*(q*y))

theorem sphere_tir_discriminant_exact (t : onOscSphere p q u y) :
    tirSphere p q u y = q*q*(B p q*B p q-p*p*(y*y)) := by
  apply zsub_scaled (k := q*q) t
  exact zring_eq (env4 p q u y)
    (v1*v1*((v0*v0-v1*v2)*(v0*v0-v1*v2)+(v1*v3)*(v1*v3))-v0*v0*((v1*v3)*(v1*v3))-v1*v1*((v0*v0-v1*v1)*(v0*v0-v1*v1)-v0*v0*(v3*v3)))
    (v1*v1*((v0*v0-v1*v2)*(v0*v0-v1*v2)+v1*v1*(v3*v3)-(v0*v0-v1*v1)*(v0*v0-v1*v1))) rfl

theorem sphere_tir_boundary_zero (t : onOscSphere p q u y) (e : p*y = B p q) :
    tirSphere p q u y = 0 := by
  rw [sphere_tir_discriminant_exact t, ← e]
  exact zring_eq (env3 p q y)
    (v1*v1*(v0*v2*(v0*v2)-v0*v0*(v2*v2)))
    (0) rfl

theorem sphere_tir_failure_strict_neg (t : onOscSphere p q u y) (hq : 0 < q)
    (hp : q < p) (hy : B p q < p*(y.natAbs : Int)) : tirSphere p q u y < 0 := by
  have a := zsq_lt (index_gap_pos hq hp) hy
  have e (x w : Int) : x*w*(x*w) = x*x*(w*w) := by
    exact zring_eq (env2 x w)
      (v0*v1*(v0*v1))
      (v0*v0*(v1*v1)) rfl
  rw [e p, zabs_sq] at a
  have g := zlt_add_right (-(p*p*(y*y))) a
  rw [zadd_neg_self] at g
  have f := zmul_lt_mul_of_pos_left g (zmul_pos_of_pos hq hq)
  rw [zmul_zero] at f
  rw [sphere_tir_discriminant_exact t]
  exact f

-- 6. The cleared vector obstruction holds even without imposing a level set.
theorem wrong_eccentricity_snell_obstruction {c : Int} (hc : c ≠ B p q)
    (hq : 0 < q) (hy : y ≠ 0) (hu : 0 < u) :
    q*q*((u+p)*(q*q*y)-(-y)*(c*u)) ≠ p*(p*u+q*q)*(q*q*y) := by
  intro h
  have e : q*q*((u+p)*(q*q*y)-(-y)*(c*u))-p*(p*u+q*q)*(q*q*y) =
      (c-B p q)*(q*q*y)*u := by
    exact zring_eq (env5 p q u y c)
      (v1*v1*((v2+v0)*(v1*v1*v3)-(-v3)*(v4*v2))-v0*(v0*v2+v1*v1)*(v1*v1*v3))
      ((v4-(v0*v0-v1*v1))*(v1*v1*v3)*v2) rfl
  rw [h, zsub_self] at e
  exact zmul_ne_zero_of_ne_zero (zmul_ne_zero_of_ne_zero
    (fun g => hc (zeq_of_sub_eq_zero g))
    (zmul_ne_zero_of_ne_zero (zne_of_gt (zmul_pos_of_pos hq hq)) hy)) (zne_of_gt hu) e.symm

theorem vacuum_index_degeneracy (t : onHyperboloid p q u y z) (e : p = q) :
    tirMarginHyp p q u y z = 0 ∧ dot3 (focal p u y z) (hypNormal p q u y z) = 0 := by
  have b : B p q = 0 := by rw [e]; exact zsub_self _
  rw [hyperboloid_tir_margin_constant t, hyperboloid_transmitted_dot_exact t, b,
      zzero_mul, zmul_zero, zzero_mul]
  exact ⟨rfl, rfl⟩

theorem index_inversion_no_hyperbola_branch (hp : 0 < p) (hq : p < q) (hu : q < u) :
    B p q*(u*u)-q*q*(y*y+z*z) < q*q*B p q ∧ ¬onHyperboloid p q u y z := by
  have a := zlt_trans hp hq
  have b := zmul_pos_of_pos (index_gap_pos hp hq) (zsub_pos (zsq_lt a hu))
  have c := zadd_le_add_both (zsq_nonneg y) (zsq_nonneg z)
  rw [zadd_zero] at c
  have d := zmul_le_mul_of_pos_left (zmul_pos_of_pos a a) c
  rw [zmul_zero] at d
  have e := zadd_le_add_both (zlt_to_succ_le b) d
  rw [zadd_zero] at e
  have g : q*q*B p q-(B p q*(u*u)-q*q*(y*y+z*z)) =
      B q p*(u*u-q*q)+q*q*(y*y+z*z) := by
    exact zring_eq (env5 p q u y z)
      (v1*v1*(v0*v0-v1*v1)-((v0*v0-v1*v1)*(v2*v2)-v1*v1*(v3*v3+v4*v4)))
      ((v1*v1-v0*v0)*(v2*v2-v1*v1)+v1*v1*(v3*v3+v4*v4)) rfl
  rw [← g] at e
  have f := zlt_of_diff e
  exact ⟨f, zne_of_lt f⟩

-- 7. Homogeneous coordinates for an integer optical bench.
theorem euclid_index_pythagorean {a b : Int} (hb : 0 < b) (ha : b < a) :
    B (a*a+b*b) (a*a-b*b) = (2*a*b)*(2*a*b) ∧
    0 < a*a-b*b ∧ a*a-b*b < a*a+b*b ∧ 0 < 2*a*b := by
  refine ⟨?_, zsub_pos (zsq_lt hb ha), zlt_of_diff ?_,
    zmul_pos_of_pos (zmul_pos_of_pos (zpos_of_succ 1) (zlt_trans hb ha)) hb⟩
  ·
    exact zring_eq (env2 a b)
      ((v0*v0+v1*v1)*(v0*v0+v1*v1)-(v0*v0-v1*v1)*(v0*v0-v1*v1))
      ((2*v0*v1)*(2*v0*v1)) rfl
  · have e : a*a+b*b-(a*a-b*b) = 2*(b*b) := by
      exact zring_eq (env2 a b)
        (v0*v0+v1*v1-(v0*v0-v1*v1))
        (2*(v1*v1)) rfl
    rw [e]
    exact zmul_pos_of_pos (zpos_of_succ 1) (zmul_pos_of_pos hb hb)

def W (k m : Int) := k*k - m*m
def U (q k m : Int) := q*(k*k+m*m)
def Y (b k m : Int) := 2*b*k*m

variable {b k m : Int}

theorem rational_hyperbola_param_exact (q b : Int) (hk : (m.natAbs : Int) < k) :
    0 < W k m ∧ b*b*(U q k m*U q k m)-q*q*(Y b k m*Y b k m) =
      q*q*(b*b)*(W k m*W k m) := by
  constructor
  · unfold W
    apply zsub_pos
    rw [← zabs_sq m]
    have h : 0 ≤ (m.natAbs : Int) := Int.NonNeg.mk m.natAbs
    have h' : 0 < k := by
      cases zlt_or_ge 0 k with
      | inl a => exact a
      | inr a =>
        have d := zadd_le_add_both h a
        rw [zzero_add, zadd_zero] at d
        exact False.elim (zlt_not_ge hk d)
    cases decEq (m.natAbs : Int) 0 with
    | isTrue e => rw [e, zmul_zero]; exact zmul_pos_of_pos h' h'
    | isFalse e => exact zsq_lt (zlt_of_le_ne h (fun t => e t.symm)) hk
  ·
    exact zring_eq (env4 q b k m)
      (v1*v1*(v0*(v2*v2+v3*v3)*(v0*(v2*v2+v3*v3)))-v0*v0*(2*v1*v2*v3*(2*v1*v2*v3)))
      (v0*v0*(v1*v1)*((v2*v2-v3*v3)*(v2*v2-v3*v3))) rfl

theorem rational_refracted_ray_unit_norm (hq : 0 < q) (hp : q < p)
    (hb : B p q = b*b) (hk : (m.natAbs : Int) < k) :
    0 < p*U q k m + W k m*(q*q) ∧
    (q*(U q k m+p*W k m))*(q*(U q k m+p*W k m)) + (-q*Y b k m)*(-q*Y b k m) =
    (p*U q k m+W k m*(q*q))*(p*U q k m+W k m*(q*q)) := by
  rcases rational_hyperbola_param_exact q b hk with ⟨hw, t⟩
  constructor
  · have g := zadd_le_add_both (zsq_nonneg k) (zsq_nonneg m)
    rw [zadd_zero] at g
    have a := zmul_le_mul_of_pos_left hq g
    rw [zmul_zero] at a
    have d := zmul_le_mul_of_pos_left (zlt_trans hq hp) a
    rw [zmul_zero] at d
    have f := zadd_le_add_both d (zlt_to_succ_le (zmul_pos_of_pos hw (zmul_pos_of_pos hq hq)))
    rw [zzero_add] at f
    exact f
  · rw [← hb] at t
    have g (x r w : Int) (e : B p q*(x*x)-q*q*(r*r) = q*q*B p q*(w*w)) :
        q*(x+p*w)*(q*(x+p*w))+(-q*r)*(-q*r) = (p*x+w*(q*q))*(p*x+w*(q*q)) := by
      apply zsub_scaled (k := -1) e
      exact zring_eq (env5 p q x r w)
        (v1*(v2+v0*v4)*(v1*(v2+v0*v4))+(-v1*v3)*(-v1*v3)-(v0*v2+v4*(v1*v1))*(v0*v2+v4*(v1*v1)))
        (-1*((v0*v0-v1*v1)*(v2*v2)-v1*v1*(v3*v3)-v1*v1*(v0*v0-v1*v1)*(v4*v4))) rfl
    exact g _ _ _ t

theorem rational_hyperbola_cleared_snell (p q b k m : Int) :
    q*q*((U q k m+p*W k m)*(q*q*Y b k m)-(-Y b k m)*(B p q*U q k m)) =
    p*(p*U q k m+W k m*(q*q))*(q*q*Y b k m) := by
  have e (x r w : Int) : q*q*((x+p*w)*(q*q*r)-(-r)*(B p q*x)) =
      p*(p*x+w*(q*q))*(q*q*r) := by
    exact zring_eq (env5 p q x r w)
      (v1*v1*((v2+v0*v4)*(v1*v1*v3)-(-v3)*((v0*v0-v1*v1)*v2)))
      (v0*(v0*v2+v4*(v1*v1))*(v1*v1*v3)) rfl
  exact e _ _ _

end IbnSahlAnaclastic
