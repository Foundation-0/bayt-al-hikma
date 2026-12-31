/-
SPDX-License-Identifier: Apache-2.0
From Ibn al-Haytham's closed forms to the modular wall of power sums.

For a prime `p` the sums `S_m(p - 1)` vanish modulo `p` for `1 ≤ m ≤ p - 2`,
and at `m = p - 1` every term is `1` modulo `p` (Fermat), so
`S_{p-1}(p - 1) ≡ p - 1 (mod p)`.

* Concrete primes `3, 5, 7, 11, 13, 17, 19`: the full pattern is checked by
  kernel evaluation through a Boolean checker with a soundness lemma.
* Every prime `p` and `m ∈ {1, 2, 3, 4}` with `p > m + 1`: `p ∣ S_m(p - 1)`,
  derived from the closed forms alone, by cancelling the denominators
  `2, 6, 4, 30` with explicit inverses modulo `p`.
-/
import HaythamTusi.HaythamFaulhaber

namespace HaythamTusi

/-- `p` is prime: `p ≥ 2` and its only divisors are `1` and `p`. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! ## Division with remainder and cancellation, axiom-free -/

theorem nat_divmod (q : Nat) (hq : 0 < q) (p : Nat) : ∃ j r, r < q ∧ p = q * j + r := by
  induction p with
  | zero => exact ⟨0, 0, hq, rfl⟩
  | succ p ih =>
      obtain ⟨j, r, hr, hp⟩ := ih
      cases nat_lt_or_ge_af (r + 1) q with
      | inl h => exact ⟨j, r + 1, h, by rw [hp]; rfl⟩
      | inr h =>
          have he : r + 1 = q := Nat.le_antisymm hr h
          refine ⟨j + 1, 0, hq, ?_⟩
          rw [hp, Nat.add_assoc, he]
          rfl

theorem prime_ne_mul_small {p q : Nat} (hp : IsPrime p) (hq2 : 2 ≤ q) (hqp : q < p) (j : Nat) :
    p ≠ q * j := by
  intro h
  cases hp.2 q ⟨j, h⟩ with
  | inl h1 =>
      rw [h1] at hq2
      exact Nat.not_succ_le_self 1 hq2
  | inr h1 =>
      rw [h1] at hqp
      exact Nat.lt_irrefl p hqp

theorem dvd_of_add_mul_eq {p S a b : Nat} (hp : 0 < p) (h : S + p * a = p * b) : p ∣ S := by
  cases nat_lt_or_ge_af b a with
  | inl hba =>
      have h1 : p * b < p * a := Nat.mul_lt_mul_of_pos_left hba hp
      have h2 : p * a ≤ S + p * a := Nat.le_add_left (p * a) S
      rw [h] at h2
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2))
  | inr hab =>
      have hw : a + (b - a) = b := nat_add_sub_of_le_af hab
      refine ⟨b - a, ?_⟩
      rw [← hw, Nat.mul_add, Nat.add_comm (p * a) (p * (b - a))] at h
      exact nat_add_right_cancel_af h

/-- If `u c = v p + 1` (so `c` is invertible modulo `p`) then `p ∣ c S` forces `p ∣ S`. -/
theorem dvd_cancel_unit {p c S u v : Nat} (hp : 0 < p) (hinv : u * c = v * p + 1)
    (h : p ∣ c * S) : p ∣ S := by
  obtain ⟨t, ht⟩ := h
  apply dvd_of_add_mul_eq (a := v * S) (b := u * t) hp
  have e1 : S + p * (v * S) = (v * p + 1) * S :=
    nring (env3 (Int.ofNat S) (Int.ofNat p) (Int.ofNat v))
      (za v0 (zm v1 (zm v2 v0))) (zm (za (zm v2 v1) (zc 1)) v0) rfl rfl rfl
  have e2 : u * c * S = u * (c * S) :=
    nring (env3 (Int.ofNat S) (Int.ofNat u) (Int.ofNat c))
      (zm (zm v1 v2) v0) (zm v1 (zm v2 v0)) rfl rfl rfl
  rw [e1, ← hinv, e2, ht]
  exact nring (env3 (Int.ofNat p) (Int.ofNat u) (Int.ofNat t))
    (zm v1 (zm v0 v2)) (zm v0 (zm v1 v2)) rfl rfl rfl

theorem prime_pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1

/-- A prime `p > 2` cancels a factor `2`. -/
theorem prime_cancel_two {p S : Nat} (hp : IsPrime p) (h2 : 2 < p) (h : p ∣ 2 * S) : p ∣ S := by
  obtain ⟨j, r, hr, hpj⟩ := nat_divmod 2 (Nat.zero_lt_succ 1) p
  match r, hr, hpj with
  | 0, _, hpj => exact absurd hpj (prime_ne_mul_small hp (Nat.le_refl 2) h2 j)
  | 1, _, hpj =>
      refine dvd_cancel_unit (u := j + 1) (v := 1) (prime_pos hp) ?_ h
      rw [hpj]
      exact nring (env1 (Int.ofNat j)) (zm (za v0 (zc 1)) (zc 2))
        (za (zm (zc 1) (za (zm (zc 2) v0) (zc 1))) (zc 1)) rfl rfl rfl
  | r + 2, hr, _ => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 2 r))

/-- A prime `p > 3` cancels a factor `3`. -/
theorem prime_cancel_three {p S : Nat} (hp : IsPrime p) (h3 : 3 < p) (h : p ∣ 3 * S) : p ∣ S := by
  obtain ⟨j, r, hr, hpj⟩ := nat_divmod 3 (Nat.zero_lt_succ 2) p
  match r, hr, hpj with
  | 0, _, hpj => exact absurd hpj (prime_ne_mul_small hp (Nat.le_succ 2) h3 j)
  | 1, _, hpj =>
      refine dvd_cancel_unit (u := 2 * j + 1) (v := 2) (prime_pos hp) ?_ h
      rw [hpj]
      exact nring (env1 (Int.ofNat j)) (zm (za (zm (zc 2) v0) (zc 1)) (zc 3))
        (za (zm (zc 2) (za (zm (zc 3) v0) (zc 1))) (zc 1)) rfl rfl rfl
  | 2, _, hpj =>
      refine dvd_cancel_unit (u := j + 1) (v := 1) (prime_pos hp) ?_ h
      rw [hpj]
      exact nring (env1 (Int.ofNat j)) (zm (za v0 (zc 1)) (zc 3))
        (za (zm (zc 1) (za (zm (zc 3) v0) (zc 2))) (zc 1)) rfl rfl rfl
  | r + 3, hr, _ => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 r))

/-- A prime `p > 5` cancels a factor `5`. -/
theorem prime_cancel_five {p S : Nat} (hp : IsPrime p) (h5 : 5 < p) (h : p ∣ 5 * S) : p ∣ S := by
  obtain ⟨j, r, hr, hpj⟩ := nat_divmod 5 (Nat.zero_lt_succ 4) p
  match r, hr, hpj with
  | 0, _, hpj =>
      exact absurd hpj (prime_ne_mul_small hp (Nat.le_add_left 2 3) h5 j)
  | 1, _, hpj =>
      refine dvd_cancel_unit (u := 4 * j + 1) (v := 4) (prime_pos hp) ?_ h
      rw [hpj]
      exact nring (env1 (Int.ofNat j)) (zm (za (zm (zc 4) v0) (zc 1)) (zc 5))
        (za (zm (zc 4) (za (zm (zc 5) v0) (zc 1))) (zc 1)) rfl rfl rfl
  | 2, _, hpj =>
      refine dvd_cancel_unit (u := 2 * j + 1) (v := 2) (prime_pos hp) ?_ h
      rw [hpj]
      exact nring (env1 (Int.ofNat j)) (zm (za (zm (zc 2) v0) (zc 1)) (zc 5))
        (za (zm (zc 2) (za (zm (zc 5) v0) (zc 2))) (zc 1)) rfl rfl rfl
  | 3, _, hpj =>
      refine dvd_cancel_unit (u := 3 * j + 2) (v := 3) (prime_pos hp) ?_ h
      rw [hpj]
      exact nring (env1 (Int.ofNat j)) (zm (za (zm (zc 3) v0) (zc 2)) (zc 5))
        (za (zm (zc 3) (za (zm (zc 5) v0) (zc 3))) (zc 1)) rfl rfl rfl
  | 4, _, hpj =>
      refine dvd_cancel_unit (u := j + 1) (v := 1) (prime_pos hp) ?_ h
      rw [hpj]
      exact nring (env1 (Int.ofNat j)) (zm (za v0 (zc 1)) (zc 5))
        (za (zm (zc 1) (za (zm (zc 5) v0) (zc 4))) (zc 1)) rfl rfl rfl
  | r + 5, hr, _ => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 5 r))

/-! ## The universal theorem for `m = 1, 2, 3, 4` -/

theorem wall_one {p : Nat} (hp : IsPrime p) (h : 2 < p) : p ∣ powSum 1 (p - 1) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hp.1)
  | succ n =>
      show n + 1 ∣ powSum 1 n
      apply prime_cancel_two hp h
      refine ⟨n, ?_⟩
      rw [powSum_one_closed n, Nat.mul_comm]

theorem wall_two {p : Nat} (hp : IsPrime p) (h : 3 < p) : p ∣ powSum 2 (p - 1) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hp.1)
  | succ n =>
      show n + 1 ∣ powSum 2 n
      apply prime_cancel_three hp h
      apply prime_cancel_two hp (Nat.lt_trans (Nat.lt_succ_self 2) h)
      refine ⟨n * (2 * n + 1), ?_⟩
      have e : 2 * (3 * powSum 2 n) = 6 * powSum 2 n :=
        nring (env1 (Int.ofNat (powSum 2 n))) (zm (zc 2) (zm (zc 3) v0)) (zm (zc 6) v0) rfl rfl rfl
      rw [e, powSum_two_closed n]
      exact nring (env1 (Int.ofNat n))
        (zm (zm v0 (za v0 (zc 1))) (za (zm (zc 2) v0) (zc 1)))
        (zm (za v0 (zc 1)) (zm v0 (za (zm (zc 2) v0) (zc 1)))) rfl rfl rfl

/-- `m = 3` needs only `p` odd, so the hypothesis is `p > 2` (sharper than `p > 4`). -/
theorem wall_three {p : Nat} (hp : IsPrime p) (h : 2 < p) : p ∣ powSum 3 (p - 1) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hp.1)
  | succ n =>
      show n + 1 ∣ powSum 3 n
      apply prime_cancel_two hp h
      apply prime_cancel_two hp h
      refine ⟨n ^ 2 * (n + 1), ?_⟩
      have e : 2 * (2 * powSum 3 n) = 4 * powSum 3 n :=
        nring (env1 (Int.ofNat (powSum 3 n))) (zm (zc 2) (zm (zc 2) v0)) (zm (zc 4) v0) rfl rfl rfl
      rw [e, powSum_three_closed n]
      exact nring (env1 (Int.ofNat n))
        (zm (zpow v0 2) (zpow (za v0 (zc 1)) 2))
        (zm (za v0 (zc 1)) (zm (zpow v0 2) (za v0 (zc 1)))) rfl rfl rfl

theorem wall_four {p : Nat} (hp : IsPrime p) (h : 5 < p) : p ∣ powSum 4 (p - 1) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hp.1)
  | succ n =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero 4 (Nat.le_of_succ_le_succ h))
      | succ k =>
          show k + 1 + 1 ∣ powSum 4 (k + 1)
          have h3 : 3 < k + 1 + 1 := Nat.lt_trans (Nat.lt_succ_self 3) (Nat.lt_trans (Nat.lt_succ_self 4) h)
          have h2 : 2 < k + 1 + 1 := Nat.lt_trans (Nat.lt_succ_self 2) h3
          apply prime_cancel_five hp h
          apply prime_cancel_three hp h3
          apply prime_cancel_two hp h2
          refine ⟨(k + 1) * (2 * k + 3) * (3 * k ^ 2 + 9 * k + 5), ?_⟩
          have e : 2 * (3 * (5 * powSum 4 (k + 1))) = 30 * powSum 4 (k + 1) :=
            nring (env1 (Int.ofNat (powSum 4 (k + 1))))
              (zm (zc 2) (zm (zc 3) (zm (zc 5) v0))) (zm (zc 30) v0) rfl rfl rfl
          rw [e, powSum_four_closed_succ k]
          exact nring (env1 (Int.ofNat k))
            (zm (zm (zm (za v0 (zc 1)) (za v0 (zc 2))) (za (zm (zc 2) v0) (zc 3)))
              (za (za (zm (zc 3) (zpow v0 2)) (zm (zc 9) v0)) (zc 5)))
            (zm (za (za v0 (zc 1)) (zc 1))
              (zm (zm (za v0 (zc 1)) (za (zm (zc 2) v0) (zc 3)))
                (za (za (zm (zc 3) (zpow v0 2)) (zm (zc 9) v0)) (zc 5)))) rfl rfl rfl

/-- For every prime `p` and every `m ∈ {1, 2, 3, 4}` with `p > m + 1`,
`p ∣ S_m(p - 1)`, obtained from Ibn al-Haytham's closed forms alone. -/
theorem faulhaber_wall_universal (p m : Nat) (hp : IsPrime p) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hmp : m + 1 < p) : p ∣ powSum m (p - 1) := by
  match m, hm1, hm4, hmp with
  | 0, hm1, _, _ => exact False.elim (Nat.not_succ_le_zero 0 hm1)
  | 1, _, _, hmp => exact wall_one hp hmp
  | 2, _, _, hmp => exact wall_two hp hmp
  | 3, _, _, hmp => exact wall_three hp (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)) hmp)
  | 4, _, _, hmp => exact wall_four hp hmp
  | m + 5, _, hm4, _ =>
      exact False.elim (Nat.not_succ_le_self 4 (Nat.le_trans (Nat.le_add_left 5 m) hm4))

/-! ## Concrete primes `3 … 19`: the full wall pattern by kernel evaluation -/

/-- `allUpTo f k = f 1 && … && f k`. -/
def allUpTo (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f (k + 1) && allUpTo f k

theorem allUpTo_sound {f : Nat → Bool} {k : Nat} (h : allUpTo f k = true) :
    ∀ m, 1 ≤ m → m ≤ k → f m = true := by
  induction k with
  | zero => intro m hm1 hmk; exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hm1 hmk))
  | succ k ih =>
      intro m hm1 hmk
      have h0 : (f (k + 1) && allUpTo f k) = true := h
      cases hfk : f (k + 1) with
      | false =>
          rw [hfk] at h0
          cases h0
      | true =>
          rw [hfk] at h0
          have h' : allUpTo f k = true := h0
          cases nat_lt_or_ge_af m (k + 1) with
          | inl hlt => exact ih h' m hm1 (Nat.le_of_succ_le_succ hlt)
          | inr hge =>
              have hm : m = k + 1 := Nat.le_antisymm hmk hge
              rw [hm]
              exact hfk

/-- Boolean test for `p ∣ s` with an explicit quotient. -/
def dvdTest (p s : Nat) : Bool := Nat.beq s (p * (s / p))

theorem dvdTest_sound {p s : Nat} (h : dvdTest p s = true) : p ∣ s :=
  ⟨s / p, nat_beq_true_eq_af h⟩

theorem below_wall_of_check {p k : Nat}
    (h : allUpTo (fun m => dvdTest p (powSum m (p - 1))) k = true) :
    ∀ m, 1 ≤ m → m ≤ k → p ∣ powSum m (p - 1) :=
  fun m hm1 hmk => dvdTest_sound (allUpTo_sound h m hm1 hmk)

theorem fermat_of_check {p k : Nat}
    (h : allUpTo (fun a => Nat.beq (a ^ (p - 1) % p) 1) k = true) :
    ∀ a, 1 ≤ a → a ≤ k → a ^ (p - 1) % p = 1 :=
  fun a ha1 hak => nat_beq_true_eq_af (allUpTo_sound h a ha1 hak)

theorem wall_below_3 : ∀ m, 1 ≤ m → m ≤ 3 - 2 → 3 ∣ powSum m (3 - 1) := below_wall_of_check rfl
theorem wall_below_5 : ∀ m, 1 ≤ m → m ≤ 5 - 2 → 5 ∣ powSum m (5 - 1) := below_wall_of_check rfl
theorem wall_below_7 : ∀ m, 1 ≤ m → m ≤ 7 - 2 → 7 ∣ powSum m (7 - 1) := below_wall_of_check rfl
theorem wall_below_11 : ∀ m, 1 ≤ m → m ≤ 11 - 2 → 11 ∣ powSum m (11 - 1) := below_wall_of_check rfl
theorem wall_below_13 : ∀ m, 1 ≤ m → m ≤ 13 - 2 → 13 ∣ powSum m (13 - 1) := below_wall_of_check rfl
theorem wall_below_17 : ∀ m, 1 ≤ m → m ≤ 17 - 2 → 17 ∣ powSum m (17 - 1) := below_wall_of_check rfl
theorem wall_below_19 : ∀ m, 1 ≤ m → m ≤ 19 - 2 → 19 ∣ powSum m (19 - 1) := below_wall_of_check rfl

theorem wall_at_3 : powSum (3 - 1) (3 - 1) % 3 = 3 - 1 := rfl
theorem wall_at_5 : powSum (5 - 1) (5 - 1) % 5 = 5 - 1 := rfl
theorem wall_at_7 : powSum (7 - 1) (7 - 1) % 7 = 7 - 1 := rfl
theorem wall_at_11 : powSum (11 - 1) (11 - 1) % 11 = 11 - 1 := rfl
theorem wall_at_13 : powSum (13 - 1) (13 - 1) % 13 = 13 - 1 := rfl
theorem wall_at_17 : powSum (17 - 1) (17 - 1) % 17 = 17 - 1 := rfl
theorem wall_at_19 : powSum (19 - 1) (19 - 1) % 19 = 19 - 1 := rfl

/-- The jump at the wall is Fermat's little theorem term by term: every
`a^(p-1)` with `1 ≤ a ≤ p - 1` is `1` modulo `p`. -/
theorem fermat_terms_19 : ∀ a, 1 ≤ a → a ≤ 19 - 1 → a ^ (19 - 1) % 19 = 1 := fermat_of_check rfl
theorem fermat_terms_17 : ∀ a, 1 ≤ a → a ≤ 17 - 1 → a ^ (17 - 1) % 17 = 1 := fermat_of_check rfl
theorem fermat_terms_13 : ∀ a, 1 ≤ a → a ≤ 13 - 1 → a ^ (13 - 1) % 13 = 1 := fermat_of_check rfl
theorem fermat_terms_11 : ∀ a, 1 ≤ a → a ≤ 11 - 1 → a ^ (11 - 1) % 11 = 1 := fermat_of_check rfl
theorem fermat_terms_7 : ∀ a, 1 ≤ a → a ≤ 7 - 1 → a ^ (7 - 1) % 7 = 1 := fermat_of_check rfl
theorem fermat_terms_5 : ∀ a, 1 ≤ a → a ≤ 5 - 1 → a ^ (5 - 1) % 5 = 1 := fermat_of_check rfl
theorem fermat_terms_3 : ∀ a, 1 ≤ a → a ≤ 3 - 1 → a ^ (3 - 1) % 3 = 1 := fermat_of_check rfl

end HaythamTusi
