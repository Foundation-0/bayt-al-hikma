/-
SPDX-License-Identifier: Apache-2.0
Sharaf al-Dīn al-Ṭūsī's algebraic treatment of the cubic `x^2 (a - x) = c`:
the maximum `4 a^3 / 27` at `x = 2a/3` obtained without derivatives, the
discriminant factor, the quadratic tangency margin, and the duality between
the equivalent forms of the cubic.
-/
import HaythamTusi.Bridge

namespace HaythamTusi

private def TA : ZExpr := zs (zm (zc 3) v1) (zm (zc 2) v0)
private def LHS : ZExpr :=
  zs (zm (zc 4) (zm (zm v0 v0) v0)) (zm (zm (zc 27) (zm v1 v1)) (zs v0 v1))

/-- Master identity: `4a^3 - 27 x^2 (a - x) = (3x - 2a)^2 (3x + a)` for all `a x : Int`. -/
theorem tusi_master (a x : Int) :
    4 * (a * a * a) - 27 * (x * x) * (a - x)
      = (3 * x - 2 * a) * (3 * x - 2 * a) * (3 * x + a) :=
  zring_eq (env2 a x) LHS (zm (zm TA TA) (za (zm (zc 3) v1) v0)) rfl

/-- The gap `4a^3 - 27 x^2 (a - x)` is non-negative whenever `a, x ≥ 0`. -/
theorem tusi_gap_nonneg {a x : Int} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ 4 * (a * a * a) - 27 * (x * x) * (a - x) := by
  rw [tusi_master]
  apply zero_le_of_nonneg
  exact nonneg_mul (nonneg_self_mul _)
    (nonneg_add (nonneg_mul (Int.NonNeg.mk 3) (nonneg_of_zero_le hx)) (nonneg_of_zero_le ha))

/-- Global upper bound: `27 x^2 (a - x) ≤ 4 a^3` for `a, x ≥ 0`. -/
theorem tusi_upper_bound {a x : Int} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    27 * (x * x) * (a - x) ≤ 4 * (a * a * a) := by
  have h := nonneg_of_zero_le (tusi_gap_nonneg ha hx)
  exact h

/-- Equality at the critical point `3x = 2a`. -/
theorem tusi_eq_of_crit {a x : Int} (h : 3 * x = 2 * a) :
    27 * (x * x) * (a - x) = 4 * (a * a * a) := by
  apply zeq_of_sub_eq_zero
  have m := tusi_master a x
  rw [h, zsub_self, zzero_mul, zzero_mul] at m
  have e : 27 * (x * x) * (a - x) - 4 * (a * a * a)
      = -(4 * (a * a * a) - 27 * (x * x) * (a - x)) :=
    zring_eq (env2 a x) (zs (zm (zm (zc 27) (zm v1 v1)) (zs v0 v1)) (zm (zc 4) (zm (zm v0 v0) v0)))
      (zn LHS) rfl
  rw [e, m]
  rfl

/-- Equality forces the critical point: for `a > 0, x ≥ 0`, equality implies `3x = 2a`. -/
theorem tusi_crit_of_eq {a x : Int} (ha : 0 < a) (hx : 0 ≤ x)
    (h : 27 * (x * x) * (a - x) = 4 * (a * a * a)) : 3 * x = 2 * a := by
  have m := tusi_master a x
  rw [h, zsub_self] at m
  have hpos : 0 < 3 * x + a := by
    show Int.NonNeg ((3 * x + a) - (0 + 1))
    have e : (3 * x + a) - (0 + 1) = 3 * x + (a - (0 + 1)) :=
      zring_eq (env2 a x) (zs (za (zm (zc 3) v1) v0) (za (zc 0) (zc 1)))
        (za (zm (zc 3) v1) (zs v0 (za (zc 0) (zc 1)))) rfl
    rw [e]
    have ha' : Int.NonNeg (a - (0 + 1)) := ha
    exact nonneg_add (nonneg_mul (Int.NonNeg.mk 3) (nonneg_of_zero_le hx)) ha'
  have hne : (3 * x + a) ≠ 0 := zne_of_gt hpos
  apply zeq_of_sub_eq_zero
  match decEq (3 * x - 2 * a) 0 with
  | isTrue h0 => exact h0
  | isFalse hd => exact absurd m.symm (zmul_ne_zero_of_ne_zero (zmul_ne_zero_of_ne_zero hd hd) hne)

/-- Cleared quadratic tangency margin: if `3x = 2a + d` then the gap is `d^2 (3a + d)`. -/
theorem tusi_margin (a x d : Int) (h : 3 * x = 2 * a + d) :
    4 * (a * a * a) - 27 * (x * x) * (a - x) = d * d * (3 * a + d) := by
  rw [tusi_master, h]
  exact zring_eq (env2 a d)
    (zm (zm (zs (za (zm (zc 2) v0) v1) (zm (zc 2) v0)) (zs (za (zm (zc 2) v0) v1) (zm (zc 2) v0)))
      (za (za (zm (zc 2) v0) v1) v0))
    (zm (zm v1 v1) (za (zm (zc 3) v0) v1)) rfl

/-- Uncleared margin at `x = 2a/3 + δ`, scaled by 27: `27 · gap = 27 · 27 (a δ^2 + δ^3)` with `3δ = d`. -/
theorem tusi_margin_delta (a δ : Int) :
    (3 * δ) * (3 * δ) * (3 * a + 3 * δ) = 27 * (a * δ * δ + δ * δ * δ) :=
  zring_eq (env2 a δ)
    (zm (zm (zm (zc 3) v1) (zm (zc 3) v1)) (za (zm (zc 3) v0) (zm (zc 3) v1)))
    (zm (zc 27) (za (zm (zm v0 v1) v1) (zm (zm v1 v1) v1))) rfl

/-- Discriminant factor: for `0 < c` and `27c < 4a^3`, `c (4a^3 - 27c) > 0`. -/
theorem tusi_discriminant_pos {a c : Int} (hc : 0 < c) (h : 27 * c < 4 * (a * a * a)) :
    0 < c * (4 * (a * a * a) - 27 * c) :=
  zmul_pos_of_pos hc (zsub_pos_of_lt h)

/-- Duality `x ↔ a - x`: `x^2 (a - x)` equals `y (a - y)^2` at `y = a - x`. -/
theorem tusi_duality (a x : Int) :
    x * x * (a - x) = (a - x) * (a - (a - x)) * (a - (a - x)) :=
  zring_eq (env2 a x) (zm (zm v1 v1) (zs v0 v1))
    (zm (zm (zs v0 v1) (zs v0 (zs v0 v1))) (zs v0 (zs v0 v1))) rfl

/-- The cubic `x^3 + c = a x^2` is equivalent to `x^2 (a - x) = c` (forward). -/
theorem tusi_form_fwd {a x c : Int} (h : x * x * x + c = a * (x * x)) : x * x * (a - x) = c :=
  zeq_of_comb1 (k := -1) h
    (zring_eq (env3 a x c) (zs (zm (zm v1 v1) (zs v0 v1)) v2)
      (zm (zc (-1)) (zs (za (zm (zm v1 v1) v1) v2) (zm v0 (zm v1 v1)))) rfl)

/-- The cubic `x^3 + c = a x^2` is equivalent to `x^2 (a - x) = c` (backward). -/
theorem tusi_form_bwd {a x c : Int} (h : x * x * (a - x) = c) : x * x * x + c = a * (x * x) :=
  zeq_of_comb1 (k := -1) h
    (zring_eq (env3 a x c) (zs (za (zm (zm v1 v1) v1) v2) (zm v0 (zm v1 v1)))
      (zm (zc (-1)) (zs (zm (zm v1 v1) (zs v0 v1)) v2)) rfl)

/-- Exact witness of the maximum: `a = 3, x = 2` gives `27 · 4 · 1 = 4 · 27`. -/
theorem tusi_witness_max : (27 : Int) * (2 * 2) * (3 - 2) = 4 * (3 * 3 * 3) := rfl

/-- Paired roots either side of `2a/3`: `a = 7, c = 36` has roots `3 < 14/3 < 6`. -/
theorem tusi_witness_pair :
    (3 : Int) * 3 * (7 - 3) = 36 ∧ (6 : Int) * 6 * (7 - 6) = 36 ∧
      (3 : Int) * 3 < 2 * 7 ∧ (2 : Int) * 7 < 3 * 6 ∧ (27 : Int) * 36 < 4 * (7 * 7 * 7) :=
  ⟨rfl, rfl, Int.NonNeg.mk 4, Int.NonNeg.mk 3, Int.NonNeg.mk 399⟩

end HaythamTusi
