/-
SPDX-License-Identifier: Apache-2.0
Bridge lemmas on top of the axiom-free core: natural-number identities checked
through the reflective `Int` polynomial normaliser, power expressions, linear
combinations of hypotheses, and non-negativity in `Int`.
-/
import HaythamTusi.Core

namespace HaythamTusi

/-! ## Powers inside `ZExpr`

`zpow e k` unfolds exactly as `Nat.pow` and `Int.pow` do (`b ^ 0 = 1`,
`b ^ (k + 1) = b ^ k * b`), so `evalExpr` of it is definitionally the power. -/

def zpow (e : ZExpr) : Nat → ZExpr
  | 0 => zc 1
  | k + 1 => zm (zpow e k) e

/-! ## Natural-number identities via the `Int` normaliser -/

theorem nat_of_int_eq {a b : Nat} (h : Int.ofNat a = Int.ofNat b) : a = b :=
  Int.ofNat.inj h

/-- A `Nat` identity follows when both sides cast to the evaluations of two
`ZExpr` terms with equal normal forms. -/
theorem nring {a b : Nat} (env : Nat → Int) (e1 e2 : ZExpr)
    (ha : Int.ofNat a = evalExpr env e1) (hb : Int.ofNat b = evalExpr env e2)
    (h : normExpr e1 = normExpr e2) : a = b := by
  apply nat_of_int_eq
  rw [ha, hb]
  exact zring_eq env e1 e2 h

theorem nat_sub_self_af (n : Nat) : n - n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.succ_sub_succ_eq_sub, ih]

/-! ## Linear combinations of hypotheses in `Int` -/

theorem zeq_of_comb1 {G1 G2 H1 H2 k : Int} (h : H1 = H2)
    (hid : G1 - G2 = k * (H1 - H2)) : G1 = G2 := by
  rw [h, zsub_self, zmul_zero] at hid
  exact zeq_of_sub_eq_zero hid

theorem zeq_of_comb3 {G1 G2 A1 A2 B1 B2 C1 C2 k1 k2 k3 : Int}
    (ha : A1 = A2) (hb : B1 = B2) (hc : C1 = C2)
    (hid : G1 - G2 = k1 * (A1 - A2) + k2 * (B1 - B2) + k3 * (C1 - C2)) : G1 = G2 := by
  rw [ha, hb, hc, zsub_self, zsub_self, zsub_self, zmul_zero, zmul_zero, zmul_zero,
    zadd_zero, zadd_zero] at hid
  exact zeq_of_sub_eq_zero hid

/-! ## Non-negativity in `Int` (`a ≤ b` unfolds to `Int.NonNeg (b - a)`) -/

theorem nonneg_of_zero_le {a : Int} (h : 0 ≤ a) : Int.NonNeg a := by
  have h' : Int.NonNeg (a - 0) := h
  rw [zsub_zero] at h'
  exact h'

theorem zero_le_of_nonneg {a : Int} (h : Int.NonNeg a) : 0 ≤ a := by
  show Int.NonNeg (a - 0)
  rw [zsub_zero]
  exact h

theorem nonneg_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) : Int.NonNeg (a + b) := by
  cases ha with
  | mk m => cases hb with
    | mk k => exact Int.NonNeg.mk (m + k)

theorem nonneg_mul {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) : Int.NonNeg (a * b) := by
  cases ha with
  | mk m => cases hb with
    | mk k => exact Int.NonNeg.mk (m * k)

theorem nonneg_ofNat (m : Nat) : Int.NonNeg (Int.ofNat m) := Int.NonNeg.mk m

theorem nonneg_self_mul (b : Int) : Int.NonNeg (b * b) := by
  cases b with
  | ofNat m => exact Int.NonNeg.mk (m * m)
  | negSucc m => exact Int.NonNeg.mk ((m + 1) * (m + 1))

theorem nonneg_of_eq_ofNat {a : Int} (h : Int.NonNeg a) : ∃ m : Nat, a = Int.ofNat m := by
  cases h with
  | mk m => exact ⟨m, rfl⟩

theorem zsub_pos_of_lt {u v : Int} (h : u < v) : 0 < v - u := by
  show Int.NonNeg ((v - u) - (0 + 1))
  have e : (v - u) - (0 + 1) = v - (u + 1) :=
    zring_eq (env2 u v) (zs (zs v1 v0) (za (zc 0) (zc 1))) (zs v1 (za v0 (zc 1))) rfl
  rw [e]
  exact h

theorem zlt_of_sub_pos {u v : Int} (h : 0 < v - u) : u < v := by
  show Int.NonNeg (v - (u + 1))
  have h' : Int.NonNeg ((v - u) - (0 + 1)) := h
  have e : (v - u) - (0 + 1) = v - (u + 1) :=
    zring_eq (env2 u v) (zs (zs v1 v0) (za (zc 0) (zc 1))) (zs v1 (za v0 (zc 1))) rfl
  rw [e] at h'
  exact h'

theorem ofNat_succ_ne_zero (k : Nat) : Int.ofNat (k + 1) ≠ 0 :=
  fun h => Nat.noConfusion (Int.ofNat.inj h)

end HaythamTusi
