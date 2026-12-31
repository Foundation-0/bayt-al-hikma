/-
SPDX-License-Identifier: Apache-2.0
Ibn al-Haytham's power sums (Maqāla fī misāḥat al-mujassam al-mukāfiʾ, c. 1020 CE).

* `powSum m n = 1^m + 2^m + ... + n^m`.
* The telescoping identity `(n + 1) S_m(n) = S_{m+1}(n) + Σ_{p=1}^{n} S_m(p)`,
  proved for every `m` and `n` by induction on `n`.
* Closed forms for `m = 0, 1, 2, 3, 4`.
* The discrete pinching behind the paraboloid volume `8/15` of the cylinder:
  `30 L(n) + 15 n^4 + n = 16 n^5`, hence `30 L(n) < 16 n^5 < 30 U(n)`, where
  `L(n) = Σ_{i=1}^{n} (n^2 - i^2)^2` and `U(n) = Σ_{i=0}^{n-1} (n^2 - i^2)^2`.
-/
import HaythamTusi.Bridge

namespace HaythamTusi

/-- `powSum m n = Σ_{k=1}^{n} k^m`. -/
def powSum (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => powSum m n + (n + 1) ^ m

/-- `cumPowSum m n = Σ_{p=1}^{n} S_m(p)`. -/
def cumPowSum (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumPowSum m n + powSum m (n + 1)

/-! ## Ibn al-Haytham's telescoping identity -/

/-- `(n + 1) · S_m(n) = S_{m+1}(n) + Σ_{p=1}^{n} S_m(p)` for all `m, n`. -/
theorem haytham_telescoping (m n : Nat) :
    (n + 1) * powSum m n = powSum (m + 1) n + cumPowSum m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (n + 1 + 1) * (powSum m n + (n + 1) ^ m) =
        (powSum (m + 1) n + (n + 1) ^ m * (n + 1)) + (cumPowSum m n + (powSum m n + (n + 1) ^ m))
      -- atoms: v0 = n, v1 = S_m(n), v2 = (n+1)^m, v3 = S_{m+1}(n), v4 = cumulative sum
      have e1 : (powSum (m + 1) n + (n + 1) ^ m * (n + 1)) + (cumPowSum m n + (powSum m n + (n + 1) ^ m)) =
          (powSum (m + 1) n + cumPowSum m n) + ((n + 1) ^ m * (n + 1) + powSum m n + (n + 1) ^ m) :=
        nring (env5 (Int.ofNat n) (Int.ofNat (powSum m n)) (Int.ofNat ((n + 1) ^ m))
            (Int.ofNat (powSum (m + 1) n)) (Int.ofNat (cumPowSum m n)))
          (za (za v3 (zm v2 (za v0 (zc 1)))) (za v4 (za v1 v2)))
          (za (za v3 v4) (za (za (zm v2 (za v0 (zc 1))) v1) v2)) rfl rfl rfl
      rw [e1, ← ih]
      exact nring (env5 (Int.ofNat n) (Int.ofNat (powSum m n)) (Int.ofNat ((n + 1) ^ m))
            (Int.ofNat (powSum (m + 1) n)) (Int.ofNat (cumPowSum m n)))
          (zm (za (za v0 (zc 1)) (zc 1)) (za v1 v2))
          (za (zm (za v0 (zc 1)) v1) (za (za (zm v2 (za v0 (zc 1))) v1) v2)) rfl rfl rfl

/-! ## Closed forms for `m = 0, 1, 2, 3, 4` -/

theorem closed_step {c s b L R : Nat} (ih : c * s = L) (h : L + c * b = R) :
    c * (s + b) = R := by
  rw [Nat.mul_add, ih, h]

theorem closed_step_add {c s b Q L Q' R' : Nat} (ih : c * s + Q = L)
    (h : L + c * b + Q' = R' + Q) : c * (s + b) + Q' = R' := by
  apply nat_add_right_cancel_af (k := Q)
  rw [← h, ← ih]
  exact nring (env5 (Int.ofNat c) (Int.ofNat s) (Int.ofNat b) (Int.ofNat Q) (Int.ofNat Q'))
    (za (za (zm v0 (za v1 v2)) v4) v3) (za (za (za (zm v0 v1) v3) (zm v0 v2)) v4) rfl rfl rfl

private def N1 : ZExpr := za v0 (zc 1)
private def N2 : ZExpr := za (za v0 (zc 1)) (zc 1)

/-- `S_0(n) = n`. -/
theorem powSum_zero_closed (n : Nat) : powSum 0 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show powSum 0 n + (n + 1) ^ 0 = n + 1
      rw [ih]
      rfl

/-- `2 S_1(n) = n (n + 1)`. -/
theorem powSum_one_closed (n : Nat) : 2 * powSum 1 n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show 2 * (powSum 1 n + (n + 1) ^ 1) = (n + 1) * (n + 1 + 1)
      exact closed_step ih (nring (env1 (Int.ofNat n))
        (za (zm v0 N1) (zm (zc 2) (zpow N1 1))) (zm N1 N2) rfl rfl rfl)

/-- `6 S_2(n) = n (n + 1) (2n + 1)`. -/
theorem powSum_two_closed (n : Nat) : 6 * powSum 2 n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show 6 * (powSum 2 n + (n + 1) ^ 2) = (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1)
      exact closed_step ih (nring (env1 (Int.ofNat n))
        (za (zm (zm v0 N1) (za (zm (zc 2) v0) (zc 1))) (zm (zc 6) (zpow N1 2)))
        (zm (zm N1 N2) (za (zm (zc 2) N1) (zc 1))) rfl rfl rfl)

/-- `4 S_3(n) = n^2 (n + 1)^2`. -/
theorem powSum_three_closed (n : Nat) : 4 * powSum 3 n = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show 4 * (powSum 3 n + (n + 1) ^ 3) = (n + 1) ^ 2 * (n + 1 + 1) ^ 2
      exact closed_step ih (nring (env1 (Int.ofNat n))
        (za (zm (zpow v0 2) (zpow N1 2)) (zm (zc 4) (zpow N1 3)))
        (zm (zpow N1 2) (zpow N2 2)) rfl rfl rfl)

/-- Subtraction-free form: `30 S_4(n) + n(n+1)(2n+1) = n(n+1)(2n+1)(3n^2 + 3n)`. -/
theorem powSum_four_closed_add (n : Nat) :
    30 * powSum 4 n + n * (n + 1) * (2 * n + 1) = n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show 30 * (powSum 4 n + (n + 1) ^ 4) + (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) =
        (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) * (3 * (n + 1) ^ 2 + 3 * (n + 1))
      exact closed_step_add ih (nring (env1 (Int.ofNat n))
        (za (za (zm (zm (zm v0 N1) (za (zm (zc 2) v0) (zc 1)))
                    (za (zm (zc 3) (zpow v0 2)) (zm (zc 3) v0)))
                (zm (zc 30) (zpow N1 4)))
            (zm (zm N1 N2) (za (zm (zc 2) N1) (zc 1))))
        (za (zm (zm (zm N1 N2) (za (zm (zc 2) N1) (zc 1)))
                (za (zm (zc 3) (zpow N1 2)) (zm (zc 3) N1)))
            (zm (zm v0 N1) (za (zm (zc 2) v0) (zc 1)))) rfl rfl rfl)

/-- `30 S_4(n) = n (n + 1) (2n + 1) (3n^2 + 3n - 1)` over `Int`. -/
theorem powSum_four_closed (n : Nat) :
    (30 : Int) * Int.ofNat (powSum 4 n) =
      Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) *
        (3 * Int.ofNat n ^ 2 + 3 * Int.ofNat n - 1) := by
  have h : (30 : Int) * Int.ofNat (powSum 4 n) + Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) =
      Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) * (3 * Int.ofNat n ^ 2 + 3 * Int.ofNat n) :=
    congrArg Int.ofNat (powSum_four_closed_add n)
  refine zeq_of_comb1 (k := 1) h ?_
  exact zring_eq (env2 (Int.ofNat n) (Int.ofNat (powSum 4 n)))
    (zs (zm (zc 30) v1)
      (zm (zm (zm v0 (za v0 (zc 1))) (za (zm (zc 2) v0) (zc 1)))
        (zs (za (zm (zc 3) (zpow v0 2)) (zm (zc 3) v0)) (zc 1))))
    (zm (zc 1)
      (zs (za (zm (zc 30) v1) (zm (zm v0 (za v0 (zc 1))) (za (zm (zc 2) v0) (zc 1))))
        (zm (zm (zm v0 (za v0 (zc 1))) (za (zm (zc 2) v0) (zc 1)))
          (za (zm (zc 3) (zpow v0 2)) (zm (zc 3) v0))))) rfl

/-- For `n = k + 1`: `30 S_4(k + 1) = (k + 1)(k + 2)(2k + 3)(3k^2 + 9k + 5)` in `Nat`. -/
theorem powSum_four_closed_succ (k : Nat) :
    30 * powSum 4 (k + 1) = (k + 1) * (k + 2) * (2 * k + 3) * (3 * k ^ 2 + 9 * k + 5) := by
  apply nat_add_right_cancel_af (k := (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1))
  rw [powSum_four_closed_add (k + 1)]
  exact nring (env1 (Int.ofNat k))
    (zm (zm (zm N1 N2) (za (zm (zc 2) N1) (zc 1))) (za (zm (zc 3) (zpow N1 2)) (zm (zc 3) N1)))
    (za (zm (zm (zm N1 (za v0 (zc 2))) (za (zm (zc 2) v0) (zc 3)))
          (za (za (zm (zc 3) (zpow v0 2)) (zm (zc 9) v0)) (zc 5)))
        (zm (zm N1 N2) (za (zm (zc 2) N1) (zc 1)))) rfl rfl rfl

/-! ## The paraboloid: discrete pinching towards `8/15`

Ibn al-Haytham sliced the solid into `n` discs whose radii squared are
`n^2 - i^2` (in units of the slice), so the solid is pinched between
`L(n) = Σ_{i=1}^{n} (n^2 - i^2)^2` and `U(n) = Σ_{i=0}^{n-1} (n^2 - i^2)^2`,
while the circumscribing cylinder contributes `n · n^4 = n^5`. -/

/-- `parabSlices N k = Σ_{i=1}^{k} (N^2 - i^2)^2`. -/
def parabSlices (N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => parabSlices N k + (N ^ 2 - (k + 1) ^ 2) ^ 2

/-- `parabUpperSlices N k = Σ_{i=0}^{k-1} (N^2 - i^2)^2`. -/
def parabUpperSlices (N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => parabUpperSlices N k + (N ^ 2 - k ^ 2) ^ 2

/-- Lower (inscribed) sum `L(n) = Σ_{i=1}^{n} (n^2 - i^2)^2`. -/
def parabLower (n : Nat) : Nat := parabSlices n n

/-- Upper (circumscribed) sum `U(n) = Σ_{i=0}^{n-1} (n^2 - i^2)^2`. -/
def parabUpper (n : Nat) : Nat := parabUpperSlices n n

theorem slice_identity_aux (a u w : Nat) (h : u + a = w) :
    a ^ 2 + 2 * w * u = w ^ 2 + u ^ 2 := by
  rw [← h]
  exact nring (env2 (Int.ofNat a) (Int.ofNat u))
    (za (zpow v0 2) (zm (zm (zc 2) (za v1 v0)) v1)) (za (zpow (za v1 v0) 2) (zpow v1 2)) rfl rfl rfl

/-- One slice: `(N^2 - i^2)^2 + 2 N^2 i^2 = N^4 + i^4` whenever `i ≤ N`. -/
theorem slice_identity (N i : Nat) (hi : i ≤ N) :
    (N ^ 2 - i ^ 2) ^ 2 + 2 * N ^ 2 * i ^ 2 = N ^ 4 + i ^ 4 := by
  have hle : i ^ 2 ≤ N ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 1) hi) hi
  have hsum : i ^ 2 + (N ^ 2 - i ^ 2) = N ^ 2 := nat_add_sub_of_le_af hle
  have h4N : N ^ 4 = (N ^ 2) ^ 2 :=
    nring (env1 (Int.ofNat N)) (zpow v0 4) (zpow (zpow v0 2) 2) rfl rfl rfl
  have h4i : i ^ 4 = (i ^ 2) ^ 2 :=
    nring (env1 (Int.ofNat i)) (zpow v0 4) (zpow (zpow v0 2) 2) rfl rfl rfl
  rw [h4N, h4i]
  exact slice_identity_aux (N ^ 2 - i ^ 2) (i ^ 2) (N ^ 2) hsum

/-- `Σ_{i=1}^{k} (N^2 - i^2)^2 + 2 N^2 S_2(k) = k N^4 + S_4(k)` for `k ≤ N`. -/
theorem parabSlices_sum (N k : Nat) (hk : k ≤ N) :
    parabSlices N k + 2 * N ^ 2 * powSum 2 k = k * N ^ 4 + powSum 4 k := by
  induction k with
  | zero => exact (Nat.zero_mul (N ^ 4)).symm
  | succ k ih =>
      have ih' := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hs := slice_identity N (k + 1) hk
      show (parabSlices N k + (N ^ 2 - (k + 1) ^ 2) ^ 2) + 2 * N ^ 2 * (powSum 2 k + (k + 1) ^ 2) =
        (k + 1) * N ^ 4 + (powSum 4 k + (k + 1) ^ 4)
      -- atoms: v0 = P, v1 = slice, v2 = S2, v3 = S4, v4 = N^2, v5 = N^4, v6 = (k+1)^2, v7 = (k+1)^4, v8 = k
      have e1 : (parabSlices N k + (N ^ 2 - (k + 1) ^ 2) ^ 2) + 2 * N ^ 2 * (powSum 2 k + (k + 1) ^ 2) =
          (parabSlices N k + 2 * N ^ 2 * powSum 2 k) + ((N ^ 2 - (k + 1) ^ 2) ^ 2 + 2 * N ^ 2 * (k + 1) ^ 2) :=
        nring (env9 (Int.ofNat (parabSlices N k)) (Int.ofNat ((N ^ 2 - (k + 1) ^ 2) ^ 2))
            (Int.ofNat (powSum 2 k)) (Int.ofNat (powSum 4 k)) (Int.ofNat (N ^ 2)) (Int.ofNat (N ^ 4))
            (Int.ofNat ((k + 1) ^ 2)) (Int.ofNat ((k + 1) ^ 4)) (Int.ofNat k))
          (za (za v0 v1) (zm (zm (zc 2) v4) (za v2 v6)))
          (za (za v0 (zm (zm (zc 2) v4) v2)) (za v1 (zm (zm (zc 2) v4) v6))) rfl rfl rfl
      rw [e1, ih', hs]
      exact nring (env9 (Int.ofNat (parabSlices N k)) (Int.ofNat ((N ^ 2 - (k + 1) ^ 2) ^ 2))
            (Int.ofNat (powSum 2 k)) (Int.ofNat (powSum 4 k)) (Int.ofNat (N ^ 2)) (Int.ofNat (N ^ 4))
            (Int.ofNat ((k + 1) ^ 2)) (Int.ofNat ((k + 1) ^ 4)) (Int.ofNat k))
          (za (za (zm v8 v5) v3) (za v5 v7))
          (za (zm (za v8 (zc 1)) v5) (za v3 v7)) rfl rfl rfl

/-- The exact pinching identity: `30 L(n) + 15 n^4 + n = 16 n^5`. -/
theorem parab_lower_identity (n : Nat) :
    30 * parabLower n + 15 * n ^ 4 + n = 16 * n ^ 5 := by
  have h1 : Int.ofNat (parabLower n) + 2 * Int.ofNat n ^ 2 * Int.ofNat (powSum 2 n) =
      Int.ofNat n * Int.ofNat n ^ 4 + Int.ofNat (powSum 4 n) :=
    congrArg Int.ofNat (parabSlices_sum n n (Nat.le_refl n))
  have h2 : (6 : Int) * Int.ofNat (powSum 2 n) = Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) :=
    congrArg Int.ofNat (powSum_two_closed n)
  have h3 := powSum_four_closed n
  apply nat_of_int_eq
  show (30 : Int) * Int.ofNat (parabLower n) + 15 * Int.ofNat n ^ 4 + Int.ofNat n = 16 * Int.ofNat n ^ 5
  refine zeq_of_comb3 (k1 := 30) (k2 := -10 * Int.ofNat n ^ 2) (k3 := 1) h1 h2 h3 ?_
  -- atoms: v0 = n, v1 = L, v2 = S2, v3 = S4
  exact zring_eq (env4 (Int.ofNat n) (Int.ofNat (parabLower n)) (Int.ofNat (powSum 2 n)) (Int.ofNat (powSum 4 n)))
    (zs (za (za (zm (zc 30) v1) (zm (zc 15) (zpow v0 4))) v0) (zm (zc 16) (zpow v0 5)))
    (za (za
      (zm (zc 30) (zs (za v1 (zm (zm (zc 2) (zpow v0 2)) v2)) (za (zm v0 (zpow v0 4)) v3)))
      (zm (zm (zc (-10)) (zpow v0 2))
        (zs (zm (zc 6) v2) (zm (zm v0 (za v0 (zc 1))) (za (zm (zc 2) v0) (zc 1))))))
      (zm (zc 1)
        (zs (zm (zc 30) v3)
          (zm (zm (zm v0 (za v0 (zc 1))) (za (zm (zc 2) v0) (zc 1)))
            (zs (za (zm (zc 3) (zpow v0 2)) (zm (zc 3) v0)) (zc 1)))))) rfl

theorem parabUpperSlices_succ (N k : Nat) :
    parabUpperSlices N (k + 1) = N ^ 4 + parabSlices N k := by
  induction k with
  | zero =>
      show 0 + (N ^ 2 - 0 ^ 2) ^ 2 = N ^ 4 + 0
      exact nring (env1 (Int.ofNat N)) (za (zc 0) (zpow (zpow v0 2) 2)) (za (zpow v0 4) (zc 0))
        rfl rfl rfl
  | succ k ih =>
      show parabUpperSlices N (k + 1) + (N ^ 2 - (k + 1) ^ 2) ^ 2 =
        N ^ 4 + (parabSlices N k + (N ^ 2 - (k + 1) ^ 2) ^ 2)
      rw [ih, Nat.add_assoc]

/-- `U(n) = n^4 + L(n)`: the `i = 0` slice is `n^4` and the `i = n` slice vanishes. -/
theorem parab_upper_eq (n : Nat) : parabUpper n = n ^ 4 + parabLower n := by
  cases n with
  | zero => rfl
  | succ k =>
      show parabUpperSlices (k + 1) (k + 1) = (k + 1) ^ 4 + parabSlices (k + 1) (k + 1)
      rw [parabUpperSlices_succ]
      show (k + 1) ^ 4 + parabSlices (k + 1) k =
        (k + 1) ^ 4 + (parabSlices (k + 1) k + ((k + 1) ^ 2 - (k + 1) ^ 2) ^ 2)
      rw [nat_sub_self_af]
      rfl

theorem lt_of_add_eq_add {X Y a c : Nat} (h : X + a = Y + c) (hac : a < c) : Y < X := by
  cases nat_lt_or_ge_af Y X with
  | inl hlt => exact hlt
  | inr hle =>
      have hcon : X + a < Y + c := nat_lt_add_both_af' hle hac
      rw [h] at hcon
      exact False.elim (Nat.lt_irrefl _ hcon)
where
  nat_lt_add_both_af' {X Y a c : Nat} (h1 : X ≤ Y) (h2 : a < c) : X + a < Y + c := by
    rw [Nat.add_comm X a, Nat.add_comm Y c]
    exact nat_lt_add_both_af h2 h1

theorem n_lt_fifteen_pow4 (k : Nat) : k + 1 < 15 * (k + 1) ^ 4 := by
  have e : 15 * (k + 1) ^ 4 = (k + 1) + ((15 * k ^ 4 + 60 * k ^ 3 + 90 * k ^ 2 + 59 * k + 13) + 1) :=
    nring (env1 (Int.ofNat k)) (zm (zc 15) (zpow N1 4))
      (za N1 (za (za (za (za (za (zm (zc 15) (zpow v0 4)) (zm (zc 60) (zpow v0 3)))
        (zm (zc 90) (zpow v0 2))) (zm (zc 59) v0)) (zc 13)) (zc 1))) rfl rfl rfl
  rw [e]
  exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)

/-- Lower bound of the pinching: `30 L(n) < 16 n^5` (i.e. `L(n) / n^5 < 8/15`) for `n ≥ 1`. -/
theorem parab_lower_lt (n : Nat) (hn : 1 ≤ n) : 30 * parabLower n < 16 * n ^ 5 := by
  rw [← parab_lower_identity n, Nat.add_assoc]
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le hn (Nat.le_add_left n (15 * n ^ 4)))

/-- Upper bound of the pinching: `16 n^5 < 30 U(n)` (i.e. `8/15 < U(n) / n^5`) for `n ≥ 1`. -/
theorem parab_upper_gt (n : Nat) (hn : 1 ≤ n) : 16 * n ^ 5 < 30 * parabUpper n := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ k =>
      rw [parab_upper_eq]
      apply lt_of_add_eq_add (a := k + 1) (c := 15 * (k + 1) ^ 4) _ (n_lt_fifteen_pow4 k)
      rw [← parab_lower_identity (k + 1)]
      exact nring (env3 (Int.ofNat k) (Int.ofNat (parabLower (k + 1))) (Int.ofNat ((k + 1) ^ 4)))
        (za (zm (zc 30) (za v2 v1)) N1) (za (za (za (zm (zc 30) v1) (zm (zc 15) v2)) N1) (zm (zc 15) v2))
        rfl rfl rfl

/-- The gap between the two sums is exactly one cylinder slice: `U(n) - L(n) = n^4`,
so relative to the cylinder `n^5` it is `1/n`. -/
theorem parab_gap (n : Nat) : parabUpper n = parabLower n + n ^ 4 := by
  rw [parab_upper_eq, Nat.add_comm]

end HaythamTusi
