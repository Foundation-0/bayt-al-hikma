/-
  F0BaytC1Unify/C2Bridge.lean

  Convergence C2 Exact-Operator Unification & Sharp Obstruction Boundaries
  (Pure-Init Lean 4.36.0, LITERAL ZERO AXIOMS `[]` on every public theorem).

  Unifies the typed norm/adjoint law `||T x||^2 = s * ||x||^2 + boundary` and
  `<T x, y> = <x, T^* y>` across five exact operator families:
    1. Unilateral Shift Operators on arbitrary-length `List Int` (`continuum` ShiftSequenceOperator)
    2. Spherical Tusi Rotation Operator (`bayt-al-hikma` HeritageExactOperators)
    3. 4-Point Real DFT & 4D/16D Walsh-Hadamard Operators
    4. Flux-Helicity 6x6 Orthogonal Projectors & Self-Adjoint VJP,
       proved universally over ALL Pythagorean quadruples `kx^2 + ky^2 + kz^2 = D^2` via
       zero-axiom 3D BAC-CAB (`k × (k × u) = (k·u)k - ||k||^2 u`) & scalar triple product
    5. Sharp C2 Obstructions (NO_FORCED_BRIDGE):
       - Skew-Hadamard 4x4 orthogonal matrix `U^T U = 4I`, `U ≠ U^T`, `U^2 ≠ 4I`
       - Non-Pythagorean wavevector `k = (1, 1, 1), D = 2` Flux-Helicity projector breakdown
-/

import F0BaytC1Unify.IntRingNorm

namespace F0BaytC1Unify

-- ============================================================================
-- 1. Unilateral Shift Adjoint, Isometry, Contraction & Obstruction (`List Int`)
-- ============================================================================

def rshift (xs : List Int) : List Int := 0 :: xs

def lshift : List Int → List Int
  | [] => []
  | _ :: xs => xs

def head0 : List Int → Int
  | [] => 0
  | x :: _ => x

def listDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDot xs ys

def listNormSq (xs : List Int) : Int := listDot xs xs

private theorem listDot_nil_right : ∀ xs : List Int, listDot xs [] = 0
  | [] => rfl
  | _ :: _ => rfl

/-- Exact Shift Adjoint Law (`<R x, y> = <x, L y>`) for ALL `xs ys : List Int`. -/
theorem c2_shift_adjoint (xs ys : List Int) :
    listDot (rshift xs) ys = listDot xs (lshift ys) := by
  cases ys with
  | nil =>
    change 0 = listDot xs []
    exact (listDot_nil_right xs).symm
  | cons y ys' =>
    change 0 * y + listDot xs ys' = listDot xs ys'
    rw [z_zero_mul, z_zero_add]

/-- Right Shift Exact Isometry (`||R x||^2 = ||x||^2`) for ALL `xs : List Int`. -/
theorem c2_rshift_isometry (xs : List Int) :
    listNormSq (rshift xs) = listNormSq xs := by
  unfold listNormSq
  change 0 * 0 + listDot xs xs = listDot xs xs
  rw [z_zero_mul, z_zero_add]

/-- Left Shift Exact Contraction Identity (`||L x||^2 + x_0^2 = ||x||^2`) for ALL `xs : List Int`. -/
theorem c2_lshift_contraction (xs : List Int) :
    listNormSq (lshift xs) + head0 xs * head0 xs = listNormSq xs := by
  cases xs with
  | nil => rfl
  | cons x xs' =>
    unfold listNormSq
    change listDot xs' xs' + x * x = x * x + listDot xs' xs'
    exact z_add_comm (listDot xs' xs') (x * x)

/-- One-Sided Inverse Identity: `L ∘ R = id`. -/
theorem c2_lshift_rshift_id (xs : List Int) : lshift (rshift xs) = xs := rfl

/-- Sharp C2 Obstruction (F1): `R ∘ L ≠ id` and `L` is NOT an isometry whenever `x ≠ 0`. -/
theorem c2_rshift_lshift_non_id_obstruction (x : Int) (hx : x ≠ 0) :
    rshift (lshift [x]) ≠ [x] ∧ listNormSq (lshift [x]) < listNormSq [x] := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 : head0 (rshift (lshift [x])) = head0 [x] := congrArg head0 heq
    change (0 : Int) = x at h0
    exact hx h0.symm
  · change (0 : Int) < x * x + 0
    rw [z_add_zero]
    exact z_sq_pos_of_ne_zero x hx

-- ============================================================================
-- 2. Spherical Tusi Rotation Norm Conservation, Adjoint & Hippopede Obstruction
-- ============================================================================

/-- Universal Tusi Rotation Norm Conservation (`c^2 + s^2 = D^2 → ||R v||^2 + (D z)^2 = D^2 ||v||^2`). -/
theorem c2_tusi_rotation_norm_preserved (x y z c s D : Int)
    (hcs : c * c + s * s = D * D) :
    (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) + (D * z) * (D * z) =
      (D * D) * (x * x + y * y + z * z) := by
  have h1 : (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) =
      (c * c + s * s) * (x * x + y * y) := by
    let ec := ZExpr.var 0; let es := ZExpr.var 1; let ex := ZExpr.var 2; let ey := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [c, s, x, y]
      ((ec * ex - es * ey) * (ec * ex - es * ey) + (es * ex + ec * ey) * (es * ex + ec * ey))
      ((ec * ec + es * es) * (ex * ex + ey * ey)) rfl
  rw [h1, hcs]
  let eD := ZExpr.var 0; let ex := ZExpr.var 1; let ey := ZExpr.var 2; let ez := ZExpr.var 3
  exact zpoly_eq_of_znorm_eq [D, x, y, z]
    ((eD * eD) * (ex * ex + ey * ey) + (eD * ez) * (eD * ez))
    ((eD * eD) * (ex * ex + ey * ey + ez * ez)) rfl

/-- Exact Adjoint of Tusi Planar/Spherical Rotation (`R(c, s)^T = R(c, -s)`). -/
theorem c2_tusi_rotation_adjoint (x1 y1 z1 x2 y2 z2 c s D : Int) :
    (c * x1 - s * y1) * x2 + (s * x1 + c * y1) * y2 + (D * z1) * z2 =
      x1 * (c * x2 + s * y2) + y1 * (-s * x2 + c * y2) + z1 * (D * z2) := by
  have hxy : (c * x1 - s * y1) * x2 + (s * x1 + c * y1) * y2 =
      x1 * (c * x2 + s * y2) + y1 * (-s * x2 + c * y2) := by
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq [x1, y1, x2, y2, c, s]
      ((v 4 * v 0 - v 5 * v 1) * v 2 + (v 5 * v 0 + v 4 * v 1) * v 3)
      (v 0 * (v 4 * v 2 + v 5 * v 3) + v 1 * (-v 5 * v 2 + v 4 * v 3)) rfl
  have hz : (D * z1) * z2 = z1 * (D * z2) :=
    zpoly_eq_of_znorm_eq [D, z1, z2]
      ((ZExpr.var 0 * ZExpr.var 1) * ZExpr.var 2)
      (ZExpr.var 1 * (ZExpr.var 0 * ZExpr.var 2)) rfl
  rw [hxy, hz]

/-- Spherical Tusi Hippopede Curvature Obstruction (literal zero axioms `[]`). -/
theorem c2_tusi_hippopede_obstruction (D sa ca st ct : Int)
    (hsa : 0 < sa) (hca : ca < D) (hst : st ≠ 0) (hct : 0 < ct) :
    0 < 2 * sa * (D - ca) * (st * st) * ct := by
  have h1 : 0 < 2 * sa := z_mul_pos (z_pos_ofNat_succ 1) hsa
  have h2 : 0 < D - ca := z_sub_pos_of_lt hca
  have h3 : 0 < 2 * sa * (D - ca) := z_mul_pos h1 h2
  have h4 : 0 < st * st := z_sq_pos_of_ne_zero st hst
  have h5 : 0 < 2 * sa * (D - ca) * (st * st) := z_mul_pos h3 h4
  exact z_mul_pos h5 hct

-- ============================================================================
-- 3. 4-Point Real DFT & 4D / 16D Walsh-Hadamard Parseval & Self-Adjointness
-- ============================================================================

structure Vec4Z where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving Repr

structure Vec16Z where
  b0 : Vec4Z
  b1 : Vec4Z
  b2 : Vec4Z
  b3 : Vec4Z
  deriving Repr

def dot4 (u v : Vec4Z) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def normSq4 (v : Vec4Z) : Int := dot4 v v

def scale4 (s : Int) (v : Vec4Z) : Vec4Z :=
  ⟨s * v.x0, s * v.x1, s * v.x2, s * v.x3⟩

def add4 (u v : Vec4Z) : Vec4Z :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩

def sub4 (u v : Vec4Z) : Vec4Z :=
  ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3⟩

/-- Sylvester 4x4 Walsh-Hadamard operator `H_4` (`d = 2`). -/
def h4Mul (v : Vec4Z) : Vec4Z :=
  ⟨ v.x0 + v.x1 + v.x2 + v.x3
  , v.x0 - v.x1 + v.x2 - v.x3
  , v.x0 + v.x1 - v.x2 - v.x3
  , v.x0 - v.x1 - v.x2 + v.x3 ⟩

private theorem z_parallelogram (A B : Int) :
    (A + B) * (A + B) + (A - B) * (A - B) = 2 * (A * A + B * B) :=
  zpoly_eq_of_znorm_eq [A, B]
    ((ZExpr.var 0 + ZExpr.var 1) * (ZExpr.var 0 + ZExpr.var 1) +
     (ZExpr.var 0 - ZExpr.var 1) * (ZExpr.var 0 - ZExpr.var 1))
    (2 * (ZExpr.var 0 * ZExpr.var 0 + ZExpr.var 1 * ZExpr.var 1)) rfl

/-- Exact Integer Parseval Identity for 4-Point Real DFT (`s = 4`). -/
theorem c2_fourier4_parseval_int (v0 v1 v2 v3 : Int) :
    (v0 + v1 + v2 + v3) * (v0 + v1 + v2 + v3) +
    2 * ((v0 - v2) * (v0 - v2)) +
    2 * ((v1 - v3) * (v1 - v3)) +
    (v0 - v1 + v2 - v3) * (v0 - v1 + v2 - v3) =
    4 * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) := by
  have ha : v0 + v1 + v2 + v3 = (v0 + v2) + (v1 + v3) :=
    zpoly_eq_of_znorm_eq [v0, v1, v2, v3]
      (ZExpr.var 0 + ZExpr.var 1 + ZExpr.var 2 + ZExpr.var 3)
      ((ZExpr.var 0 + ZExpr.var 2) + (ZExpr.var 1 + ZExpr.var 3)) rfl
  have hb : v0 - v1 + v2 - v3 = (v0 + v2) - (v1 + v3) :=
    zpoly_eq_of_znorm_eq [v0, v1, v2, v3]
      (ZExpr.var 0 - ZExpr.var 1 + ZExpr.var 2 - ZExpr.var 3)
      ((ZExpr.var 0 + ZExpr.var 2) - (ZExpr.var 1 + ZExpr.var 3)) rfl
  rw [ha, hb]
  have hp1 := z_parallelogram (v0 + v2) (v1 + v3)
  have hp2 := z_parallelogram v0 v2
  have hp3 := z_parallelogram v1 v3
  let p := (v0 + v2) * (v0 + v2); let q := (v1 + v3) * (v1 + v3)
  let r := (v0 - v2) * (v0 - v2); let s := (v1 - v3) * (v1 - v3)
  have hmid : ((v0 + v2) + (v1 + v3)) * ((v0 + v2) + (v1 + v3)) + 2 * r + 2 * s +
      ((v0 + v2) - (v1 + v3)) * ((v0 + v2) - (v1 + v3)) =
      (((v0 + v2) + (v1 + v3)) * ((v0 + v2) + (v1 + v3)) +
       ((v0 + v2) - (v1 + v3)) * ((v0 + v2) - (v1 + v3))) + 2 * r + 2 * s := by
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [((v0 + v2) + (v1 + v3)) * ((v0 + v2) + (v1 + v3)),
       ((v0 + v2) - (v1 + v3)) * ((v0 + v2) - (v1 + v3)), r, s]
      (v 0 + 2 * v 2 + 2 * v 3 + v 1) ((v 0 + v 1) + 2 * v 2 + 2 * v 3) rfl
  rw [hmid, hp1]
  have hcomb : 2 * (p + q) + 2 * r + 2 * s = 2 * (p + r) + 2 * (q + s) :=
    zpoly_eq_of_znorm_eq [p, q, r, s]
      (2 * (ZExpr.var 0 + ZExpr.var 1) + 2 * ZExpr.var 2 + 2 * ZExpr.var 3)
      (2 * (ZExpr.var 0 + ZExpr.var 2) + 2 * (ZExpr.var 1 + ZExpr.var 3)) rfl
  change 2 * (p + q) + 2 * r + 2 * s = 4 * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
  rw [hcomb]
  change 2 * ((v0 + v2) * (v0 + v2) + (v0 - v2) * (v0 - v2)) +
         2 * ((v1 + v3) * (v1 + v3) + (v1 - v3) * (v1 - v3)) =
         4 * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
  rw [hp2, hp3]
  exact zpoly_eq_of_znorm_eq [v0 * v0, v1 * v1, v2 * v2, v3 * v3]
    (2 * (2 * (ZExpr.var 0 + ZExpr.var 2)) + 2 * (2 * (ZExpr.var 1 + ZExpr.var 3)))
    (4 * (ZExpr.var 0 + ZExpr.var 1 + ZExpr.var 2 + ZExpr.var 3)) rfl

private theorem vec4_ext {u v : Vec4Z}
    (h0 : u.x0 = v.x0) (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.x3 = v.x3) : u = v := by
  cases u with
  | mk a0 a1 a2 a3 =>
    cases v with
    | mk b0 b1 b2 b3 =>
      dsimp only at h0 h1 h2 h3
      rw [h0, h1, h2, h3]

private theorem z_h2_symm (a0 a1 b0 b1 : Int) :
    (a0 + a1) * b0 + (a0 - a1) * b1 = a0 * (b0 + b1) + a1 * (b0 - b1) :=
  zpoly_eq_of_znorm_eq [a0, a1, b0, b1]
    ((ZExpr.var 0 + ZExpr.var 1) * ZExpr.var 2 + (ZExpr.var 0 - ZExpr.var 1) * ZExpr.var 3)
    (ZExpr.var 0 * (ZExpr.var 2 + ZExpr.var 3) + ZExpr.var 1 * (ZExpr.var 2 - ZExpr.var 3)) rfl

private theorem z_h4_symm_scalar (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    ((a0 + a1) + (a2 + a3)) * b0 + ((a0 - a1) + (a2 - a3)) * b1 +
    ((a0 + a1) - (a2 + a3)) * b2 + ((a0 - a1) - (a2 - a3)) * b3 =
    a0 * ((b0 + b1) + (b2 + b3)) + a1 * ((b0 - b1) + (b2 - b3)) +
    a2 * ((b0 + b1) - (b2 + b3)) + a3 * ((b0 - b1) - (b2 - b3)) := by
  have hA := z_h2_symm (a0 + a1) (a2 + a3) b0 b2
  have hB := z_h2_symm (a0 - a1) (a2 - a3) b1 b3
  have hC := z_h2_symm a0 a1 (b0 + b2) (b1 + b3)
  have hD := z_h2_symm a2 a3 (b0 - b2) (b1 - b3)
  have hlhs : ((a0 + a1) + (a2 + a3)) * b0 + ((a0 - a1) + (a2 - a3)) * b1 +
      ((a0 + a1) - (a2 + a3)) * b2 + ((a0 - a1) - (a2 - a3)) * b3 =
      (((a0 + a1) + (a2 + a3)) * b0 + ((a0 + a1) - (a2 + a3)) * b2) +
      (((a0 - a1) + (a2 - a3)) * b1 + ((a0 - a1) - (a2 - a3)) * b3) := by
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [((a0 + a1) + (a2 + a3)) * b0, ((a0 - a1) + (a2 - a3)) * b1,
       ((a0 + a1) - (a2 + a3)) * b2, ((a0 - a1) - (a2 - a3)) * b3]
      (v 0 + v 1 + v 2 + v 3) ((v 0 + v 2) + (v 1 + v 3)) rfl
  rw [hlhs, hA, hB]
  have hmid : ((a0 + a1) * (b0 + b2) + (a2 + a3) * (b0 - b2)) +
      ((a0 - a1) * (b1 + b3) + (a2 - a3) * (b1 - b3)) =
      ((a0 + a1) * (b0 + b2) + (a0 - a1) * (b1 + b3)) +
      ((a2 + a3) * (b0 - b2) + (a2 - a3) * (b1 - b3)) := by
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [(a0 + a1) * (b0 + b2), (a2 + a3) * (b0 - b2),
       (a0 - a1) * (b1 + b3), (a2 - a3) * (b1 - b3)]
      ((v 0 + v 1) + (v 2 + v 3)) ((v 0 + v 2) + (v 1 + v 3)) rfl
  rw [hmid, hC, hD]
  have hb0 : (b0 + b2) + (b1 + b3) = (b0 + b1) + (b2 + b3) :=
    zpoly_eq_of_znorm_eq [b0, b1, b2, b3]
      ((ZExpr.var 0 + ZExpr.var 2) + (ZExpr.var 1 + ZExpr.var 3))
      ((ZExpr.var 0 + ZExpr.var 1) + (ZExpr.var 2 + ZExpr.var 3)) rfl
  have hb1 : (b0 + b2) - (b1 + b3) = (b0 - b1) + (b2 - b3) :=
    zpoly_eq_of_znorm_eq [b0, b1, b2, b3]
      ((ZExpr.var 0 + ZExpr.var 2) - (ZExpr.var 1 + ZExpr.var 3))
      ((ZExpr.var 0 - ZExpr.var 1) + (ZExpr.var 2 - ZExpr.var 3)) rfl
  have hb2 : (b0 - b2) + (b1 - b3) = (b0 + b1) - (b2 + b3) :=
    zpoly_eq_of_znorm_eq [b0, b1, b2, b3]
      ((ZExpr.var 0 - ZExpr.var 2) + (ZExpr.var 1 - ZExpr.var 3))
      ((ZExpr.var 0 + ZExpr.var 1) - (ZExpr.var 2 + ZExpr.var 3)) rfl
  have hb3 : (b0 - b2) - (b1 - b3) = (b0 - b1) - (b2 - b3) :=
    zpoly_eq_of_znorm_eq [b0, b1, b2, b3]
      ((ZExpr.var 0 - ZExpr.var 2) - (ZExpr.var 1 - ZExpr.var 3))
      ((ZExpr.var 0 - ZExpr.var 1) - (ZExpr.var 2 - ZExpr.var 3)) rfl
  rw [hb0, hb1, hb2, hb3, ← z_add_assoc]

private theorem h4Mul_grouped (v : Vec4Z) :
    h4Mul v =
      ⟨ (v.x0 + v.x1) + (v.x2 + v.x3)
      , (v.x0 - v.x1) + (v.x2 - v.x3)
      , (v.x0 + v.x1) - (v.x2 + v.x3)
      , (v.x0 - v.x1) - (v.x2 - v.x3) ⟩ := by
  let env := [v.x0, v.x1, v.x2, v.x3]
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  exact vec4_ext
    (zpoly_eq_of_znorm_eq env (a + b + c + d) ((a + b) + (c + d)) rfl)
    (zpoly_eq_of_znorm_eq env (a - b + c - d) ((a - b) + (c - d)) rfl)
    (zpoly_eq_of_znorm_eq env (a + b - c - d) ((a + b) - (c + d)) rfl)
    (zpoly_eq_of_znorm_eq env (a - b - c + d) ((a - b) - (c - d)) rfl)

/-- `H_4` is self-adjoint (`<H_4 u, v> = <u, H_4 v>`). -/
theorem c2_walsh4_self_adjoint (u v : Vec4Z) :
    dot4 (h4Mul u) v = dot4 u (h4Mul v) := by
  rw [h4Mul_grouped u, h4Mul_grouped v]
  exact z_h4_symm_scalar u.x0 u.x1 u.x2 u.x3 v.x0 v.x1 v.x2 v.x3

/-- `H_4` Involution (`H_4 (H_4 v) = 4 * v`) and Parseval (`||H_4 v||^2 = 4 ||v||^2`). -/
theorem c2_walsh4_involution (v : Vec4Z) : h4Mul (h4Mul v) = scale4 4 v := by
  let env := [v.x0, v.x1, v.x2, v.x3]
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  let y0 := a + b + c + d; let y1 := a - b + c - d; let y2 := a + b - c - d; let y3 := a - b - c + d
  exact vec4_ext
    (zpoly_eq_of_znorm_eq env (y0 + y1 + y2 + y3) (4 * a) rfl)
    (zpoly_eq_of_znorm_eq env (y0 - y1 + y2 - y3) (4 * b) rfl)
    (zpoly_eq_of_znorm_eq env (y0 + y1 - y2 - y3) (4 * c) rfl)
    (zpoly_eq_of_znorm_eq env (y0 - y1 - y2 + y3) (4 * d) rfl)

theorem c2_walsh4_parseval (v : Vec4Z) : normSq4 (h4Mul v) = 4 * normSq4 v := by
  unfold normSq4
  rw [c2_walsh4_self_adjoint v (h4Mul v), c2_walsh4_involution v]
  let env := [v.x0, v.x1, v.x2, v.x3]
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  exact zpoly_eq_of_znorm_eq env
    (a * (4 * a) + b * (4 * b) + c * (4 * c) + d * (4 * d))
    (4 * (a * a + b * b + c * c + d * d)) rfl

/-- Kronecker-factored 16D `d = 4` Walsh-Hadamard transform `H_16 = H_4 ⊗ H_4`. -/
def dot16 (u v : Vec16Z) : Int :=
  dot4 u.b0 v.b0 + dot4 u.b1 v.b1 + dot4 u.b2 v.b2 + dot4 u.b3 v.b3

def normSq16 (v : Vec16Z) : Int := dot16 v v

def scale16 (s : Int) (v : Vec16Z) : Vec16Z :=
  ⟨scale4 s v.b0, scale4 s v.b1, scale4 s v.b2, scale4 s v.b3⟩

def h4Outer (v : Vec16Z) : Vec16Z :=
  ⟨ add4 (add4 v.b0 v.b1) (add4 v.b2 v.b3)
  , add4 (sub4 v.b0 v.b1) (sub4 v.b2 v.b3)
  , sub4 (add4 v.b0 v.b1) (add4 v.b2 v.b3)
  , sub4 (sub4 v.b0 v.b1) (sub4 v.b2 v.b3) ⟩

def h4Inner (v : Vec16Z) : Vec16Z :=
  ⟨h4Mul v.b0, h4Mul v.b1, h4Mul v.b2, h4Mul v.b3⟩

def h16Mul (v : Vec16Z) : Vec16Z := h4Outer (h4Inner v)

private theorem vec16_ext {u v : Vec16Z}
    (h0 : u.b0 = v.b0) (h1 : u.b1 = v.b1) (h2 : u.b2 = v.b2) (h3 : u.b3 = v.b3) : u = v := by
  cases u with
  | mk a0 a1 a2 a3 =>
    cases v with
    | mk b0 b1 b2 b3 =>
      dsimp only at h0 h1 h2 h3
      rw [h0, h1, h2, h3]

private theorem z_lin4_add (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) = (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) := by
  have h1 : (a0 + b0) + (a1 + b1) = (a0 + a1) + (b0 + b1) := by
    rw [z_add_assoc a0 b0 (a1 + b1), ← z_add_assoc b0 a1 b1, z_add_comm b0 a1,
        z_add_assoc a1 b0 b1, ← z_add_assoc a0 a1 (b0 + b1)]
  have h2 : (a2 + b2) + (a3 + b3) = (a2 + a3) + (b2 + b3) := by
    rw [z_add_assoc a2 b2 (a3 + b3), ← z_add_assoc b2 a3 b3, z_add_comm b2 a3,
        z_add_assoc a3 b2 b3, ← z_add_assoc a2 a3 (b2 + b3)]
  rw [z_add_assoc ((a0 + b0) + (a1 + b1)), h1, h2]
  rw [z_add_assoc (a0 + a1) (b0 + b1), ← z_add_assoc (b0 + b1) (a2 + a3),
      z_add_comm (b0 + b1) (a2 + a3), z_add_assoc (a2 + a3) (b0 + b1),
      ← z_add_assoc (a0 + a1) (a2 + a3), ← z_add_assoc (a0 + a1) a2 a3,
      ← z_add_assoc (b0 + b1) b2 b3]

private theorem z_lin4_add_sub_add_sub (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 + b0) - (a1 + b1) + (a2 + b2) - (a3 + b3) = (a0 - a1 + a2 - a3) + (b0 - b1 + b2 - b3) := by
  have h1 : (a0 + b0) - (a1 + b1) = (a0 - a1) + (b0 - b1) :=
    zpoly_eq_of_znorm_eq [a0, b0, a1, b1]
      ((ZExpr.var 0 + ZExpr.var 1) - (ZExpr.var 2 + ZExpr.var 3))
      ((ZExpr.var 0 - ZExpr.var 2) + (ZExpr.var 1 - ZExpr.var 3)) rfl
  have h2 : ∀ p q r s : Int, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 + ZExpr.var 1) + (ZExpr.var 2 + ZExpr.var 3))
      ((ZExpr.var 0 + ZExpr.var 2) + (ZExpr.var 1 + ZExpr.var 3)) rfl
  have h3 : ∀ p q r s : Int, (p + q) - (r + s) = (p - r) + (q - s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 + ZExpr.var 1) - (ZExpr.var 2 + ZExpr.var 3))
      ((ZExpr.var 0 - ZExpr.var 2) + (ZExpr.var 1 - ZExpr.var 3)) rfl
  rw [h1, h2 (a0 - a1) (b0 - b1) a2 b2, h3 (a0 - a1 + a2) (b0 - b1 + b2) a3 b3]

private theorem z_lin4_add_add_sub_sub (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 + b0) + (a1 + b1) - (a2 + b2) - (a3 + b3) = (a0 + a1 - a2 - a3) + (b0 + b1 - b2 - b3) := by
  have h2 : ∀ p q r s : Int, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 + ZExpr.var 1) + (ZExpr.var 2 + ZExpr.var 3))
      ((ZExpr.var 0 + ZExpr.var 2) + (ZExpr.var 1 + ZExpr.var 3)) rfl
  have h3 : ∀ p q r s : Int, (p + q) - (r + s) = (p - r) + (q - s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 + ZExpr.var 1) - (ZExpr.var 2 + ZExpr.var 3))
      ((ZExpr.var 0 - ZExpr.var 2) + (ZExpr.var 1 - ZExpr.var 3)) rfl
  rw [h2 a0 b0 a1 b1, h3 (a0 + a1) (b0 + b1) a2 b2, h3 (a0 + a1 - a2) (b0 + b1 - b2) a3 b3]

private theorem z_lin4_add_sub_sub_add (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 + b0) - (a1 + b1) - (a2 + b2) + (a3 + b3) = (a0 - a1 - a2 + a3) + (b0 - b1 - b2 + b3) := by
  have h2 : ∀ p q r s : Int, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 + ZExpr.var 1) + (ZExpr.var 2 + ZExpr.var 3))
      ((ZExpr.var 0 + ZExpr.var 2) + (ZExpr.var 1 + ZExpr.var 3)) rfl
  have h3 : ∀ p q r s : Int, (p + q) - (r + s) = (p - r) + (q - s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 + ZExpr.var 1) - (ZExpr.var 2 + ZExpr.var 3))
      ((ZExpr.var 0 - ZExpr.var 2) + (ZExpr.var 1 - ZExpr.var 3)) rfl
  rw [h3 a0 b0 a1 b1, h3 (a0 - a1) (b0 - b1) a2 b2, h2 (a0 - a1 - a2) (b0 - b1 - b2) a3 b3]

private theorem h4Mul_add (u v : Vec4Z) : h4Mul (add4 u v) = add4 (h4Mul u) (h4Mul v) :=
  vec4_ext
    (z_lin4_add u.x0 u.x1 u.x2 u.x3 v.x0 v.x1 v.x2 v.x3)
    (z_lin4_add_sub_add_sub u.x0 u.x1 u.x2 u.x3 v.x0 v.x1 v.x2 v.x3)
    (z_lin4_add_add_sub_sub u.x0 u.x1 u.x2 u.x3 v.x0 v.x1 v.x2 v.x3)
    (z_lin4_add_sub_sub_add u.x0 u.x1 u.x2 u.x3 v.x0 v.x1 v.x2 v.x3)

private theorem h4Mul_sub (u v : Vec4Z) : h4Mul (sub4 u v) = sub4 (h4Mul u) (h4Mul v) := by
  have hsa : ∀ p q r s : Int, (p - q) + (r - s) = (p + r) - (q + s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 - ZExpr.var 1) + (ZExpr.var 2 - ZExpr.var 3))
      ((ZExpr.var 0 + ZExpr.var 2) - (ZExpr.var 1 + ZExpr.var 3)) rfl
  have hss : ∀ p q r s : Int, (p - q) - (r - s) = (p - r) - (q - s) := fun p q r s =>
    zpoly_eq_of_znorm_eq [p, q, r, s]
      ((ZExpr.var 0 - ZExpr.var 1) - (ZExpr.var 2 - ZExpr.var 3))
      ((ZExpr.var 0 - ZExpr.var 2) - (ZExpr.var 1 - ZExpr.var 3)) rfl
  refine vec4_ext ?_ ?_ ?_ ?_
  · change (u.x0 - v.x0) + (u.x1 - v.x1) + (u.x2 - v.x2) + (u.x3 - v.x3) =
      (u.x0 + u.x1 + u.x2 + u.x3) - (v.x0 + v.x1 + v.x2 + v.x3)
    rw [hsa u.x0 v.x0 u.x1 v.x1, hsa (u.x0 + u.x1) (v.x0 + v.x1) u.x2 v.x2,
        hsa (u.x0 + u.x1 + u.x2) (v.x0 + v.x1 + v.x2) u.x3 v.x3]
  · change (u.x0 - v.x0) - (u.x1 - v.x1) + (u.x2 - v.x2) - (u.x3 - v.x3) =
      (u.x0 - u.x1 + u.x2 - u.x3) - (v.x0 - v.x1 + v.x2 - v.x3)
    rw [hss u.x0 v.x0 u.x1 v.x1, hsa (u.x0 - u.x1) (v.x0 - v.x1) u.x2 v.x2,
        hss (u.x0 - u.x1 + u.x2) (v.x0 - v.x1 + v.x2) u.x3 v.x3]
  · change (u.x0 - v.x0) + (u.x1 - v.x1) - (u.x2 - v.x2) - (u.x3 - v.x3) =
      (u.x0 + u.x1 - u.x2 - u.x3) - (v.x0 + v.x1 - v.x2 - v.x3)
    rw [hsa u.x0 v.x0 u.x1 v.x1, hss (u.x0 + u.x1) (v.x0 + v.x1) u.x2 v.x2,
        hss (u.x0 + u.x1 - u.x2) (v.x0 + v.x1 - v.x2) u.x3 v.x3]
  · change (u.x0 - v.x0) - (u.x1 - v.x1) - (u.x2 - v.x2) + (u.x3 - v.x3) =
      (u.x0 - u.x1 - u.x2 + u.x3) - (v.x0 - v.x1 - v.x2 + v.x3)
    rw [hss u.x0 v.x0 u.x1 v.x1, hss (u.x0 - u.x1) (v.x0 - v.x1) u.x2 v.x2,
        hsa (u.x0 - u.x1 - u.x2) (v.x0 - v.x1 - v.x2) u.x3 v.x3]

private theorem h4Outer_comm_h4Inner (v : Vec16Z) :
    h4Inner (h4Outer v) = h4Outer (h4Inner v) := by
  refine vec16_ext ?_ ?_ ?_ ?_
  · change h4Mul (add4 (add4 v.b0 v.b1) (add4 v.b2 v.b3)) =
      add4 (add4 (h4Mul v.b0) (h4Mul v.b1)) (add4 (h4Mul v.b2) (h4Mul v.b3))
    rw [h4Mul_add, h4Mul_add, h4Mul_add]
  · change h4Mul (add4 (sub4 v.b0 v.b1) (sub4 v.b2 v.b3)) =
      add4 (sub4 (h4Mul v.b0) (h4Mul v.b1)) (sub4 (h4Mul v.b2) (h4Mul v.b3))
    rw [h4Mul_add, h4Mul_sub, h4Mul_sub]
  · change h4Mul (sub4 (add4 v.b0 v.b1) (add4 v.b2 v.b3)) =
      sub4 (add4 (h4Mul v.b0) (h4Mul v.b1)) (add4 (h4Mul v.b2) (h4Mul v.b3))
    rw [h4Mul_sub, h4Mul_add, h4Mul_add]
  · change h4Mul (sub4 (sub4 v.b0 v.b1) (sub4 v.b2 v.b3)) =
      sub4 (sub4 (h4Mul v.b0) (h4Mul v.b1)) (sub4 (h4Mul v.b2) (h4Mul v.b3))
    rw [h4Mul_sub, h4Mul_sub, h4Mul_sub]

private theorem z_transpose4x4_sum (p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 t0 t1 t2 t3 : Int) :
    (p0 + p1 + p2 + p3) + (q0 + q1 + q2 + q3) + (r0 + r1 + r2 + r3) + (t0 + t1 + t2 + t3) =
    (p0 + q0 + r0 + t0) + (p1 + q1 + r1 + t1) + (p2 + q2 + r2 + t2) + (p3 + q3 + r3 + t3) := by
  rw [← z_lin4_add p0 p1 p2 p3 q0 q1 q2 q3,
      ← z_lin4_add (p0 + q0) (p1 + q1) (p2 + q2) (p3 + q3) r0 r1 r2 r3,
      ← z_lin4_add (p0 + q0 + r0) (p1 + q1 + r1) (p2 + q2 + r2) (p3 + q3 + r3) t0 t1 t2 t3]

private theorem h4Outer_self_adjoint (u v : Vec16Z) :
    dot16 (h4Outer u) v = dot16 u (h4Outer v) := by
  unfold dot16 dot4 h4Outer add4 sub4
  dsimp only
  rw [z_transpose4x4_sum,
      z_h4_symm_scalar u.b0.x0 u.b1.x0 u.b2.x0 u.b3.x0 v.b0.x0 v.b1.x0 v.b2.x0 v.b3.x0,
      z_h4_symm_scalar u.b0.x1 u.b1.x1 u.b2.x1 u.b3.x1 v.b0.x1 v.b1.x1 v.b2.x1 v.b3.x1,
      z_h4_symm_scalar u.b0.x2 u.b1.x2 u.b2.x2 u.b3.x2 v.b0.x2 v.b1.x2 v.b2.x2 v.b3.x2,
      z_h4_symm_scalar u.b0.x3 u.b1.x3 u.b2.x3 u.b3.x3 v.b0.x3 v.b1.x3 v.b2.x3 v.b3.x3,
      ← z_transpose4x4_sum]

private theorem h4Inner_self_adjoint (u v : Vec16Z) :
    dot16 (h4Inner u) v = dot16 u (h4Inner v) := by
  unfold dot16 h4Inner
  dsimp only
  rw [c2_walsh4_self_adjoint u.b0 v.b0, c2_walsh4_self_adjoint u.b1 v.b1,
      c2_walsh4_self_adjoint u.b2 v.b2, c2_walsh4_self_adjoint u.b3 v.b3]

private theorem h4Outer_involution (v : Vec16Z) : h4Outer (h4Outer v) = scale16 4 v := by
  have hc : ∀ a b c d : Int,
      let y0 := (a + b) + (c + d)
      let y1 := (a - b) + (c - d)
      let y2 := (a + b) - (c + d)
      let y3 := (a - b) - (c - d)
      ((y0 + y1) + (y2 + y3) = 4 * a) ∧
      ((y0 - y1) + (y2 - y3) = 4 * b) ∧
      ((y0 + y1) - (y2 + y3) = 4 * c) ∧
      ((y0 - y1) - (y2 - y3) = 4 * d) := by
    intro a b c d
    let env := [a, b, c, d]
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2; let ed := ZExpr.var 3
    let y0 := (ea + eb) + (ec + ed); let y1 := (ea - eb) + (ec - ed)
    let y2 := (ea + eb) - (ec + ed); let y3 := (ea - eb) - (ec - ed)
    exact ⟨zpoly_eq_of_znorm_eq env ((y0 + y1) + (y2 + y3)) (4 * ea) rfl,
           zpoly_eq_of_znorm_eq env ((y0 - y1) + (y2 - y3)) (4 * eb) rfl,
           zpoly_eq_of_znorm_eq env ((y0 + y1) - (y2 + y3)) (4 * ec) rfl,
           zpoly_eq_of_znorm_eq env ((y0 - y1) - (y2 - y3)) (4 * ed) rfl⟩
  have c0 := hc v.b0.x0 v.b1.x0 v.b2.x0 v.b3.x0
  have c1 := hc v.b0.x1 v.b1.x1 v.b2.x1 v.b3.x1
  have c2 := hc v.b0.x2 v.b1.x2 v.b2.x2 v.b3.x2
  have c3 := hc v.b0.x3 v.b1.x3 v.b2.x3 v.b3.x3
  exact vec16_ext
    (vec4_ext c0.1 c1.1 c2.1 c3.1)
    (vec4_ext c0.2.1 c1.2.1 c2.2.1 c3.2.1)
    (vec4_ext c0.2.2.1 c1.2.2.1 c2.2.2.1 c3.2.2.1)
    (vec4_ext c0.2.2.2 c1.2.2.2 c2.2.2.2 c3.2.2.2)

/-- 16D (`d = 4`) Walsh-Hadamard Self-Adjointness (`<H_16 u, v> = <u, H_16 v>`). -/
theorem c2_walsh16_self_adjoint (u v : Vec16Z) :
    dot16 (h16Mul u) v = dot16 u (h16Mul v) := by
  unfold h16Mul
  rw [h4Outer_self_adjoint, h4Inner_self_adjoint, h4Outer_comm_h4Inner]

/-- 16D (`d = 4`) Walsh-Hadamard Involution (`H_16 (H_16 v) = 16 * v`). -/
theorem c2_walsh16_involution (v : Vec16Z) : h16Mul (h16Mul v) = scale16 16 v := by
  unfold h16Mul
  rw [← h4Outer_comm_h4Inner (h4Outer (h4Inner v)), h4Outer_involution]
  unfold h4Inner scale16
  dsimp only
  have hsc : ∀ w : Vec4Z, h4Mul (scale4 4 (h4Mul w)) = scale4 16 w := by
    intro w
    have h4 : h4Mul (scale4 4 (h4Mul w)) = scale4 4 (h4Mul (h4Mul w)) := by
      let u := h4Mul w
      let env := [u.x0, u.x1, u.x2, u.x3]
      let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
      exact vec4_ext
        (zpoly_eq_of_znorm_eq env (4*a + 4*b + 4*c + 4*d) (4*(a + b + c + d)) rfl)
        (zpoly_eq_of_znorm_eq env (4*a - 4*b + 4*c - 4*d) (4*(a - b + c - d)) rfl)
        (zpoly_eq_of_znorm_eq env (4*a + 4*b - 4*c - 4*d) (4*(a + b - c - d)) rfl)
        (zpoly_eq_of_znorm_eq env (4*a - 4*b - 4*c + 4*d) (4*(a - b - c + d)) rfl)
    rw [h4, c2_walsh4_involution w]
    exact vec4_ext
      (zpoly_eq_of_znorm_eq [w.x0] (4 * (4 * ZExpr.var 0)) (16 * ZExpr.var 0) rfl)
      (zpoly_eq_of_znorm_eq [w.x1] (4 * (4 * ZExpr.var 0)) (16 * ZExpr.var 0) rfl)
      (zpoly_eq_of_znorm_eq [w.x2] (4 * (4 * ZExpr.var 0)) (16 * ZExpr.var 0) rfl)
      (zpoly_eq_of_znorm_eq [w.x3] (4 * (4 * ZExpr.var 0)) (16 * ZExpr.var 0) rfl)
  exact vec16_ext (hsc v.b0) (hsc v.b1) (hsc v.b2) (hsc v.b3)

/-- 16D (`d = 4`) Walsh-Hadamard Parseval Identity (`||H_16 v||^2 = 16 ||v||^2`). -/
theorem c2_walsh16_parseval (v : Vec16Z) : normSq16 (h16Mul v) = 16 * normSq16 v := by
  unfold normSq16
  rw [c2_walsh16_self_adjoint v (h16Mul v), c2_walsh16_involution v]
  have hd4 : ∀ w : Vec4Z, dot4 w (scale4 16 w) = 16 * dot4 w w := by
    intro w
    let env := [w.x0, w.x1, w.x2, w.x3]
    let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq env
      (a * (16 * a) + b * (16 * b) + c * (16 * c) + d * (16 * d))
      (16 * (a * a + b * b + c * c + d * d)) rfl
  unfold dot16 scale16
  dsimp only
  rw [hd4 v.b0, hd4 v.b1, hd4 v.b2, hd4 v.b3]
  let env := [dot4 v.b0 v.b0, dot4 v.b1 v.b1, dot4 v.b2 v.b2, dot4 v.b3 v.b3]
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  exact zpoly_eq_of_znorm_eq env
    (16 * a + 16 * b + 16 * c + 16 * d)
    (16 * (a + b + c + d)) rfl

-- ============================================================================
-- 4. Flux-Helicity 6x6 Orthogonal Projectors & Self-Adjoint VJP (All Pythagorean k)
-- ============================================================================

structure Vec6Z where
  u0 : Int
  u1 : Int
  u2 : Int
  v0 : Int
  v1 : Int
  v2 : Int
  deriving Repr

def vec6Zero : Vec6Z := ⟨0, 0, 0, 0, 0, 0⟩

def vec6Add (a b : Vec6Z) : Vec6Z :=
  ⟨a.u0 + b.u0, a.u1 + b.u1, a.u2 + b.u2, a.v0 + b.v0, a.v1 + b.v1, a.v2 + b.v2⟩

def vec6Scale (s : Int) (a : Vec6Z) : Vec6Z :=
  ⟨s * a.u0, s * a.u1, s * a.u2, s * a.v0, s * a.v1, s * a.v2⟩

def dot6 (a b : Vec6Z) : Int :=
  a.u0 * b.u0 + a.u1 * b.u1 + a.u2 * b.u2 + a.v0 * b.v0 + a.v1 * b.v1 + a.v2 * b.v2

def normSq6 (a : Vec6Z) : Int := dot6 a a

private theorem vec6_ext {a b : Vec6Z}
    (h0 : a.u0 = b.u0) (h1 : a.u1 = b.u1) (h2 : a.u2 = b.u2)
    (h3 : a.v0 = b.v0) (h4 : a.v1 = b.v1) (h5 : a.v2 = b.v2) : a = b := by
  cases a with
  | mk au0 au1 au2 av0 av1 av2 =>
    cases b with
    | mk bu0 bu1 bu2 bv0 bv1 bv2 =>
      dsimp only at h0 h1 h2 h3 h4 h5
      rw [h0, h1, h2, h3, h4, h5]

/-- Cleared integer Flux-Helicity projector `2*D^2 * P_0(k) * y` (longitudinal mode). -/
def fhP0 (kx ky kz : Int) (y : Vec6Z) : Vec6Z :=
  let ku := kx * y.u0 + ky * y.u1 + kz * y.u2
  let kv := kx * y.v0 + ky * y.v1 + kz * y.v2
  ⟨2 * kx * ku, 2 * ky * ku, 2 * kz * ku, 2 * kx * kv, 2 * ky * kv, 2 * kz * kv⟩

/-- Cleared integer Flux-Helicity projector `2*D^2 * P_+(k) * y` (positive helicity mode). -/
def fhPPos (kx ky kz D : Int) (y : Vec6Z) : Vec6Z :=
  let d2 := D * D
  let ku := kx * y.u0 + ky * y.u1 + kz * y.u2
  let kv := kx * y.v0 + ky * y.v1 + kz * y.v2
  let cxv0 := ky * y.v2 - kz * y.v1
  let cxv1 := kz * y.v0 - kx * y.v2
  let cxv2 := kx * y.v1 - ky * y.v0
  let cxu0 := ky * y.u2 - kz * y.u1
  let cxu1 := kz * y.u0 - kx * y.u2
  let cxu2 := kx * y.u1 - ky * y.u0
  ⟨ d2 * y.u0 - kx * ku - D * cxv0
  , d2 * y.u1 - ky * ku - D * cxv1
  , d2 * y.u2 - kz * ku - D * cxv2
  , d2 * y.v0 - kx * kv + D * cxu0
  , d2 * y.v1 - ky * kv + D * cxu1
  , d2 * y.v2 - kz * kv + D * cxu2 ⟩

/-- Cleared integer Flux-Helicity projector `2*D^2 * P_-(k) * y` (negative helicity mode). -/
def fhPNeg (kx ky kz D : Int) (y : Vec6Z) : Vec6Z :=
  let d2 := D * D
  let ku := kx * y.u0 + ky * y.u1 + kz * y.u2
  let kv := kx * y.v0 + ky * y.v1 + kz * y.v2
  let cxv0 := ky * y.v2 - kz * y.v1
  let cxv1 := kz * y.v0 - kx * y.v2
  let cxv2 := kx * y.v1 - ky * y.v0
  let cxu0 := ky * y.u2 - kz * y.u1
  let cxu1 := kz * y.u0 - kx * y.u2
  let cxu2 := kx * y.u1 - ky * y.u0
  ⟨ d2 * y.u0 - kx * ku + D * cxv0
  , d2 * y.u1 - ky * ku + D * cxv1
  , d2 * y.u2 - kz * ku + D * cxv2
  , d2 * y.v0 - kx * kv - D * cxu0
  , d2 * y.v1 - ky * kv - D * cxu1
  , d2 * y.v2 - kz * kv - D * cxu2 ⟩

/-- Cleared integer Flux-Helicity epilogue `2*D^2 * M(k; a0, ap, am) * y`. -/
def fhEpilogue (kx ky kz D a0 ap am : Int) (y : Vec6Z) : Vec6Z :=
  vec6Add (vec6Scale a0 (fhP0 kx ky kz y))
    (vec6Add (vec6Scale ap (fhPPos kx ky kz D y))
             (vec6Scale am (fhPNeg kx ky kz D y)))

-- Fast 3D algebraic building blocks (<= 6 variables each -> < 5 ms in kernel!)
private theorem z_res_coord (k ku d2 x d c : Int) :
    2 * k * ku + ((d2 * x - k * ku - d * c) + (d2 * x - k * ku + d * c)) = 2 * d2 * x :=
  zpoly_eq_of_znorm_eq [k, ku, d2, x, d, c]
    (2 * ZExpr.var 0 * ZExpr.var 1 +
      ((ZExpr.var 2 * ZExpr.var 3 - ZExpr.var 0 * ZExpr.var 1 - ZExpr.var 4 * ZExpr.var 5) +
       (ZExpr.var 2 * ZExpr.var 3 - ZExpr.var 0 * ZExpr.var 1 + ZExpr.var 4 * ZExpr.var 5)))
    (2 * ZExpr.var 2 * ZExpr.var 3) rfl

private theorem z_res_coord_plus (k ku d2 x d c : Int) :
    2 * k * ku + ((d2 * x - k * ku + d * c) + (d2 * x - k * ku - d * c)) = 2 * d2 * x :=
  zpoly_eq_of_znorm_eq [k, ku, d2, x, d, c]
    (2 * ZExpr.var 0 * ZExpr.var 1 +
      ((ZExpr.var 2 * ZExpr.var 3 - ZExpr.var 0 * ZExpr.var 1 + ZExpr.var 4 * ZExpr.var 5) +
       (ZExpr.var 2 * ZExpr.var 3 - ZExpr.var 0 * ZExpr.var 1 - ZExpr.var 4 * ZExpr.var 5)))
    (2 * ZExpr.var 2 * ZExpr.var 3) rfl

/-- Universal Resolution of Identity (`P_0 + P_+ + P_- = 2*D^2 * I_6`) for ALL `kx,ky,kz,D,y`. -/
theorem c2_fh_resolution_of_identity (kx ky kz D : Int) (y : Vec6Z) :
    vec6Add (fhP0 kx ky kz y) (vec6Add (fhPPos kx ky kz D y) (fhPNeg kx ky kz D y)) =
      vec6Scale (2 * D * D) y := by
  have h2d : 2 * (D * D) = 2 * D * D := (z_mul_assoc 2 D D).symm
  refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_
  · unfold vec6Add vec6Scale fhP0 fhPPos fhPNeg; dsimp only; rw [z_res_coord, h2d]
  · unfold vec6Add vec6Scale fhP0 fhPPos fhPNeg; dsimp only; rw [z_res_coord, h2d]
  · unfold vec6Add vec6Scale fhP0 fhPPos fhPNeg; dsimp only; rw [z_res_coord, h2d]
  · unfold vec6Add vec6Scale fhP0 fhPPos fhPNeg; dsimp only; rw [z_res_coord_plus, h2d]
  · unfold vec6Add vec6Scale fhP0 fhPPos fhPNeg; dsimp only; rw [z_res_coord_plus, h2d]
  · unfold vec6Add vec6Scale fhP0 fhPPos fhPNeg; dsimp only; rw [z_res_coord_plus, h2d]

private theorem z_dot6_split (a0 a1 a2 a3 a4 a5 : Int) :
    a0 + a1 + a2 + a3 + a4 + a5 = (a0 + a1 + a2) + (a3 + a4 + a5) := by
  rw [z_add_assoc (a0 + a1 + a2), z_add_assoc (a0 + a1 + a2), z_add_assoc a3]

private theorem z_dot3_rank1_symm (kx ky kz x0 x1 x2 y0 y1 y2 : Int) :
    let kxu := kx * x0 + ky * x1 + kz * x2
    let kyu := kx * y0 + ky * y1 + kz * y2
    (kx * kxu) * y0 + (ky * kxu) * y1 + (kz * kxu) * y2 =
    x0 * (kx * kyu) + x1 * (ky * kyu) + x2 * (kz * kyu) := by
  dsimp only
  have hl : (kx * (kx * x0 + ky * x1 + kz * x2)) * y0 +
            (ky * (kx * x0 + ky * x1 + kz * x2)) * y1 +
            (kz * (kx * x0 + ky * x1 + kz * x2)) * y2 =
            (kx * x0 + ky * x1 + kz * x2) * (kx * y0 + ky * y1 + kz * y2) := by
    let kxu := kx * x0 + ky * x1 + kz * x2
    exact zpoly_eq_of_znorm_eq [kx, ky, kz, y0, y1, y2, kxu]
      ((ZExpr.var 0 * ZExpr.var 6) * ZExpr.var 3 +
       (ZExpr.var 1 * ZExpr.var 6) * ZExpr.var 4 +
       (ZExpr.var 2 * ZExpr.var 6) * ZExpr.var 5)
      (ZExpr.var 6 * (ZExpr.var 0 * ZExpr.var 3 + ZExpr.var 1 * ZExpr.var 4 + ZExpr.var 2 * ZExpr.var 5)) rfl
  have hr : x0 * (kx * (kx * y0 + ky * y1 + kz * y2)) +
            x1 * (ky * (kx * y0 + ky * y1 + kz * y2)) +
            x2 * (kz * (kx * y0 + ky * y1 + kz * y2)) =
            (kx * x0 + ky * x1 + kz * x2) * (kx * y0 + ky * y1 + kz * y2) := by
    let kyu := kx * y0 + ky * y1 + kz * y2
    exact zpoly_eq_of_znorm_eq [kx, ky, kz, x0, x1, x2, kyu]
      (ZExpr.var 3 * (ZExpr.var 0 * ZExpr.var 6) +
       ZExpr.var 4 * (ZExpr.var 1 * ZExpr.var 6) +
       ZExpr.var 5 * (ZExpr.var 2 * ZExpr.var 6))
      ((ZExpr.var 0 * ZExpr.var 3 + ZExpr.var 1 * ZExpr.var 4 + ZExpr.var 2 * ZExpr.var 5) * ZExpr.var 6) rfl
  rw [hl, hr]

private theorem z_cross_skew_adj (kx ky kz a0 a1 a2 b0 b1 b2 : Int) :
    (ky * a2 - kz * a1) * b0 + (kz * a0 - kx * a2) * b1 + (kx * a1 - ky * a0) * b2 =
    -(a0 * (ky * b2 - kz * b1) + a1 * (kz * b0 - kx * b2) + a2 * (kx * b1 - ky * b0)) := by
  have h1 : (ky * a2 - kz * a1) * b0 + (kz * a0 - kx * a2) * b1 + (kx * a1 - ky * a0) * b2 =
      kx * (a1 * b2 - a2 * b1) + ky * (a2 * b0 - a0 * b2) + kz * (a0 * b1 - a1 * b0) := by
    rw [z_sub_mul, z_sub_mul, z_sub_mul, z_mul_sub, z_mul_sub, z_mul_sub]
    let p1 := ky * a2 * b0; let p2 := kz * a1 * b0
    let p3 := kz * a0 * b1; let p4 := kx * a2 * b1
    let p5 := kx * a1 * b2; let p6 := ky * a0 * b2
    have e1 : ky * a2 * b0 = ky * (a2 * b0) := z_mul_assoc ky a2 b0
    have e2 : kz * a1 * b0 = kz * (a1 * b0) := z_mul_assoc kz a1 b0
    have e3 : kz * a0 * b1 = kz * (a0 * b1) := z_mul_assoc kz a0 b1
    have e4 : kx * a2 * b1 = kx * (a2 * b1) := z_mul_assoc kx a2 b1
    have e5 : kx * a1 * b2 = kx * (a1 * b2) := z_mul_assoc kx a1 b2
    have e6 : ky * a0 * b2 = ky * (a0 * b2) := z_mul_assoc ky a0 b2
    rw [e1, e2, e3, e4, e5, e6]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [ky * (a2 * b0), kz * (a1 * b0), kz * (a0 * b1), kx * (a2 * b1), kx * (a1 * b2), ky * (a0 * b2)]
      ((v 0 - v 1) + (v 2 - v 3) + (v 4 - v 5))
      ((v 4 - v 3) + (v 0 - v 5) + (v 2 - v 1)) rfl
  have h2 : a0 * (ky * b2 - kz * b1) + a1 * (kz * b0 - kx * b2) + a2 * (kx * b1 - ky * b0) =
      -(kx * (a1 * b2 - a2 * b1) + ky * (a2 * b0 - a0 * b2) + kz * (a0 * b1 - a1 * b0)) := by
    rw [z_mul_sub, z_mul_sub, z_mul_sub, z_mul_sub, z_mul_sub, z_mul_sub]
    have c1 : a0 * (ky * b2) = ky * (a0 * b2) := by rw [← z_mul_assoc, z_mul_comm a0 ky, z_mul_assoc]
    have c2 : a0 * (kz * b1) = kz * (a0 * b1) := by rw [← z_mul_assoc, z_mul_comm a0 kz, z_mul_assoc]
    have c3 : a1 * (kz * b0) = kz * (a1 * b0) := by rw [← z_mul_assoc, z_mul_comm a1 kz, z_mul_assoc]
    have c4 : a1 * (kx * b2) = kx * (a1 * b2) := by rw [← z_mul_assoc, z_mul_comm a1 kx, z_mul_assoc]
    have c5 : a2 * (kx * b1) = kx * (a2 * b1) := by rw [← z_mul_assoc, z_mul_comm a2 kx, z_mul_assoc]
    have c6 : a2 * (ky * b0) = ky * (a2 * b0) := by rw [← z_mul_assoc, z_mul_comm a2 ky, z_mul_assoc]
    rw [c1, c2, c3, c4, c5, c6]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [ky * (a2 * b0), kz * (a1 * b0), kz * (a0 * b1), kx * (a2 * b1), kx * (a1 * b2), ky * (a0 * b2)]
      ((v 5 - v 2) + (v 1 - v 4) + (v 3 - v 0))
      (-((v 4 - v 3) + (v 0 - v 5) + (v 2 - v 1))) rfl
  rw [h1, h2, z_neg_neg]

private theorem fhP0_self_adjoint (kx ky kz : Int) (x y : Vec6Z) :
    dot6 (fhP0 kx ky kz x) y = dot6 x (fhP0 kx ky kz y) := by
  unfold dot6 fhP0; dsimp only
  rw [z_dot6_split, z_dot6_split]
  have h2 : ∀ a0 a1 a2 b0 b1 b2 : Int,
      let ka := kx * a0 + ky * a1 + kz * a2
      let kb := kx * b0 + ky * b1 + kz * b2
      2 * kx * ka * b0 + 2 * ky * ka * b1 + 2 * kz * ka * b2 =
      a0 * (2 * kx * kb) + a1 * (2 * ky * kb) + a2 * (2 * kz * kb) := by
    intro a0 a1 a2 b0 b1 b2
    dsimp only
    have hl : ∀ k q b : Int, 2 * k * q * b = 2 * ((k * q) * b) := fun k q b => by
      rw [z_mul_assoc 2 k q, z_mul_assoc 2 (k * q) b]
    have hr : ∀ k q a : Int, a * (2 * k * q) = 2 * (a * (k * q)) := fun k q a => by
      rw [z_mul_assoc 2 k q, ← z_mul_assoc a 2 (k * q), z_mul_comm a 2, z_mul_assoc 2 a (k * q)]
    rw [hl, hl, hl, hr, hr, hr, ← z_mul_add, ← z_mul_add, ← z_mul_add, ← z_mul_add,
        z_dot3_rank1_symm kx ky kz a0 a1 a2 b0 b1 b2]
  rw [h2 x.u0 x.u1 x.u2 y.u0 y.u1 y.u2, h2 x.v0 x.v1 x.v2 y.v0 y.v1 y.v2]

private theorem z_perp_symm (kx ky kz d2 a0 a1 a2 b0 b1 b2 : Int) :
    let ka := kx * a0 + ky * a1 + kz * a2
    let kb := kx * b0 + ky * b1 + kz * b2
    (d2 * a0 - kx * ka) * b0 + (d2 * a1 - ky * ka) * b1 + (d2 * a2 - kz * ka) * b2 =
    a0 * (d2 * b0 - kx * kb) + a1 * (d2 * b1 - ky * kb) + a2 * (d2 * b2 - kz * kb) := by
  dsimp only
  rw [z_sub_mul, z_sub_mul, z_sub_mul, z_mul_sub, z_mul_sub, z_mul_sub]
  have hd : ∀ a b : Int, d2 * a * b = a * (d2 * b) := fun a b => by
    rw [z_mul_assoc d2 a b, z_mul_comm d2 (a * b), z_mul_assoc a b d2, z_mul_comm b d2]
  rw [hd a0 b0, hd a1 b1, hd a2 b2]
  have hre : ∀ p0 q0 p1 q1 p2 q2 : Int,
      (p0 - q0) + (p1 - q1) + (p2 - q2) = (p0 + p1 + p2) - (q0 + q1 + q2) := fun p0 q0 p1 q1 p2 q2 => by
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq [p0, q0, p1, q1, p2, q2]
      ((v 0 - v 1) + (v 2 - v 3) + (v 4 - v 5)) ((v 0 + v 2 + v 4) - (v 1 + v 3 + v 5)) rfl
  rw [hre, hre, z_dot3_rank1_symm kx ky kz a0 a1 a2 b0 b1 b2]

private theorem fhPPos_self_adjoint (kx ky kz D : Int) (x y : Vec6Z) :
    dot6 (fhPPos kx ky kz D x) y = dot6 x (fhPPos kx ky kz D y) := by
  unfold dot6 fhPPos; dsimp only
  rw [z_dot6_split, z_dot6_split]
  have hsplitSub : ∀ p0 c0 p1 c1 p2 c2 b0 b1 b2 : Int,
      (p0 - D * c0) * b0 + (p1 - D * c1) * b1 + (p2 - D * c2) * b2 =
      (p0 * b0 + p1 * b1 + p2 * b2) - D * (c0 * b0 + c1 * b1 + c2 * b2) := by
    intro p0 c0 p1 c1 p2 c2 b0 b1 b2
    rw [z_sub_mul, z_sub_mul, z_sub_mul, z_mul_assoc D, z_mul_assoc D, z_mul_assoc D,
        z_mul_add, z_mul_add]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [p0 * b0, D * (c0 * b0), p1 * b1, D * (c1 * b1), p2 * b2, D * (c2 * b2)]
      ((v 0 - v 1) + (v 2 - v 3) + (v 4 - v 5)) ((v 0 + v 2 + v 4) - (v 1 + v 3 + v 5)) rfl
  have hsplitAdd : ∀ p0 c0 p1 c1 p2 c2 b0 b1 b2 : Int,
      (p0 + D * c0) * b0 + (p1 + D * c1) * b1 + (p2 + D * c2) * b2 =
      (p0 * b0 + p1 * b1 + p2 * b2) + D * (c0 * b0 + c1 * b1 + c2 * b2) := by
    intro p0 c0 p1 c1 p2 c2 b0 b1 b2
    rw [z_add_mul, z_add_mul, z_add_mul, z_mul_assoc D, z_mul_assoc D, z_mul_assoc D,
        z_mul_add, z_mul_add]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [p0 * b0, D * (c0 * b0), p1 * b1, D * (c1 * b1), p2 * b2, D * (c2 * b2)]
      ((v 0 + v 1) + (v 2 + v 3) + (v 4 + v 5)) ((v 0 + v 2 + v 4) + (v 1 + v 3 + v 5)) rfl
  have hsplitSubR : ∀ a0 a1 a2 p0 c0 p1 c1 p2 c2 : Int,
      a0 * (p0 - D * c0) + a1 * (p1 - D * c1) + a2 * (p2 - D * c2) =
      (a0 * p0 + a1 * p1 + a2 * p2) - D * (a0 * c0 + a1 * c1 + a2 * c2) := by
    intro a0 a1 a2 p0 c0 p1 c1 p2 c2
    have hm : ∀ a c : Int, a * (D * c) = D * (a * c) := fun a c => by
      rw [← z_mul_assoc, z_mul_comm a D, z_mul_assoc]
    rw [z_mul_sub, z_mul_sub, z_mul_sub, hm, hm, hm, z_mul_add, z_mul_add]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [a0 * p0, D * (a0 * c0), a1 * p1, D * (a1 * c1), a2 * p2, D * (a2 * c2)]
      ((v 0 - v 1) + (v 2 - v 3) + (v 4 - v 5)) ((v 0 + v 2 + v 4) - (v 1 + v 3 + v 5)) rfl
  have hsplitAddR : ∀ a0 a1 a2 p0 c0 p1 c1 p2 c2 : Int,
      a0 * (p0 + D * c0) + a1 * (p1 + D * c1) + a2 * (p2 + D * c2) =
      (a0 * p0 + a1 * p1 + a2 * p2) + D * (a0 * c0 + a1 * c1 + a2 * c2) := by
    intro a0 a1 a2 p0 c0 p1 c1 p2 c2
    have hm : ∀ a c : Int, a * (D * c) = D * (a * c) := fun a c => by
      rw [← z_mul_assoc, z_mul_comm a D, z_mul_assoc]
    rw [z_mul_add, z_mul_add, z_mul_add, hm, hm, hm, z_mul_add, z_mul_add]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [a0 * p0, D * (a0 * c0), a1 * p1, D * (a1 * c1), a2 * p2, D * (a2 * c2)]
      ((v 0 + v 1) + (v 2 + v 3) + (v 4 + v 5)) ((v 0 + v 2 + v 4) + (v 1 + v 3 + v 5)) rfl
  rw [hsplitSub, hsplitAdd, hsplitSubR, hsplitAddR]
  rw [z_perp_symm kx ky kz (D * D) x.u0 x.u1 x.u2 y.u0 y.u1 y.u2,
      z_perp_symm kx ky kz (D * D) x.v0 x.v1 x.v2 y.v0 y.v1 y.v2,
      z_cross_skew_adj kx ky kz x.v0 x.v1 x.v2 y.u0 y.u1 y.u2,
      z_cross_skew_adj kx ky kz x.u0 x.u1 x.u2 y.v0 y.v1 y.v2]
  let A := x.u0 * (D * D * y.u0 - kx * (kx * y.u0 + ky * y.u1 + kz * y.u2)) +
           x.u1 * (D * D * y.u1 - ky * (kx * y.u0 + ky * y.u1 + kz * y.u2)) +
           x.u2 * (D * D * y.u2 - kz * (kx * y.u0 + ky * y.u1 + kz * y.u2))
  let B := x.v0 * (D * D * y.v0 - kx * (kx * y.v0 + ky * y.v1 + kz * y.v2)) +
           x.v1 * (D * D * y.v1 - ky * (kx * y.v0 + ky * y.v1 + kz * y.v2)) +
           x.v2 * (D * D * y.v2 - kz * (kx * y.v0 + ky * y.v1 + kz * y.v2))
  let C1 := x.v0 * (ky * y.u2 - kz * y.u1) + x.v1 * (kz * y.u0 - kx * y.u2) + x.v2 * (kx * y.u1 - ky * y.u0)
  let C2 := x.u0 * (ky * y.v2 - kz * y.v1) + x.u1 * (kz * y.v0 - kx * y.v2) + x.u2 * (kx * y.v1 - ky * y.v0)
  change (A - D * -C1) + (B + D * -C2) = (A - D * C2) + (B + D * C1)
  let v := ZExpr.var
  exact zpoly_eq_of_znorm_eq [A, B, D, C1, C2]
    ((v 0 - v 2 * (-v 3)) + (v 1 + v 2 * (-v 4)))
    ((v 0 - v 2 * v 4) + (v 1 + v 2 * v 3)) rfl

private theorem fhPNeg_eq_fhPPos_neg (kx ky kz D : Int) (z : Vec6Z) :
    fhPNeg kx ky kz D z = fhPPos kx ky kz (-D) z := by
  have hd : (-D) * (-D) = D * D := by rw [z_neg_mul, z_mul_neg, z_neg_neg]
  have hm : ∀ p a : Int, p - (-D) * a = p + D * a := fun p a => by
    rw [z_neg_mul, z_sub_eq_add_neg, z_neg_neg]
  have hp : ∀ p a : Int, p + (-D) * a = p - D * a := fun p a => by
    rw [z_neg_mul, ← z_sub_eq_add_neg]
  refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_
  · unfold fhPNeg fhPPos; dsimp only; rw [hd, hm]
  · unfold fhPNeg fhPPos; dsimp only; rw [hd, hm]
  · unfold fhPNeg fhPPos; dsimp only; rw [hd, hm]
  · unfold fhPNeg fhPPos; dsimp only; rw [hd, hp]
  · unfold fhPNeg fhPPos; dsimp only; rw [hd, hp]
  · unfold fhPNeg fhPPos; dsimp only; rw [hd, hp]

private theorem fhPNeg_self_adjoint (kx ky kz D : Int) (x y : Vec6Z) :
    dot6 (fhPNeg kx ky kz D x) y = dot6 x (fhPNeg kx ky kz D y) := by
  rw [fhPNeg_eq_fhPPos_neg kx ky kz D x, fhPNeg_eq_fhPPos_neg kx ky kz D y]
  exact fhPPos_self_adjoint kx ky kz (-D) x y

private theorem dot6_add_left (a b c : Vec6Z) :
    dot6 (vec6Add a b) c = dot6 a c + dot6 b c := by
  unfold dot6 vec6Add; dsimp only
  rw [z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul]
  rw [z_dot6_split (a.u0 * c.u0 + b.u0 * c.u0), z_dot6_split (a.u0 * c.u0), z_dot6_split (b.u0 * c.u0)]
  have h3 : ∀ p0 q0 p1 q1 p2 q2 : Int,
      (p0 + q0) + (p1 + q1) + (p2 + q2) = (p0 + p1 + p2) + (q0 + q1 + q2) := fun p0 q0 p1 q1 p2 q2 => by
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq [p0, q0, p1, q1, p2, q2]
      ((v 0 + v 1) + (v 2 + v 3) + (v 4 + v 5)) ((v 0 + v 2 + v 4) + (v 1 + v 3 + v 5)) rfl
  rw [h3 (a.u0 * c.u0), h3 (a.v0 * c.v0)]
  let v := ZExpr.var
  exact zpoly_eq_of_znorm_eq
    [a.u0*c.u0 + a.u1*c.u1 + a.u2*c.u2, b.u0*c.u0 + b.u1*c.u1 + b.u2*c.u2,
     a.v0*c.v0 + a.v1*c.v1 + a.v2*c.v2, b.v0*c.v0 + b.v1*c.v1 + b.v2*c.v2]
    ((v 0 + v 1) + (v 2 + v 3)) ((v 0 + v 2) + (v 1 + v 3)) rfl

private theorem dot6_comm (a b : Vec6Z) : dot6 a b = dot6 b a := by
  unfold dot6
  rw [z_mul_comm a.u0 b.u0, z_mul_comm a.u1 b.u1, z_mul_comm a.u2 b.u2,
      z_mul_comm a.v0 b.v0, z_mul_comm a.v1 b.v1, z_mul_comm a.v2 b.v2]

private theorem dot6_add_right (a b c : Vec6Z) :
    dot6 a (vec6Add b c) = dot6 a b + dot6 a c := by
  rw [dot6_comm, dot6_add_left, dot6_comm b a, dot6_comm c a]

private theorem dot6_scale_left (s : Int) (a b : Vec6Z) :
    dot6 (vec6Scale s a) b = s * dot6 a b := by
  unfold dot6 vec6Scale; dsimp only
  rw [z_mul_assoc s, z_mul_assoc s, z_mul_assoc s, z_mul_assoc s, z_mul_assoc s, z_mul_assoc s,
      ← z_mul_add, ← z_mul_add, ← z_mul_add, ← z_mul_add, ← z_mul_add]

private theorem dot6_scale_right (s : Int) (a b : Vec6Z) :
    dot6 a (vec6Scale s b) = s * dot6 a b := by
  rw [dot6_comm, dot6_scale_left, dot6_comm]

/-- Exact Self-Adjoint VJP (`<M x, y> = <x, M y>`, i.e. `M = M^T`) for ALL `k, D, α_0, α_+, α_-`. -/
theorem c2_fh_self_adjoint (kx ky kz D a0 ap am : Int) (x y : Vec6Z) :
    dot6 (fhEpilogue kx ky kz D a0 ap am x) y = dot6 x (fhEpilogue kx ky kz D a0 ap am y) := by
  unfold fhEpilogue
  rw [dot6_add_left, dot6_add_left, dot6_add_right, dot6_add_right,
      dot6_scale_left, dot6_scale_left, dot6_scale_left,
      dot6_scale_right, dot6_scale_right, dot6_scale_right,
      fhP0_self_adjoint, fhPPos_self_adjoint, fhPNeg_self_adjoint]

-- Fast 3D vector identities (`k · (k × b) = 0` and BAC-CAB `k × (k × u) = (k·u)k - ||k||^2 u`)
private theorem z_k_dot_k_cross (kx ky kz b0 b1 b2 : Int) :
    kx * (ky * b2 - kz * b1) + ky * (kz * b0 - kx * b2) + kz * (kx * b1 - ky * b0) = 0 :=
  zpoly_eq_of_znorm_eq [kx, ky, kz, b0, b1, b2]
    (ZExpr.var 0 * (ZExpr.var 1 * ZExpr.var 5 - ZExpr.var 2 * ZExpr.var 4) +
     ZExpr.var 1 * (ZExpr.var 2 * ZExpr.var 3 - ZExpr.var 0 * ZExpr.var 5) +
     ZExpr.var 2 * (ZExpr.var 0 * ZExpr.var 4 - ZExpr.var 1 * ZExpr.var 3))
    0 rfl

private theorem z_k_dot_perp (kx ky kz D a0 a1 a2 : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) :
    let ku := kx * a0 + ky * a1 + kz * a2
    kx * (D * D * a0 - kx * ku) + ky * (D * D * a1 - ky * ku) + kz * (D * D * a2 - kz * ku) = 0 := by
  dsimp only
  let ku := kx * a0 + ky * a1 + kz * a2
  have h1 : kx * (D * D * a0 - kx * ku) + ky * (D * D * a1 - ky * ku) + kz * (D * D * a2 - kz * ku) =
      (D * D) * ku - (kx * kx + ky * ky + kz * kz) * ku := by
    rw [z_mul_sub, z_mul_sub, z_mul_sub]
    have hm : ∀ k a : Int, k * (D * D * a) = D * D * (k * a) := fun k a => by
      rw [← z_mul_assoc, z_mul_comm k (D * D), z_mul_assoc]
    have hq : ∀ k : Int, k * (k * ku) = (k * k) * ku := fun k => (z_mul_assoc k k ku).symm
    rw [hm, hm, hm, hq, hq, hq]
    have hre : ∀ p0 q0 p1 q1 p2 q2 : Int,
        (p0 - q0) + (p1 - q1) + (p2 - q2) = (p0 + p1 + p2) - (q0 + q1 + q2) := fun p0 q0 p1 q1 p2 q2 => by
      let v := ZExpr.var
      exact zpoly_eq_of_znorm_eq [p0, q0, p1, q1, p2, q2]
        ((v 0 - v 1) + (v 2 - v 3) + (v 4 - v 5)) ((v 0 + v 2 + v 4) - (v 1 + v 3 + v 5)) rfl
    rw [hre, ← z_mul_add, ← z_mul_add, ← z_add_mul, ← z_add_mul]
  rw [h1, hpy, z_sub_eq_add_neg, z_add_right_neg]

private theorem z_bac_cab_0 (kx ky kz u0 u1 u2 : Int) :
    let cx1 := kz * u0 - kx * u2; let cx2 := kx * u1 - ky * u0
    ky * cx2 - kz * cx1 = kx * (kx * u0 + ky * u1 + kz * u2) - (kx * kx + ky * ky + kz * kz) * u0 :=
  zpoly_eq_of_znorm_eq [kx, ky, kz, u0, u1, u2]
    (ZExpr.var 1 * (ZExpr.var 0 * ZExpr.var 4 - ZExpr.var 1 * ZExpr.var 3) -
     ZExpr.var 2 * (ZExpr.var 2 * ZExpr.var 3 - ZExpr.var 0 * ZExpr.var 5))
    (ZExpr.var 0 * (ZExpr.var 0 * ZExpr.var 3 + ZExpr.var 1 * ZExpr.var 4 + ZExpr.var 2 * ZExpr.var 5) -
     (ZExpr.var 0 * ZExpr.var 0 + ZExpr.var 1 * ZExpr.var 1 + ZExpr.var 2 * ZExpr.var 2) * ZExpr.var 3) rfl

private theorem z_bac_cab_1 (kx ky kz u0 u1 u2 : Int) :
    let cx0 := ky * u2 - kz * u1; let cx2 := kx * u1 - ky * u0
    kz * cx0 - kx * cx2 = ky * (kx * u0 + ky * u1 + kz * u2) - (kx * kx + ky * ky + kz * kz) * u1 :=
  zpoly_eq_of_znorm_eq [kx, ky, kz, u0, u1, u2]
    (ZExpr.var 2 * (ZExpr.var 1 * ZExpr.var 5 - ZExpr.var 2 * ZExpr.var 4) -
     ZExpr.var 0 * (ZExpr.var 0 * ZExpr.var 4 - ZExpr.var 1 * ZExpr.var 3))
    (ZExpr.var 1 * (ZExpr.var 0 * ZExpr.var 3 + ZExpr.var 1 * ZExpr.var 4 + ZExpr.var 2 * ZExpr.var 5) -
     (ZExpr.var 0 * ZExpr.var 0 + ZExpr.var 1 * ZExpr.var 1 + ZExpr.var 2 * ZExpr.var 2) * ZExpr.var 4) rfl

private theorem z_bac_cab_2 (kx ky kz u0 u1 u2 : Int) :
    let cx0 := ky * u2 - kz * u1; let cx1 := kz * u0 - kx * u2
    kx * cx1 - ky * cx0 = kz * (kx * u0 + ky * u1 + kz * u2) - (kx * kx + ky * ky + kz * kz) * u2 :=
  zpoly_eq_of_znorm_eq [kx, ky, kz, u0, u1, u2]
    (ZExpr.var 0 * (ZExpr.var 2 * ZExpr.var 3 - ZExpr.var 0 * ZExpr.var 5) -
     ZExpr.var 1 * (ZExpr.var 1 * ZExpr.var 5 - ZExpr.var 2 * ZExpr.var 4))
    (ZExpr.var 2 * (ZExpr.var 0 * ZExpr.var 3 + ZExpr.var 1 * ZExpr.var 4 + ZExpr.var 2 * ZExpr.var 5) -
     (ZExpr.var 0 * ZExpr.var 0 + ZExpr.var 1 * ZExpr.var 1 + ZExpr.var 2 * ZExpr.var 2) * ZExpr.var 5) rfl

private theorem fh_vec3_idemp (kx ky kz D x0 x1 x2 : Int) (hpy : kx * kx + ky * ky + kz * kz = D * D) :
    let ku := kx * x0 + ky * x1 + kz * x2
    kx * (2 * kx * ku) + ky * (2 * ky * ku) + kz * (2 * kz * ku) = (2 * D * D) * ku := by
  dsimp only
  let ku := kx * x0 + ky * x1 + kz * x2
  have h1 : kx * (2 * kx * ku) + ky * (2 * ky * ku) + kz * (2 * kz * ku) =
      2 * (kx * kx + ky * ky + kz * kz) * ku :=
    zpoly_eq_of_znorm_eq [kx, ky, kz, ku]
      (ZExpr.var 0 * (2 * ZExpr.var 0 * ZExpr.var 3) +
       ZExpr.var 1 * (2 * ZExpr.var 1 * ZExpr.var 3) +
       ZExpr.var 2 * (2 * ZExpr.var 2 * ZExpr.var 3))
      (2 * (ZExpr.var 0 * ZExpr.var 0 + ZExpr.var 1 * ZExpr.var 1 + ZExpr.var 2 * ZExpr.var 2) * ZExpr.var 3) rfl
  rw [h1, hpy, ← z_mul_assoc 2 D D]

theorem c2_fh_p0_idempotent (kx ky kz D : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) (y : Vec6Z) :
    fhP0 kx ky kz (fhP0 kx ky kz y) = vec6Scale (2 * D * D) (fhP0 kx ky kz y) := by
  unfold fhP0 vec6Scale
  dsimp only
  have hu := fh_vec3_idemp kx ky kz D y.u0 y.u1 y.u2 hpy
  have hv := fh_vec3_idemp kx ky kz D y.v0 y.v1 y.v2 hpy
  dsimp only at hu hv
  rw [hu, hv]
  have hsc : ∀ k q : Int, 2 * k * (2 * D * D * q) = 2 * D * D * (2 * k * q) := fun k q =>
    zpoly_eq_of_znorm_eq [k, D, q]
      (2 * ZExpr.var 0 * (2 * ZExpr.var 1 * ZExpr.var 1 * ZExpr.var 2))
      (2 * ZExpr.var 1 * ZExpr.var 1 * (2 * ZExpr.var 0 * ZExpr.var 2)) rfl
  exact vec6_ext (hsc kx _) (hsc ky _) (hsc kz _) (hsc kx _) (hsc ky _) (hsc kz _)

private theorem z_k_dot_fhPPos_u (kx ky kz D a0 a1 a2 b0 b1 b2 : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) :
    let ku := kx * a0 + ky * a1 + kz * a2
    kx * (D * D * a0 - kx * ku - D * (ky * b2 - kz * b1)) +
    ky * (D * D * a1 - ky * ku - D * (kz * b0 - kx * b2)) +
    kz * (D * D * a2 - kz * ku - D * (kx * b1 - ky * b0)) = 0 := by
  dsimp only
  let ku := kx * a0 + ky * a1 + kz * a2
  have h1 :
      kx * (D * D * a0 - kx * ku - D * (ky * b2 - kz * b1)) +
      ky * (D * D * a1 - ky * ku - D * (kz * b0 - kx * b2)) +
      kz * (D * D * a2 - kz * ku - D * (kx * b1 - ky * b0)) =
      (kx * (D * D * a0 - kx * ku) + ky * (D * D * a1 - ky * ku) + kz * (D * D * a2 - kz * ku)) -
      D * (kx * (ky * b2 - kz * b1) + ky * (kz * b0 - kx * b2) + kz * (kx * b1 - ky * b0)) := by
    have hm : ∀ k p c : Int, k * (p - D * c) = k * p - D * (k * c) := fun k p c => by
      rw [z_mul_sub, ← z_mul_assoc, z_mul_comm k D, z_mul_assoc]
    rw [hm kx, hm ky, hm kz, z_mul_add D, z_mul_add D]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [kx * (D * D * a0 - kx * ku), D * (kx * (ky * b2 - kz * b1)),
       ky * (D * D * a1 - ky * ku), D * (ky * (kz * b0 - kx * b2)),
       kz * (D * D * a2 - kz * ku), D * (kz * (kx * b1 - ky * b0))]
      ((v 0 - v 1) + (v 2 - v 3) + (v 4 - v 5)) ((v 0 + v 2 + v 4) - (v 1 + v 3 + v 5)) rfl
  rw [h1, z_k_dot_perp kx ky kz D a0 a1 a2 hpy, z_k_dot_k_cross kx ky kz b0 b1 b2, z_mul_zero]
  rfl

private theorem z_k_dot_fhPPos_v (kx ky kz D a0 a1 a2 b0 b1 b2 : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) :
    let kv := kx * a0 + ky * a1 + kz * a2
    kx * (D * D * a0 - kx * kv + D * (ky * b2 - kz * b1)) +
    ky * (D * D * a1 - ky * kv + D * (kz * b0 - kx * b2)) +
    kz * (D * D * a2 - kz * kv + D * (kx * b1 - ky * b0)) = 0 := by
  dsimp only
  let kv := kx * a0 + ky * a1 + kz * a2
  have h1 :
      kx * (D * D * a0 - kx * kv + D * (ky * b2 - kz * b1)) +
      ky * (D * D * a1 - ky * kv + D * (kz * b0 - kx * b2)) +
      kz * (D * D * a2 - kz * kv + D * (kx * b1 - ky * b0)) =
      (kx * (D * D * a0 - kx * kv) + ky * (D * D * a1 - ky * kv) + kz * (D * D * a2 - kz * kv)) +
      D * (kx * (ky * b2 - kz * b1) + ky * (kz * b0 - kx * b2) + kz * (kx * b1 - ky * b0)) := by
    have hm : ∀ k p c : Int, k * (p + D * c) = k * p + D * (k * c) := fun k p c => by
      rw [z_mul_add, ← z_mul_assoc, z_mul_comm k D, z_mul_assoc]
    rw [hm kx, hm ky, hm kz, z_mul_add D, z_mul_add D]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [kx * (D * D * a0 - kx * kv), D * (kx * (ky * b2 - kz * b1)),
       ky * (D * D * a1 - ky * kv), D * (ky * (kz * b0 - kx * b2)),
       kz * (D * D * a2 - kz * kv), D * (kz * (kx * b1 - ky * b0))]
      ((v 0 + v 1) + (v 2 + v 3) + (v 4 + v 5)) ((v 0 + v 2 + v 4) + (v 1 + v 3 + v 5)) rfl
  rw [h1, z_k_dot_perp kx ky kz D a0 a1 a2 hpy, z_k_dot_k_cross kx ky kz b0 b1 b2, z_mul_zero]
  rfl

theorem c2_fh_p0_ppos_orthogonal (kx ky kz D : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) (y : Vec6Z) :
    fhP0 kx ky kz (fhPPos kx ky kz D y) = vec6Zero := by
  unfold fhP0 fhPPos vec6Zero; dsimp only
  rw [z_k_dot_fhPPos_u kx ky kz D y.u0 y.u1 y.u2 y.v0 y.v1 y.v2 hpy,
      z_k_dot_fhPPos_v kx ky kz D y.v0 y.v1 y.v2 y.u0 y.u1 y.u2 hpy]
  exact vec6_ext (z_mul_zero _) (z_mul_zero _) (z_mul_zero _)
                 (z_mul_zero _) (z_mul_zero _) (z_mul_zero _)

theorem c2_fh_p0_pneg_orthogonal (kx ky kz D : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) (y : Vec6Z) :
    fhP0 kx ky kz (fhPNeg kx ky kz D y) = vec6Zero := by
  have hpy' : kx * kx + ky * ky + kz * kz = (-D) * (-D) := by
    rw [z_neg_mul, z_mul_neg, z_neg_neg]; exact hpy
  rw [fhPNeg_eq_fhPPos_neg kx ky kz D y]
  exact c2_fh_p0_ppos_orthogonal kx ky kz (-D) hpy' y

/-- Mutual Orthogonality `P_+ P_- = 0` under `kx^2 + ky^2 + kz^2 = D^2`, proved via BAC-CAB! -/
theorem c2_fh_ppos_pneg_orthogonal (kx ky kz D : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) (y : Vec6Z) :
    fhPPos kx ky kz D (fhPNeg kx ky kz D y) = vec6Zero := by
  have hku0 : kx * (fhPNeg kx ky kz D y).u0 + ky * (fhPNeg kx ky kz D y).u1 + kz * (fhPNeg kx ky kz D y).u2 = 0 := by
    unfold fhPNeg; dsimp only
    exact z_k_dot_fhPPos_v kx ky kz D y.u0 y.u1 y.u2 y.v0 y.v1 y.v2 hpy
  have hkv0 : kx * (fhPNeg kx ky kz D y).v0 + ky * (fhPNeg kx ky kz D y).v1 + kz * (fhPNeg kx ky kz D y).v2 = 0 := by
    unfold fhPNeg; dsimp only
    exact z_k_dot_fhPPos_u kx ky kz D y.v0 y.v1 y.v2 y.u0 y.u1 y.u2 hpy
  -- Helper for cross-product of a linear combination: k × (d2*v - k*kv - D*(k×u)) = d2*(k×v) - D*(k×(k×u))
  have hcrSub : ∀ a1 a2 c1 c2 b1 b2 p0 p1 : Int,
      p0 * (D * D * a2 - b2 - D * c2) - p1 * (D * D * a1 - b1 - D * c1) =
      D * D * (p0 * a2 - p1 * a1) - (p0 * b2 - p1 * b1) - D * (p0 * c2 - p1 * c1) := by
    intro a1 a2 c1 c2 b1 b2 p0 p1
    have hm1 : p0 * (D * D * a2) = D * D * (p0 * a2) := by rw [← z_mul_assoc, z_mul_comm p0 (D * D), z_mul_assoc]
    have hm2 : p1 * (D * D * a1) = D * D * (p1 * a1) := by rw [← z_mul_assoc, z_mul_comm p1 (D * D), z_mul_assoc]
    have hd1 : p0 * (D * c2) = D * (p0 * c2) := by rw [← z_mul_assoc, z_mul_comm p0 D, z_mul_assoc]
    have hd2 : p1 * (D * c1) = D * (p1 * c1) := by rw [← z_mul_assoc, z_mul_comm p1 D, z_mul_assoc]
    rw [z_mul_sub, z_mul_sub, z_mul_sub, z_mul_sub, hm1, hm2, hd1, hd2, z_mul_sub, z_mul_sub]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [D * D * (p0 * a2), p0 * b2, D * (p0 * c2), D * D * (p1 * a1), p1 * b1, D * (p1 * c1)]
      ((v 0 - v 1 - v 2) - (v 3 - v 4 - v 5)) ((v 0 - v 3) - (v 1 - v 4) - (v 2 - v 5)) rfl
  have hcrAdd : ∀ a1 a2 c1 c2 b1 b2 p0 p1 : Int,
      p0 * (D * D * a2 - b2 + D * c2) - p1 * (D * D * a1 - b1 + D * c1) =
      D * D * (p0 * a2 - p1 * a1) - (p0 * b2 - p1 * b1) + D * (p0 * c2 - p1 * c1) := by
    intro a1 a2 c1 c2 b1 b2 p0 p1
    have hm1 : p0 * (D * D * a2) = D * D * (p0 * a2) := by rw [← z_mul_assoc, z_mul_comm p0 (D * D), z_mul_assoc]
    have hm2 : p1 * (D * D * a1) = D * D * (p1 * a1) := by rw [← z_mul_assoc, z_mul_comm p1 (D * D), z_mul_assoc]
    have hd1 : p0 * (D * c2) = D * (p0 * c2) := by rw [← z_mul_assoc, z_mul_comm p0 D, z_mul_assoc]
    have hd2 : p1 * (D * c1) = D * (p1 * c1) := by rw [← z_mul_assoc, z_mul_comm p1 D, z_mul_assoc]
    rw [z_mul_add, z_mul_sub, z_mul_add, z_mul_sub, hm1, hm2, hd1, hd2, z_mul_sub, z_mul_sub]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq
      [D * D * (p0 * a2), p0 * b2, D * (p0 * c2), D * D * (p1 * a1), p1 * b1, D * (p1 * c1)]
      ((v 0 - v 1 + v 2) - (v 3 - v 4 + v 5)) ((v 0 - v 3) - (v 1 - v 4) + (v 2 - v 5)) rfl
  have hkk0 : ∀ q : Int, ky * (kz * q) - kz * (ky * q) = 0 := fun q => by
    rw [← z_mul_assoc, ← z_mul_assoc, z_mul_comm ky kz, z_sub_eq_add_neg, z_add_right_neg]
  have hkk1 : ∀ q : Int, kz * (kx * q) - kx * (kz * q) = 0 := fun q => by
    rw [← z_mul_assoc, ← z_mul_assoc, z_mul_comm kz kx, z_sub_eq_add_neg, z_add_right_neg]
  have hkk2 : ∀ q : Int, kx * (ky * q) - ky * (kx * q) = 0 := fun q => by
    rw [← z_mul_assoc, ← z_mul_assoc, z_mul_comm kx ky, z_sub_eq_add_neg, z_add_right_neg]
  have hfinU : ∀ k_i ku u_i cxv_i : Int,
      D * D * (D * D * u_i - k_i * ku + D * cxv_i) - k_i * 0 -
      D * (D * D * cxv_i - 0 - D * (k_i * ku - D * D * u_i)) = 0 := fun k_i ku u_i cxv_i => by
    let p := D * D * u_i - k_i * ku
    have hneg : k_i * ku - D * D * u_i = -p :=
      zpoly_eq_of_znorm_eq [D * D * u_i, k_i * ku]
        (ZExpr.var 1 - ZExpr.var 0) (-(ZExpr.var 0 - ZExpr.var 1)) rfl
    rw [z_mul_zero, hneg]
    change D * D * (p + D * cxv_i) - 0 - D * (D * D * cxv_i - 0 - D * (-p)) = 0
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq [D, p, cxv_i]
      (v 0 * v 0 * (v 1 + v 0 * v 2) - 0 - v 0 * (v 0 * v 0 * v 2 - 0 - v 0 * (-v 1))) 0 rfl
  have hfinV : ∀ k_i kv v_i cxu_i : Int,
      D * D * (D * D * v_i - k_i * kv - D * cxu_i) - k_i * 0 +
      D * (D * D * cxu_i - 0 + D * (k_i * kv - D * D * v_i)) = 0 := fun k_i kv v_i cxu_i => by
    let p := D * D * v_i - k_i * kv
    have hneg : k_i * kv - D * D * v_i = -p :=
      zpoly_eq_of_znorm_eq [D * D * v_i, k_i * kv]
        (ZExpr.var 1 - ZExpr.var 0) (-(ZExpr.var 0 - ZExpr.var 1)) rfl
    rw [z_mul_zero, hneg]
    change D * D * (p - D * cxu_i) - 0 + D * (D * D * cxu_i - 0 + D * (-p)) = 0
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq [D, p, cxu_i]
      (v 0 * v 0 * (v 1 - v 0 * v 2) - 0 + v 0 * (v 0 * v 0 * v 2 - 0 + v 0 * (-v 1))) 0 rfl
  unfold fhPPos vec6Zero
  dsimp only
  rw [hku0, hkv0]
  unfold fhPNeg
  dsimp only
  refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only; rw [hcrSub, hkk0, z_bac_cab_0, hpy]; exact hfinU _ _ _ _
  · dsimp only; rw [hcrSub, hkk1, z_bac_cab_1, hpy]; exact hfinU _ _ _ _
  · dsimp only; rw [hcrSub, hkk2, z_bac_cab_2, hpy]; exact hfinU _ _ _ _
  · dsimp only; rw [hcrAdd, hkk0, z_bac_cab_0, hpy]; exact hfinV _ _ _ _
  · dsimp only; rw [hcrAdd, hkk1, z_bac_cab_1, hpy]; exact hfinV _ _ _ _
  · dsimp only; rw [hcrAdd, hkk2, z_bac_cab_2, hpy]; exact hfinV _ _ _ _

/-- Pairwise Inner-Product Orthogonality & Weighted Flux-Helicity Parseval Identity
    for ALL Pythagorean wavevectors `kx^2 + ky^2 + kz^2 = D^2`, ALL gains `(a0, ap, am)`, ALL `y ∈ Z^6`. -/
theorem c2_fh_weighted_parseval (kx ky kz D a0 ap am : Int)
    (hpy : kx * kx + ky * ky + kz * kz = D * D) (y : Vec6Z) :
    let p0 := fhP0 kx ky kz y
    let pp := fhPPos kx ky kz D y
    let pm := fhPNeg kx ky kz D y
    dot6 p0 pp = 0 ∧ dot6 p0 pm = 0 ∧ dot6 pp pm = 0 ∧
    normSq6 (fhEpilogue kx ky kz D a0 ap am y) =
      a0 * a0 * normSq6 p0 + ap * ap * normSq6 pp + am * am * normSq6 pm ∧
    normSq6 p0 + normSq6 pp + normSq6 pm = (2 * D * D) * (2 * D * D) * normSq6 y := by
  dsimp only
  have d0p : dot6 (fhP0 kx ky kz y) (fhPPos kx ky kz D y) = 0 := by
    rw [fhP0_self_adjoint, c2_fh_p0_ppos_orthogonal kx ky kz D hpy y]
    unfold dot6 vec6Zero; dsimp only
    rw [z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero]; rfl
  have d0m : dot6 (fhP0 kx ky kz y) (fhPNeg kx ky kz D y) = 0 := by
    rw [fhP0_self_adjoint, c2_fh_p0_pneg_orthogonal kx ky kz D hpy y]
    unfold dot6 vec6Zero; dsimp only
    rw [z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero]; rfl
  have dpm : dot6 (fhPPos kx ky kz D y) (fhPNeg kx ky kz D y) = 0 := by
    rw [fhPPos_self_adjoint, c2_fh_ppos_pneg_orthogonal kx ky kz D hpy y]
    unfold dot6 vec6Zero; dsimp only
    rw [z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero]; rfl
  have hpyth : ∀ c0 cp cm : Int,
      normSq6 (vec6Add (vec6Scale c0 (fhP0 kx ky kz y))
                (vec6Add (vec6Scale cp (fhPPos kx ky kz D y))
                         (vec6Scale cm (fhPNeg kx ky kz D y)))) =
      c0 * c0 * normSq6 (fhP0 kx ky kz y) +
      cp * cp * normSq6 (fhPPos kx ky kz D y) +
      cm * cm * normSq6 (fhPNeg kx ky kz D y) := by
    intro c0 cp cm
    let p0 := fhP0 kx ky kz y; let pp := fhPPos kx ky kz D y; let pm := fhPNeg kx ky kz D y
    unfold normSq6
    rw [dot6_add_left, dot6_add_left, dot6_add_right, dot6_add_right,
        dot6_add_right, dot6_add_right, dot6_add_right, dot6_add_right,
        dot6_scale_left, dot6_scale_left, dot6_scale_left,
        dot6_scale_left, dot6_scale_left, dot6_scale_left,
        dot6_scale_left, dot6_scale_left, dot6_scale_left,
        dot6_scale_right, dot6_scale_right, dot6_scale_right,
        dot6_scale_right, dot6_scale_right, dot6_scale_right,
        dot6_scale_right, dot6_scale_right, dot6_scale_right]
    have dp0 : dot6 pp p0 = 0 := by rw [dot6_comm]; exact d0p
    have dm0 : dot6 pm p0 = 0 := by rw [dot6_comm]; exact d0m
    have dmp : dot6 pm pp = 0 := by rw [dot6_comm]; exact dpm
    change c0 * (c0 * dot6 p0 p0) + (c0 * (cp * dot6 p0 pp) + c0 * (cm * dot6 p0 pm)) +
      (cp * (c0 * dot6 pp p0) + (cp * (cp * dot6 pp pp) + cp * (cm * dot6 pp pm)) +
      (cm * (c0 * dot6 pm p0) + (cm * (cp * dot6 pm pp) + cm * (cm * dot6 pm pm)))) =
      c0 * c0 * dot6 p0 p0 + cp * cp * dot6 pp pp + cm * cm * dot6 pm pm
    rw [d0p, d0m, dpm, dp0, dm0, dmp]
    let env := [c0, cp, cm, dot6 p0 p0, dot6 pp pp, dot6 pm pm]
    let v := ZExpr.var
    exact zpoly_eq_of_znorm_eq env
      (v 0*(v 0*v 3) + (v 0*(v 1*0) + v 0*(v 2*0)) +
       (v 1*(v 0*0) + (v 1*(v 1*v 4) + v 1*(v 2*0)) +
       (v 2*(v 0*0) + (v 2*(v 1*0) + v 2*(v 2*v 5)))))
      (v 0*v 0*v 3 + v 1*v 1*v 4 + v 2*v 2*v 5) rfl
  refine ⟨d0p, d0m, dpm, hpyth a0 ap am, ?_⟩
  have h111 := hpyth 1 1 1
  have hsc1 : ∀ z : Vec6Z, vec6Scale 1 z = z := fun z =>
    vec6_ext (z_one_mul _) (z_one_mul _) (z_one_mul _) (z_one_mul _) (z_one_mul _) (z_one_mul _)
  rw [hsc1, hsc1, hsc1, c2_fh_resolution_of_identity kx ky kz D y] at h111
  have hlhs : normSq6 (vec6Scale (2 * D * D) y) = (2 * D * D) * (2 * D * D) * normSq6 y := by
    unfold normSq6
    rw [dot6_scale_left, dot6_scale_right, ← z_mul_assoc (2 * D * D) (2 * D * D) (dot6 y y)]
  rw [hlhs, z_one_mul, z_one_mul, z_one_mul, z_one_mul] at h111
  exact h111.symm

-- ============================================================================
-- 5. Sharp C2 Obstructions (`NO_FORCED_BRIDGE`: Non-Symmetry & Non-Pythagorean)
-- ============================================================================

/-- Skew-Hadamard 4x4 orthogonal integer matrix `U` (`U^T U = 4*I_4`, `U ≠ U^T`, `U^2 ≠ 4*I_4`). -/
def skewH4Mul (v : Vec4Z) : Vec4Z :=
  ⟨  v.x0 - v.x1 - v.x2 - v.x3
  ,  v.x0 + v.x1 - v.x2 + v.x3
  ,  v.x0 + v.x1 + v.x2 - v.x3
  ,  v.x0 - v.x1 + v.x2 + v.x3 ⟩

def skewH4TransMul (v : Vec4Z) : Vec4Z :=
  ⟨  v.x0 + v.x1 + v.x2 + v.x3
  , -v.x0 + v.x1 + v.x2 - v.x3
  , -v.x0 - v.x1 + v.x2 + v.x3
  , -v.x0 + v.x1 - v.x2 + v.x3 ⟩

/-- Sharp C2 Obstruction (F2): `skewH4Mul` satisfies exact Parseval (`||U v||^2 = 4 ||v||^2`)
    and `U^T U = 4 I_4`, YET `U` is NOT self-adjoint (`<U e0, e1> ≠ <e0, U e1>`) and
    NOT involutive (`U (U e0) ≠ 4 * e0`)! -/
theorem c2_nonsymm_orthog_obstruction (v : Vec4Z) :
    normSq4 (skewH4Mul v) = 4 * normSq4 v ∧
    skewH4TransMul (skewH4Mul v) = scale4 4 v ∧
    dot4 (skewH4Mul ⟨1, 0, 0, 0⟩) ⟨0, 1, 0, 0⟩ ≠ dot4 ⟨1, 0, 0, 0⟩ (skewH4Mul ⟨0, 1, 0, 0⟩) ∧
    skewH4Mul (skewH4Mul ⟨1, 0, 0, 0⟩) ≠ scale4 4 ⟨1, 0, 0, 0⟩ := by
  have hnorm : normSq4 (skewH4Mul v) = 4 * normSq4 v := by
    let p1 := z_parallelogram (v.x0 - v.x2) (v.x1 + v.x3)
    let p2 := z_parallelogram (v.x0 + v.x2) (v.x1 - v.x3)
    let p3 := z_parallelogram v.x0 v.x2
    let p4 := z_parallelogram v.x1 v.x3
    have h0 : v.x0 - v.x1 - v.x2 - v.x3 = (v.x0 - v.x2) - (v.x1 + v.x3) :=
      zpoly_eq_of_znorm_eq [v.x0, v.x1, v.x2, v.x3]
        (ZExpr.var 0 - ZExpr.var 1 - ZExpr.var 2 - ZExpr.var 3)
        ((ZExpr.var 0 - ZExpr.var 2) - (ZExpr.var 1 + ZExpr.var 3)) rfl
    have h1 : v.x0 + v.x1 - v.x2 + v.x3 = (v.x0 - v.x2) + (v.x1 + v.x3) :=
      zpoly_eq_of_znorm_eq [v.x0, v.x1, v.x2, v.x3]
        (ZExpr.var 0 + ZExpr.var 1 - ZExpr.var 2 + ZExpr.var 3)
        ((ZExpr.var 0 - ZExpr.var 2) + (ZExpr.var 1 + ZExpr.var 3)) rfl
    have h2 : v.x0 + v.x1 + v.x2 - v.x3 = (v.x0 + v.x2) + (v.x1 - v.x3) :=
      zpoly_eq_of_znorm_eq [v.x0, v.x1, v.x2, v.x3]
        (ZExpr.var 0 + ZExpr.var 1 + ZExpr.var 2 - ZExpr.var 3)
        ((ZExpr.var 0 + ZExpr.var 2) + (ZExpr.var 1 - ZExpr.var 3)) rfl
    have h3 : v.x0 - v.x1 + v.x2 + v.x3 = (v.x0 + v.x2) - (v.x1 - v.x3) :=
      zpoly_eq_of_znorm_eq [v.x0, v.x1, v.x2, v.x3]
        (ZExpr.var 0 - ZExpr.var 1 + ZExpr.var 2 + ZExpr.var 3)
        ((ZExpr.var 0 + ZExpr.var 2) - (ZExpr.var 1 - ZExpr.var 3)) rfl
    unfold normSq4 dot4 skewH4Mul; dsimp only
    rw [h0, h1, h2, h3, z_add_assoc, z_add_comm (((v.x0 - v.x2) - (v.x1 + v.x3)) * _),
        ← z_add_assoc, p1, z_add_assoc, p2]
    have hcomb : 2 * ((v.x0 - v.x2) * (v.x0 - v.x2) + (v.x1 + v.x3) * (v.x1 + v.x3)) +
        2 * ((v.x0 + v.x2) * (v.x0 + v.x2) + (v.x1 - v.x3) * (v.x1 - v.x3)) =
        2 * ((v.x0 + v.x2) * (v.x0 + v.x2) + (v.x0 - v.x2) * (v.x0 - v.x2)) +
        2 * ((v.x1 + v.x3) * (v.x1 + v.x3) + (v.x1 - v.x3) * (v.x1 - v.x3)) := by
      let u := ZExpr.var
      exact zpoly_eq_of_znorm_eq
        [(v.x0 - v.x2) * (v.x0 - v.x2), (v.x1 + v.x3) * (v.x1 + v.x3),
         (v.x0 + v.x2) * (v.x0 + v.x2), (v.x1 - v.x3) * (v.x1 - v.x3)]
        (2 * (u 0 + u 1) + 2 * (u 2 + u 3)) (2 * (u 2 + u 0) + 2 * (u 1 + u 3)) rfl
    rw [hcomb, p3, p4]
    exact zpoly_eq_of_znorm_eq [v.x0 * v.x0, v.x1 * v.x1, v.x2 * v.x2, v.x3 * v.x3]
      (2 * (2 * (ZExpr.var 0 + ZExpr.var 2)) + 2 * (2 * (ZExpr.var 1 + ZExpr.var 3)))
      (4 * (ZExpr.var 0 + ZExpr.var 1 + ZExpr.var 2 + ZExpr.var 3)) rfl
  let env := [v.x0, v.x1, v.x2, v.x3]
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  let y0 := a - b - c - d; let y1 := a + b - c + d; let y2 := a + b + c - d; let y3 := a - b + c + d
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · exact vec4_ext
      (zpoly_eq_of_znorm_eq env (y0 + y1 + y2 + y3) (4 * a) rfl)
      (zpoly_eq_of_znorm_eq env (-y0 + y1 + y2 - y3) (4 * b) rfl)
      (zpoly_eq_of_znorm_eq env (-y0 - y1 + y2 + y3) (4 * c) rfl)
      (zpoly_eq_of_znorm_eq env (-y0 + y1 - y2 + y3) (4 * d) rfl)
  · intro h
    change (1 : Int) = -1 at h
    exact Int.noConfusion h
  · intro h
    have hx0 : (skewH4Mul (skewH4Mul ⟨1, 0, 0, 0⟩)).x0 = (scale4 4 ⟨1, 0, 0, 0⟩).x0 :=
      congrArg Vec4Z.x0 h
    change (-2 : Int) = 4 at hx0
    exact Int.noConfusion hx0

/-- Sharp C2 Obstruction (Non-Pythagorean Domain Wall):
    For `k = (1, 1, 1)` (`||k||^2 = 3 ≠ 4 = 2^2`), `P_0` fails idempotency and `P_0 P_+ ≠ 0`. -/
theorem c2_nonpythagorean_fh_obstruction :
    fhP0 1 1 1 (fhP0 1 1 1 ⟨1, 0, 0, 0, 0, 0⟩) ≠
      vec6Scale (2 * 2 * 2) (fhP0 1 1 1 ⟨1, 0, 0, 0, 0, 0⟩) ∧
    fhP0 1 1 1 (fhPPos 1 1 1 2 ⟨1, 0, 0, 0, 0, 0⟩) ≠ vec6Zero := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg Vec6Z.u0 h
    change (12 : Int) = 16 at h0
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Int.ofNat.inj h0)))))))))))))
  · intro h
    have h0 := congrArg Vec6Z.u0 h
    change (2 : Int) = 0 at h0
    exact Nat.noConfusion (Int.ofNat.inj h0)

end F0BaytC1Unify
