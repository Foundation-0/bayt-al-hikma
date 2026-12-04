/-
  F0BaytC1Unify/C1Bridge.lean

  Convergence C1 Exact-Operator Unification & Sharp Obstruction Boundaries
  (Pure-Init Lean 4.36.0, LITERAL ZERO AXIOMS `[]` on every public theorem).

  Unifies:
    1. Hurwitz / Fricke definite quaternion commutator (`bayt-al-hikma` Topic1FrickeCayley)
    2. SU(2) spinor commutator trace (`holosphere` HoloSphereSpinorBarrington)
    3. SO(3) Frobenius commutator norm (`bayt-al-hikma` Topic1FrickeCayley)
    4. Krein indefinite inner-product conservation, eigen-pairing, broken-PT null norm
       (`continuum` KahlerSchurPTKrein.PTKrein) & non-scalar G_3 = diag(3,1,1) UL/LU
       inertia order-split (`holosphere` HoloSphereCrossSpineBridges)
    5. Discrete holonomy: Z_2 tetrahedral Bianchi boundary d^2 = 0 (`bayt-al-hikma`
       ClassicalHeritageAtlas) & 4-lane associative quaternion prefix scan (`holosphere`)
    6. Sharp C1 obstructions (NO_FORCED_BRIDGE):
       - Split GL_2(Z) Fricke nonpositivity + cfMatrix [5,3] strict negative witness (-1156 < 0)
       - Non-unit norm ||A||^2 = 2 mismatch against naive SU(2) formula 1 - 2*crossSq
       - Obtuse/antipodal Cayley quadratic sign flip (d < n)
       - Abelian U(1) vanishing commutator defect
-/

import F0BaytC1Unify.IntRingNorm

namespace F0BaytC1Unify

-- ============================================================================
-- 1. Carriers: Quat4Z (Fricke/Hurwitz), QuatZ (SU(2) Spinor), Mat2Z, GaussInt, Mat3Z
-- ============================================================================

structure Quat4Z where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving Repr

structure QuatZ where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving Repr

structure Mat2Z where
  p : Int
  q : Int
  r : Int
  s : Int
  deriving Repr

structure GaussInt where
  re : Int
  im : Int
  deriving Repr

structure GVec2 where
  v0 : GaussInt
  v1 : GaussInt
  deriving Repr

structure GMat2 where
  a00 : GaussInt
  a01 : GaussInt
  a10 : GaussInt
  a11 : GaussInt
  deriving Repr

structure Vec3Z where
  x : Int
  y : Int
  z : Int
  deriving Repr

structure Mat3Z where
  r0 : Vec3Z
  r1 : Vec3Z
  r2 : Vec3Z
  deriving Repr

-- ============================================================================
-- 2. Fricke/Hurwitz (`Quat4Z`) & SU(2) Spinor (`QuatZ`) Operators + Typed Map Φ
-- ============================================================================

def frickeDisc (a b x y z : Int) : Int :=
  4 * a * b - b * x * x - a * y * y - z * z + x * y * z

def quatConj4 (q : Quat4Z) : Quat4Z := ⟨q.w, -q.x, -q.y, -q.z⟩
def quatSub4 (p q : Quat4Z) : Quat4Z := ⟨p.w - q.w, p.x - q.x, p.y - q.y, p.z - q.z⟩

def quatMul4 (p q : Quat4Z) : Quat4Z :=
  ⟨ p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z
  , p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y
  , p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x
  , p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w ⟩

def quatNormSq4 (q : Quat4Z) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

def quatDot4 (p q : Quat4Z) : Int :=
  p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

def crossSq3 (p q : Quat4Z) : Int :=
  let cx := p.y * q.z - p.z * q.y
  let cy := p.z * q.x - p.x * q.z
  let cz := p.x * q.y - p.y * q.x
  cx * cx + cy * cy + cz * cz

def frickeComm (A B : Quat4Z) : Quat4Z :=
  quatMul4 (quatMul4 A B) (quatMul4 (quatConj4 A) (quatConj4 B))

def qzConj (q : QuatZ) : QuatZ := ⟨q.w, -q.x, -q.y, -q.z⟩

def qzMul (p q : QuatZ) : QuatZ :=
  ⟨ p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z
  , p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y
  , p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x
  , p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w ⟩

def qzInner (p q : QuatZ) : Int :=
  p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

def qzNormSq (q : QuatZ) : Int := qzInner q q

def qzCrossNormSq (a b : QuatZ) : Int :=
  let cx := a.y * b.z - a.z * b.y
  let cy := a.z * b.x - a.x * b.z
  let cz := a.x * b.y - a.y * b.x
  cx * cx + cy * cy + cz * cz

def qzCommRaw (a b : QuatZ) : QuatZ :=
  qzMul (qzMul a b) (qzMul (qzConj a) (qzConj b))

/-- Exact typed coordinate isomorphism Φ : Quat4Z → QuatZ. -/
def phiFrickeToSU2 (q : Quat4Z) : QuatZ := ⟨q.w, q.x, q.y, q.z⟩

/-- Exact inverse isomorphism Φ⁻¹ : QuatZ → Quat4Z. -/
def phiSU2ToFricke (q : QuatZ) : Quat4Z := ⟨q.w, q.x, q.y, q.z⟩

theorem c1_phi_left_inv (q : Quat4Z) : phiSU2ToFricke (phiFrickeToSU2 q) = q := by
  cases q; rfl

theorem c1_phi_right_inv (q : QuatZ) : phiFrickeToSU2 (phiSU2ToFricke q) = q := by
  cases q; rfl

theorem c1_phi_mul_hom (A B : Quat4Z) :
    phiFrickeToSU2 (quatMul4 A B) = qzMul (phiFrickeToSU2 A) (phiFrickeToSU2 B) := rfl

theorem c1_phi_conj_hom (A : Quat4Z) :
    phiFrickeToSU2 (quatConj4 A) = qzConj (phiFrickeToSU2 A) := rfl

theorem c1_phi_normSq_preserved (A : Quat4Z) :
    qzNormSq (phiFrickeToSU2 A) = quatNormSq4 A := rfl

theorem c1_phi_crossSq_preserved (A B : Quat4Z) :
    qzCrossNormSq (phiFrickeToSU2 A) (phiFrickeToSU2 B) = crossSq3 A B := rfl

/-- Exact 4-component operator commutation: Φ ∘ comm_Fricke = comm_SU2 ∘ Φ. -/
theorem c1_comm_coord_ident (A B : Quat4Z) :
    phiFrickeToSU2 (frickeComm A B) = qzCommRaw (phiFrickeToSU2 A) (phiFrickeToSU2 B) := rfl

-- ============================================================================
-- 3. Reified Zero-Axiom Polynomial Helpers for C1 Identities
-- ============================================================================

private abbrev QZExpr := ZExpr × ZExpr × ZExpr × ZExpr

private def qMulE (p q : QZExpr) : QZExpr :=
  ( p.1 * q.1     - p.2.1 * q.2.1   - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2
  , p.1 * q.2.1   + p.2.1 * q.1     + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1
  , p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1     + p.2.2.2 * q.2.1
  , p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1   + p.2.2.2 * q.1 )

private def qConjE (q : QZExpr) : QZExpr := (q.1, -q.2.1, -q.2.2.1, -q.2.2.2)

private def qSubE (p q : QZExpr) : QZExpr :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1, p.2.2.2 - q.2.2.2)

private def qNormE (q : QZExpr) : ZExpr :=
  q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2

private def qDotE (p q : QZExpr) : ZExpr :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2

private def qCrossSqE (p q : QZExpr) : ZExpr :=
  let cx := p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1
  let cy := p.2.2.2 * q.2.1   - p.2.1   * q.2.2.2
  let cz := p.2.1   * q.2.2.1 - p.2.2.1 * q.2.1
  cx * cx + cy * cy + cz * cz

private def frickeDiscE (pa pb px py pz : ZExpr) : ZExpr :=
  4 * pa * pb - pb * px * px - pa * py * py - pz * pz + px * py * pz

private def c1CommW_eq_Dot_Pair : ZExpr × ZExpr :=
  let a : QZExpr := (.var 0, .var 1, .var 2, .var 3)
  let b : QZExpr := (.var 4, .var 5, .var 6, .var 7)
  ((qMulE (qMulE a b) (qMulE (qConjE a) (qConjE b))).1, qDotE (qMulE a b) (qMulE b a))

private def c1Dot_eq_NormCross_Pair : ZExpr × ZExpr :=
  let a : QZExpr := (.var 0, .var 1, .var 2, .var 3)
  let b : QZExpr := (.var 4, .var 5, .var 6, .var 7)
  (qDotE (qMulE a b) (qMulE b a), qNormE a * qNormE b - 2 * qCrossSqE a b)

private def c1EulerFourSq_Pair : ZExpr × ZExpr :=
  let a : QZExpr := (.var 0, .var 1, .var 2, .var 3)
  let b : QZExpr := (.var 4, .var 5, .var 6, .var 7)
  (qNormE (qMulE a b), qNormE a * qNormE b)

private def c1CommSubNorm_Pair : ZExpr × ZExpr :=
  let a : QZExpr := (.var 0, .var 1, .var 2, .var 3)
  let b : QZExpr := (.var 4, .var 5, .var 6, .var 7)
  (qNormE (qSubE (qMulE a b) (qMulE b a)), 4 * qCrossSqE a b)

private def c1FrickeLagrange_Pair : ZExpr × ZExpr :=
  let aw := ZExpr.var 0; let bw := ZExpr.var 1
  let na3 := ZExpr.var 2; let nb3 := ZExpr.var 3; let dt3 := ZExpr.var 4
  (frickeDiscE (aw * aw + na3) (bw * bw + nb3) (2 * aw) (2 * bw) (2 * (aw * bw - dt3)),
   4 * (na3 * nb3 - dt3 * dt3))

private def c1Lagrange3_Pair : ZExpr × ZExpr :=
  let ax := ZExpr.var 0; let ay := ZExpr.var 1; let az := ZExpr.var 2
  let bx := ZExpr.var 3; let by_ := ZExpr.var 4; let bz := ZExpr.var 5
  let na3 := ax * ax + ay * ay + az * az
  let nb3 := bx * bx + by_ * by_ + bz * bz
  let dt3 := ax * bx + ay * by_ + az * bz
  let cx := ay * bz - az * by_; let cy := az * bx - ax * bz; let cz := ax * by_ - ay * bx
  (na3 * nb3 - dt3 * dt3, cx * cx + cy * cy + cz * cz)

private def c1QuatAssocPairs : (ZExpr × ZExpr) × (ZExpr × ZExpr) × (ZExpr × ZExpr) × (ZExpr × ZExpr) :=
  let a : QZExpr := (.var 0, .var 1, .var 2, .var 3)
  let b : QZExpr := (.var 4, .var 5, .var 6, .var 7)
  let c : QZExpr := (.var 8, .var 9, .var 10, .var 11)
  let lhs := qMulE (qMulE a b) c
  let rhs := qMulE a (qMulE b c)
  ((lhs.1, rhs.1), (lhs.2.1, rhs.2.1), (lhs.2.2.1, rhs.2.2.1), (lhs.2.2.2, rhs.2.2.2))

/-- Master C1 Identity: `comm.w = ||A||^2 ||B||^2 - 2 * crossSq` across BOTH Fricke and SU(2) carriers. -/
theorem c1_comm_w_universal (A B : Quat4Z) :
    (frickeComm A B).w = quatNormSq4 A * quatNormSq4 B - 2 * crossSq3 A B ∧
    (qzCommRaw (phiFrickeToSU2 A) (phiFrickeToSU2 B)).w =
      qzNormSq (phiFrickeToSU2 A) * qzNormSq (phiFrickeToSU2 B) -
        2 * qzCrossNormSq (phiFrickeToSU2 A) (phiFrickeToSU2 B) := by
  let env := [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z]
  have h1 : (frickeComm A B).w = quatDot4 (quatMul4 A B) (quatMul4 B A) :=
    zpoly_eq_of_znorm_eq env c1CommW_eq_Dot_Pair.1 c1CommW_eq_Dot_Pair.2 rfl
  have h2 : quatDot4 (quatMul4 A B) (quatMul4 B A) =
      quatNormSq4 A * quatNormSq4 B - 2 * crossSq3 A B :=
    zpoly_eq_of_znorm_eq env c1Dot_eq_NormCross_Pair.1 c1Dot_eq_NormCross_Pair.2 rfl
  have hw : (frickeComm A B).w = quatNormSq4 A * quatNormSq4 B - 2 * crossSq3 A B :=
    Eq.trans h1 h2
  exact ⟨hw, hw⟩

/-- Commutator scalar-part equals inner product `<A B, B A>`. -/
theorem c1_comm_dot_identity (A B : Quat4Z) :
    (frickeComm A B).w = quatDot4 (quatMul4 A B) (quatMul4 B A) :=
  zpoly_eq_of_znorm_eq [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z]
    c1CommW_eq_Dot_Pair.1 c1CommW_eq_Dot_Pair.2 rfl

/-- Hurwitz / Euler 4-square norm composition law and commutator norm law. -/
theorem c1_hurwitz_norm_composition (A B : Quat4Z) :
    quatNormSq4 (quatMul4 A B) = quatNormSq4 A * quatNormSq4 B ∧
    quatNormSq4 (frickeComm A B) =
      (quatNormSq4 A * quatNormSq4 B) * (quatNormSq4 A * quatNormSq4 B) := by
  have hmul : ∀ P Q : Quat4Z, quatNormSq4 (quatMul4 P Q) = quatNormSq4 P * quatNormSq4 Q :=
    fun P Q =>
      zpoly_eq_of_znorm_eq [P.w, P.x, P.y, P.z, Q.w, Q.x, Q.y, Q.z]
        c1EulerFourSq_Pair.1 c1EulerFourSq_Pair.2 rfl
  have hconj : ∀ P : Quat4Z, quatNormSq4 (quatConj4 P) = quatNormSq4 P := by
    intro P
    change P.w * P.w + (-P.x) * (-P.x) + (-P.y) * (-P.y) + (-P.z) * (-P.z) =
      P.w * P.w + P.x * P.x + P.y * P.y + P.z * P.z
    rw [z_neg_mul, z_mul_neg, z_neg_neg,
        z_neg_mul, z_mul_neg, z_neg_neg,
        z_neg_mul, z_mul_neg, z_neg_neg]
  refine ⟨hmul A B, ?_⟩
  unfold frickeComm
  rw [hmul, hmul, hmul, hconj, hconj]

/-- Definite Fricke discriminant equals additive commutator squared norm `= 4 * crossSq3 A B`. -/
theorem c1_fricke_disc_lagrange_comm (A B : Quat4Z) :
    frickeDisc (quatNormSq4 A) (quatNormSq4 B) (2 * A.w) (2 * B.w) (2 * (quatMul4 A B).w) =
      quatNormSq4 (quatSub4 (quatMul4 A B) (quatMul4 B A)) ∧
    quatNormSq4 (quatSub4 (quatMul4 A B) (quatMul4 B A)) = 4 * crossSq3 A B := by
  let na3 := A.x * A.x + A.y * A.y + A.z * A.z
  let nb3 := B.x * B.x + B.y * B.y + B.z * B.z
  let dt3 := A.x * B.x + A.y * B.y + A.z * B.z
  have hnA : quatNormSq4 A = A.w * A.w + na3 := by
    unfold quatNormSq4
    rw [z_add_assoc (A.w * A.w), z_add_assoc (A.w * A.w)]
  have hnB : quatNormSq4 B = B.w * B.w + nb3 := by
    unfold quatNormSq4
    rw [z_add_assoc (B.w * B.w), z_add_assoc (B.w * B.w)]
  have hz2 : (quatMul4 A B).w = A.w * B.w - dt3 := by
    change A.w * B.w - A.x * B.x - A.y * B.y - A.z * B.z =
      A.w * B.w - (A.x * B.x + A.y * B.y + A.z * B.z)
    rw [z_sub_eq_add_neg, z_sub_eq_add_neg, z_sub_eq_add_neg, z_sub_eq_add_neg,
        z_neg_add, z_neg_add, z_add_assoc, z_add_assoc, z_add_assoc]
  have hlag : na3 * nb3 - dt3 * dt3 = crossSq3 A B :=
    zpoly_eq_of_znorm_eq [A.x, A.y, A.z, B.x, B.y, B.z] c1Lagrange3_Pair.1 c1Lagrange3_Pair.2 rfl
  have hfr : frickeDisc (A.w * A.w + na3) (B.w * B.w + nb3) (2 * A.w) (2 * B.w) (2 * (A.w * B.w - dt3)) =
      4 * (na3 * nb3 - dt3 * dt3) :=
    zpoly_eq_of_znorm_eq [A.w, B.w, na3, nb3, dt3] c1FrickeLagrange_Pair.1 c1FrickeLagrange_Pair.2 rfl
  have hcomm : quatNormSq4 (quatSub4 (quatMul4 A B) (quatMul4 B A)) = 4 * crossSq3 A B :=
    zpoly_eq_of_znorm_eq [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z]
      c1CommSubNorm_Pair.1 c1CommSubNorm_Pair.2 rfl
  rw [hnA, hnB, hz2, hfr, hlag, hcomm]
  exact ⟨rfl, rfl⟩

/-- Unit SU(2) specialization: when `||A||^2 = ||B||^2 = 1`, `Re([A, B]) = 1 - 2 * ||a × b||^2`. -/
theorem c1_unit_su2_reduction (A B : Quat4Z)
    (hA : quatNormSq4 A = 1) (hB : quatNormSq4 B = 1) :
    (frickeComm A B).w = 1 - 2 * crossSq3 A B := by
  have h := (c1_comm_w_universal A B).1
  rw [hA, hB, z_one_mul] at h
  exact h

/-- Sharp C1 Obstruction (F2): Non-unit norm `||A||^2 = 2, ||B||^2 = 1` strictly breaks naive SU(2) `1 - 2*crossSq`. -/
theorem c1_nonunit_scale_obstruction (A B : Quat4Z)
    (hA : quatNormSq4 A = 2) (hB : quatNormSq4 B = 1) :
    (frickeComm A B).w = 2 - 2 * crossSq3 A B ∧
    (frickeComm A B).w ≠ 1 - 2 * crossSq3 A B := by
  have h := (c1_comm_w_universal A B).1
  rw [hA, hB, z_mul_one] at h
  refine ⟨h, ?_⟩
  intro hbad
  rw [h] at hbad
  have hdiff : (2 - 2 * crossSq3 A B) - (1 - 2 * crossSq3 A B) = 0 := by
    rw [hbad, z_sub_eq_add_neg, z_add_right_neg]
  have hval : (2 - 2 * crossSq3 A B) - (1 - 2 * crossSq3 A B) = (1 : Int) := by
    let c := 2 * crossSq3 A B
    change (2 - c) - (1 - c) = 1
    rw [z_sub_eq_add_neg, z_sub_eq_add_neg, z_sub_eq_add_neg, z_neg_add, z_neg_neg,
        z_add_assoc, ← z_add_assoc (-c), z_add_comm (-c) (-1), z_add_assoc (-1),
        z_add_left_neg, z_add_zero]
    rfl
  rw [hval] at hdiff
  exact Nat.noConfusion (Int.ofNat.inj hdiff)

/-- Associativity of quaternion multiplication & 4-lane holonomy scan (`Hillis-Steele = sequential`). -/
theorem c1_quat_mul_assoc (A B C : Quat4Z) :
    quatMul4 (quatMul4 A B) C = quatMul4 A (quatMul4 B C) := by
  let env := [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z, C.w, C.x, C.y, C.z]
  have hw : (quatMul4 (quatMul4 A B) C).w = (quatMul4 A (quatMul4 B C)).w :=
    zpoly_eq_of_znorm_eq env c1QuatAssocPairs.1.1 c1QuatAssocPairs.1.2 rfl
  have hx : (quatMul4 (quatMul4 A B) C).x = (quatMul4 A (quatMul4 B C)).x :=
    zpoly_eq_of_znorm_eq env c1QuatAssocPairs.2.1.1 c1QuatAssocPairs.2.1.2 rfl
  have hy : (quatMul4 (quatMul4 A B) C).y = (quatMul4 A (quatMul4 B C)).y :=
    zpoly_eq_of_znorm_eq env c1QuatAssocPairs.2.2.1.1 c1QuatAssocPairs.2.2.1.2 rfl
  have hz : (quatMul4 (quatMul4 A B) C).z = (quatMul4 A (quatMul4 B C)).z :=
    zpoly_eq_of_znorm_eq env c1QuatAssocPairs.2.2.2.1 c1QuatAssocPairs.2.2.2.2 rfl
  cases hL : quatMul4 (quatMul4 A B) C with
  | mk lw lx ly lz =>
    cases hR : quatMul4 A (quatMul4 B C) with
    | mk rw_ rx ry rz =>
      rw [hL, hR] at hw hx hy hz
      change lw = rw_ at hw
      change lx = rx at hx
      change ly = ry at hy
      change lz = rz at hz
      rw [hw, hx, hy, hz]

theorem c1_quat_scan_assoc_4 (q0 q1 q2 q3 : Quat4Z) :
    quatMul4 (quatMul4 (quatMul4 q0 q1) q2) q3 =
      quatMul4 (quatMul4 q0 q1) (quatMul4 q2 q3) :=
  c1_quat_mul_assoc (quatMul4 q0 q1) q2 q3

-- ============================================================================
-- 4. SO(3) Frobenius Commutator Bridge (Exact Polynomial)
-- ============================================================================

/-- Adjoint SO(3) rotation matrix scaled by `||q||^2` (exact integer entries). -/
def so3Scaled (q : Quat4Z) : Mat3Z :=
  let n := quatNormSq4 q
  ⟨ ⟨n - 2 * (q.y * q.y + q.z * q.z), 2 * (q.x * q.y - q.w * q.z), 2 * (q.x * q.z + q.w * q.y)⟩
  , ⟨2 * (q.x * q.y + q.w * q.z), n - 2 * (q.x * q.x + q.z * q.z), 2 * (q.y * q.z - q.w * q.x)⟩
  , ⟨2 * (q.x * q.z - q.w * q.y), 2 * (q.y * q.z + q.w * q.x), n - 2 * (q.x * q.x + q.y * q.y)⟩ ⟩

def vec3Dot (u v : Vec3Z) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def vec3Sub (u v : Vec3Z) : Vec3Z := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def vec3Scale (s : Int) (v : Vec3Z) : Vec3Z := ⟨s * v.x, s * v.y, s * v.z⟩

def mat3Trans (m : Mat3Z) : Mat3Z :=
  ⟨ ⟨m.r0.x, m.r1.x, m.r2.x⟩
  , ⟨m.r0.y, m.r1.y, m.r2.y⟩
  , ⟨m.r0.z, m.r1.z, m.r2.z⟩ ⟩

def mat3Mul (a b : Mat3Z) : Mat3Z :=
  let bt := mat3Trans b
  ⟨ ⟨vec3Dot a.r0 bt.r0, vec3Dot a.r0 bt.r1, vec3Dot a.r0 bt.r2⟩
  , ⟨vec3Dot a.r1 bt.r0, vec3Dot a.r1 bt.r1, vec3Dot a.r1 bt.r2⟩
  , ⟨vec3Dot a.r2 bt.r0, vec3Dot a.r2 bt.r1, vec3Dot a.r2 bt.r2⟩ ⟩

def mat3Sub (a b : Mat3Z) : Mat3Z :=
  ⟨vec3Sub a.r0 b.r0, vec3Sub a.r1 b.r1, vec3Sub a.r2 b.r2⟩

def mat3Scale (s : Int) (m : Mat3Z) : Mat3Z :=
  ⟨vec3Scale s m.r0, vec3Scale s m.r1, vec3Scale s m.r2⟩

def mat3Cong (p m : Mat3Z) : Mat3Z := mat3Mul (mat3Trans p) (mat3Mul m p)

def mat3FrobSq (m : Mat3Z) : Int :=
  vec3Dot m.r0 m.r0 + vec3Dot m.r1 m.r1 + vec3Dot m.r2 m.r2

/-- SO(3) trace bridge: `tr(R(A)) = 4*A.w^2 - ||A||^2` (exact integer form). -/
theorem c1_so3_trace_bridge (A : Quat4Z) :
    let R := so3Scaled A
    R.r0.x + R.r1.y + R.r2.z = 4 * (A.w * A.w) - quatNormSq4 A := by
  let e : ZExpr :=
    let w := ZExpr.var 0; let x := ZExpr.var 1; let y := ZExpr.var 2; let z := ZExpr.var 3
    let n := w * w + x * x + y * y + z * z
    (n - 2 * (y * y + z * z)) + (n - 2 * (x * x + z * z)) + (n - 2 * (x * x + y * y))
  let rhs : ZExpr :=
    let w := ZExpr.var 0; let x := ZExpr.var 1; let y := ZExpr.var 2; let z := ZExpr.var 3
    4 * (w * w) - (w * w + x * x + y * y + z * z)
  exact zpoly_eq_of_znorm_eq [A.w, A.x, A.y, A.z] e rhs rfl

/-- SO(3) Frobenius-squared commutator exact law via commutator trace `comm.w`:
    `32 * crossSq3 A B * (||A||^2 ||B||^2 - crossSq3 A B)` factors as
    `16 * (||A||^2 ||B||^2 - (frickeComm A B).w) * (||A||^2 ||B||^2 + (frickeComm A B).w) / 2`,
    equivalently `8 * (||A||^2 ||B||^2 - (frickeComm A B).w) * (||A||^2 ||B||^2 + (frickeComm A B).w) =
    32 * crossSq3 A B * (||A||^2 ||B||^2 - crossSq3 A B)`. -/
theorem c1_so3_frob_from_comm_w (A B : Quat4Z) :
    let P := quatNormSq4 A * quatNormSq4 B
    let w := (frickeComm A B).w
    8 * (P - w) * (P + w) = 32 * crossSq3 A B * (P - crossSq3 A B) := by
  dsimp only
  have hw : (frickeComm A B).w = quatNormSq4 A * quatNormSq4 B - 2 * crossSq3 A B :=
    (c1_comm_w_universal A B).1
  rw [hw]
  let P := quatNormSq4 A * quatNormSq4 B
  let C := crossSq3 A B
  let e1 : ZExpr := 8 * (ZExpr.var 0 - (ZExpr.var 0 - 2 * ZExpr.var 1)) *
    (ZExpr.var 0 + (ZExpr.var 0 - 2 * ZExpr.var 1))
  let e2 : ZExpr := 32 * ZExpr.var 1 * (ZExpr.var 0 - ZExpr.var 1)
  exact zpoly_eq_of_znorm_eq [P, C] e1 e2 rfl

-- ============================================================================
-- 5. Krein Indefinite Inner Product (`GaussInt` 2x2) & Non-Scalar G_3 Split (3x3)
-- ============================================================================

def gZero : GaussInt := ⟨0, 0⟩
def gOne : GaussInt := ⟨1, 0⟩
def gConj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def gAdd (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def gSub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def gMul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def gInner2 (u v : GVec2) : GaussInt :=
  gAdd (gMul (gConj u.v0) v.v0) (gMul (gConj u.v1) v.v1)

def gMatVec2 (M : GMat2) (v : GVec2) : GVec2 :=
  ⟨ gAdd (gMul M.a00 v.v0) (gMul M.a01 v.v1)
  , gAdd (gMul M.a10 v.v0) (gMul M.a11 v.v1) ⟩

def gMatMul2 (A B : GMat2) : GMat2 :=
  ⟨ gAdd (gMul A.a00 B.a00) (gMul A.a01 B.a10)
  , gAdd (gMul A.a00 B.a01) (gMul A.a01 B.a11)
  , gAdd (gMul A.a10 B.a00) (gMul A.a11 B.a10)
  , gAdd (gMul A.a10 B.a01) (gMul A.a11 B.a11) ⟩

def gConjTrans2 (M : GMat2) : GMat2 :=
  ⟨gConj M.a00, gConj M.a10, gConj M.a01, gConj M.a11⟩

def gVecSmul2 (lam : GaussInt) (v : GVec2) : GVec2 :=
  ⟨gMul lam v.v0, gMul lam v.v1⟩

def kreinInner2 (eta : GMat2) (u v : GVec2) : GaussInt :=
  gInner2 u (gMatVec2 eta v)

def IsPseudoHermitian2 (eta H : GMat2) : Prop :=
  gMatMul2 eta H = gMatMul2 (gConjTrans2 H) eta

private theorem g_ext {a b : GaussInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a with
  | mk r1 i1 =>
    cases b with
    | mk r2 i2 =>
      dsimp only at hre him
      rw [hre, him]

private theorem g_add_assoc (a b c : GaussInt) : gAdd (gAdd a b) c = gAdd a (gAdd b c) :=
  g_ext (z_add_assoc a.re b.re c.re) (z_add_assoc a.im b.im c.im)

private theorem g_add_comm (a b : GaussInt) : gAdd a b = gAdd b a :=
  g_ext (z_add_comm a.re b.re) (z_add_comm a.im b.im)

private theorem g_mul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  let env := [a.re, a.im, b.re, b.im]
  let v := ZExpr.var
  exact g_ext
    (zpoly_eq_of_znorm_eq env (v 0 * v 2 - v 1 * v 3) (v 2 * v 0 - v 3 * v 1) rfl)
    (zpoly_eq_of_znorm_eq env (v 0 * v 3 + v 1 * v 2) (v 2 * v 1 + v 3 * v 0) rfl)

private theorem g_mul_assoc (a b c : GaussInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  let env := [a.re, a.im, b.re, b.im, c.re, c.im]
  let v := ZExpr.var
  exact g_ext
    (zpoly_eq_of_znorm_eq env
      ((v 0 * v 2 - v 1 * v 3) * v 4 - (v 0 * v 3 + v 1 * v 2) * v 5)
      (v 0 * (v 2 * v 4 - v 3 * v 5) - v 1 * (v 2 * v 5 + v 3 * v 4)) rfl)
    (zpoly_eq_of_znorm_eq env
      ((v 0 * v 2 - v 1 * v 3) * v 5 + (v 0 * v 3 + v 1 * v 2) * v 4)
      (v 0 * (v 2 * v 5 + v 3 * v 4) + v 1 * (v 2 * v 4 - v 3 * v 5)) rfl)

private theorem g_mul_add (a b c : GaussInt) : gMul a (gAdd b c) = gAdd (gMul a b) (gMul a c) := by
  let env := [a.re, a.im, b.re, b.im, c.re, c.im]
  let v := ZExpr.var
  exact g_ext
    (zpoly_eq_of_znorm_eq env
      (v 0 * (v 2 + v 4) - v 1 * (v 3 + v 5))
      ((v 0 * v 2 - v 1 * v 3) + (v 0 * v 4 - v 1 * v 5)) rfl)
    (zpoly_eq_of_znorm_eq env
      (v 0 * (v 3 + v 5) + v 1 * (v 2 + v 4))
      ((v 0 * v 3 + v 1 * v 2) + (v 0 * v 5 + v 1 * v 4)) rfl)

private theorem g_add_mul (a b c : GaussInt) : gMul (gAdd a b) c = gAdd (gMul a c) (gMul b c) := by
  rw [g_mul_comm (gAdd a b) c, g_mul_add c a b, g_mul_comm c a, g_mul_comm c b]

private theorem g_conj_add (a b : GaussInt) : gConj (gAdd a b) = gAdd (gConj a) (gConj b) :=
  g_ext rfl (z_neg_add a.im b.im)

private theorem g_conj_mul (a b : GaussInt) : gConj (gMul a b) = gMul (gConj a) (gConj b) := by
  let env := [a.re, a.im, b.re, b.im]
  let v := ZExpr.var
  exact g_ext
    (zpoly_eq_of_znorm_eq env (v 0 * v 2 - v 1 * v 3) (v 0 * v 2 - (-v 1) * (-v 3)) rfl)
    (zpoly_eq_of_znorm_eq env (-(v 0 * v 3 + v 1 * v 2)) (v 0 * (-v 3) + (-v 1) * v 2) rfl)

private theorem g_four_swap (p q r s : GaussInt) :
    gAdd (gAdd p q) (gAdd r s) = gAdd (gAdd p r) (gAdd q s) := by
  rw [g_add_assoc p q (gAdd r s), ← g_add_assoc q r s, g_add_comm q r,
      g_add_assoc r q s, ← g_add_assoc p r (gAdd q s)]

private theorem g_mul_eq_zero {a b : GaussInt} (h : gMul a b = gZero) : a = gZero ∨ b = gZero := by
  have hre : a.re * b.re - a.im * b.im = 0 := congrArg GaussInt.re h
  have him : a.re * b.im + a.im * b.re = 0 := congrArg GaussInt.im h
  have hnorm : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) = 0 := by
    have hbrah : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) =
        (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
        (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) := by
      let e1 : ZExpr := (ZExpr.var 0 * ZExpr.var 0 + ZExpr.var 1 * ZExpr.var 1) *
        (ZExpr.var 2 * ZExpr.var 2 + ZExpr.var 3 * ZExpr.var 3)
      let e2 : ZExpr :=
        (ZExpr.var 0 * ZExpr.var 2 - ZExpr.var 1 * ZExpr.var 3) *
          (ZExpr.var 0 * ZExpr.var 2 - ZExpr.var 1 * ZExpr.var 3) +
        (ZExpr.var 0 * ZExpr.var 3 + ZExpr.var 1 * ZExpr.var 2) *
          (ZExpr.var 0 * ZExpr.var 3 + ZExpr.var 1 * ZExpr.var 2)
      exact zpoly_eq_of_znorm_eq [a.re, a.im, b.re, b.im] e1 e2 rfl
    rw [hbrah, hre, him]
    rfl
  cases z_mul_eq_zero hnorm with
  | inl ha0 =>
    have hsum : ∀ x y : Int, x * x + y * y = 0 → x = 0 ∧ y = 0 := by
      intro x y hxy
      have hx0 : x = 0 := by
        cases hx : x with
        | ofNat m =>
          cases m with
          | zero => rfl
          | succ k =>
            have hp := z_add_pos_nonneg (z_sq_pos_of_ne_zero (Int.ofNat (k + 1))
              (fun h0 => Nat.noConfusion (Int.ofNat.inj h0))) (z_sq_nonneg y)
            rw [hx] at hxy; rw [hxy] at hp
            exact False.elim (z_lt_irrefl 0 hp)
        | negSucc k =>
          have hp := z_add_pos_nonneg (z_sq_pos_of_ne_zero (Int.negSucc k)
            (fun h0 => Int.noConfusion h0)) (z_sq_nonneg y)
          rw [hx] at hxy; rw [hxy] at hp
          exact False.elim (z_lt_irrefl 0 hp)
      rw [hx0, z_zero_mul, z_zero_add] at hxy
      exact ⟨hx0, (z_sq_eq_zero_iff y).mp hxy⟩
    have ha := hsum a.re a.im ha0
    exact Or.inl (g_ext ha.1 ha.2)
  | inr hb0 =>
    have hsum : ∀ x y : Int, x * x + y * y = 0 → x = 0 ∧ y = 0 := by
      intro x y hxy
      have hx0 : x = 0 := by
        cases hx : x with
        | ofNat m =>
          cases m with
          | zero => rfl
          | succ k =>
            have hp := z_add_pos_nonneg (z_sq_pos_of_ne_zero (Int.ofNat (k + 1))
              (fun h0 => Nat.noConfusion (Int.ofNat.inj h0))) (z_sq_nonneg y)
            rw [hx] at hxy; rw [hxy] at hp
            exact False.elim (z_lt_irrefl 0 hp)
        | negSucc k =>
          have hp := z_add_pos_nonneg (z_sq_pos_of_ne_zero (Int.negSucc k)
            (fun h0 => Int.noConfusion h0)) (z_sq_nonneg y)
          rw [hx] at hxy; rw [hxy] at hp
          exact False.elim (z_lt_irrefl 0 hp)
      rw [hx0, z_zero_mul, z_zero_add] at hxy
      exact ⟨hx0, (z_sq_eq_zero_iff y).mp hxy⟩
    have hb := hsum b.re b.im hb0
    exact Or.inr (g_ext hb.1 hb.2)

private theorem g_inner2_adj (M : GMat2) (u v : GVec2) :
    gInner2 (gMatVec2 M u) v = gInner2 u (gMatVec2 (gConjTrans2 M) v) := by
  unfold gInner2 gMatVec2 gConjTrans2
  dsimp only
  rw [g_conj_add, g_conj_add, g_conj_mul, g_conj_mul, g_conj_mul, g_conj_mul,
      g_add_mul, g_add_mul, g_mul_add, g_mul_add]
  have hsw : ∀ a b c : GaussInt, gMul (gMul a b) c = gMul b (gMul a c) := fun a b c => by
    rw [g_mul_comm a b, g_mul_assoc b a c]
  rw [hsw (gConj M.a00) (gConj u.v0) v.v0, hsw (gConj M.a01) (gConj u.v1) v.v0,
      hsw (gConj M.a10) (gConj u.v0) v.v1, hsw (gConj M.a11) (gConj u.v1) v.v1]
  exact g_four_swap _ _ _ _

private theorem g_matVec2_mul (A B : GMat2) (v : GVec2) :
    gMatVec2 (gMatMul2 A B) v = gMatVec2 A (gMatVec2 B v) := by
  have hrow : ∀ r0 r1 b00 b01 b10 b11 v0 v1 : GaussInt,
      gAdd (gMul (gAdd (gMul r0 b00) (gMul r1 b10)) v0)
           (gMul (gAdd (gMul r0 b01) (gMul r1 b11)) v1) =
      gAdd (gMul r0 (gAdd (gMul b00 v0) (gMul b01 v1)))
           (gMul r1 (gAdd (gMul b10 v0) (gMul b11 v1))) := by
    intro r0 r1 b00 b01 b10 b11 v0 v1
    rw [g_add_mul, g_add_mul, g_mul_add, g_mul_add,
        g_mul_assoc, g_mul_assoc, g_mul_assoc, g_mul_assoc]
    exact g_four_swap _ _ _ _
  unfold gMatVec2 gMatMul2
  dsimp only
  rw [hrow A.a00 A.a01 B.a00 B.a01 B.a10 B.a11 v.v0 v.v1,
      hrow A.a10 A.a11 B.a00 B.a01 B.a10 B.a11 v.v0 v.v1]

/-- Krein Inner Product Conservation (`η H = H† η → <H u, v>_η = <u, H v>_η`), zero axioms. -/
theorem c1_krein_inner_conserved_2x2 (eta H : GMat2)
    (hInter : IsPseudoHermitian2 eta H) (u v : GVec2) :
    kreinInner2 eta (gMatVec2 H u) v = kreinInner2 eta u (gMatVec2 H v) := by
  unfold kreinInner2
  rw [g_inner2_adj H u (gMatVec2 eta v), ← g_matVec2_mul (gConjTrans2 H) eta v,
      ← hInter, g_matVec2_mul eta H v]

/-- Krein Eigenstate Pairing Law: `(conj λ - μ) * <u, v>_η = 0`, zero axioms. -/
theorem c1_krein_eigen_pairing_zero_2x2 (eta H : GMat2)
    (hInter : IsPseudoHermitian2 eta H)
    (lam mu : GaussInt) (u v : GVec2)
    (hu : gMatVec2 H u = gVecSmul2 lam u)
    (hv : gMatVec2 H v = gVecSmul2 mu v) :
    gMul (gSub (gConj lam) mu) (kreinInner2 eta u v) = gZero := by
  have hcons := c1_krein_inner_conserved_2x2 eta H hInter u v
  rw [hu, hv] at hcons
  -- Linear extraction on left (conj lam) and right (mu)
  have hl : kreinInner2 eta (gVecSmul2 lam u) v = gMul (gConj lam) (kreinInner2 eta u v) := by
    unfold kreinInner2 gInner2 gVecSmul2
    dsimp only
    rw [g_conj_mul, g_conj_mul, g_mul_assoc, g_mul_assoc, g_mul_add]
  have hr : kreinInner2 eta u (gVecSmul2 mu v) = gMul mu (kreinInner2 eta u v) := by
    have hsm : gMatVec2 eta (gVecSmul2 mu v) = gVecSmul2 mu (gMatVec2 eta v) := by
      unfold gMatVec2 gVecSmul2
      dsimp only
      have hlin : ∀ m0 m1 x0 x1 : GaussInt,
          gAdd (gMul m0 (gMul mu x0)) (gMul m1 (gMul mu x1)) =
          gMul mu (gAdd (gMul m0 x0) (gMul m1 x1)) := by
        intro m0 m1 x0 x1
        rw [g_mul_add, ← g_mul_assoc, ← g_mul_assoc, ← g_mul_assoc, ← g_mul_assoc,
            g_mul_comm m0 mu, g_mul_comm m1 mu]
      rw [hlin eta.a00 eta.a01 v.v0 v.v1, hlin eta.a10 eta.a11 v.v0 v.v1]
    unfold kreinInner2
    rw [hsm]
    unfold gInner2 gVecSmul2
    dsimp only
    rw [g_mul_add, ← g_mul_assoc, ← g_mul_assoc, ← g_mul_assoc, ← g_mul_assoc,
        g_mul_comm (gConj u.v0) mu, g_mul_comm (gConj u.v1) mu]
  rw [hl, hr] at hcons
  have hsub : gMul (gSub (gConj lam) mu) (kreinInner2 eta u v) =
      gSub (gMul (gConj lam) (kreinInner2 eta u v)) (gMul mu (kreinInner2 eta u v)) := by
    let a := gConj lam; let b := mu; let k := kreinInner2 eta u v
    let env := [a.re, a.im, b.re, b.im, k.re, k.im]
    let gm (x y : ZExpr × ZExpr) : ZExpr × ZExpr := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
    let gs (x y : ZExpr × ZExpr) : ZExpr × ZExpr := (x.1 - y.1, x.2 - y.2)
    let ea := (ZExpr.var 0, ZExpr.var 1); let eb := (ZExpr.var 2, ZExpr.var 3); let ek := (ZExpr.var 4, ZExpr.var 5)
    let lhs := gm (gs ea eb) ek
    let rhs := gs (gm ea ek) (gm eb ek)
    exact g_ext (zpoly_eq_of_znorm_eq env lhs.1 rhs.1 rfl)
                (zpoly_eq_of_znorm_eq env lhs.2 rhs.2 rfl)
  rw [hsub, hcons]
  unfold gSub gZero
  refine g_ext ?_ ?_
  · change _ - _ = 0; rw [z_sub_eq_add_neg, z_add_right_neg]
  · change _ - _ = 0; rw [z_sub_eq_add_neg, z_add_right_neg]

/-- Broken-PT Null-Norm Theorem: non-real eigenvalue implies strictly zero Krein norm `<v, v>_η = 0`. -/
theorem c1_krein_broken_pt_null_norm_2x2 (eta H : GMat2)
    (hInter : IsPseudoHermitian2 eta H)
    (lam : GaussInt) (v : GVec2)
    (hNonReal : lam.im ≠ 0)
    (hv : gMatVec2 H v = gVecSmul2 lam v) :
    kreinInner2 eta v v = gZero := by
  have hprod := c1_krein_eigen_pairing_zero_2x2 eta H hInter lam lam v v hv hv
  cases g_mul_eq_zero hprod with
  | inl hsub =>
    have him : -lam.im - lam.im = 0 := congrArg GaussInt.im hsub
    have h2 : (-2) * lam.im = 0 := by
      have eq1 : (-2) * lam.im = -lam.im - lam.im :=
        zpoly_eq_of_znorm_eq [lam.im] ((-2) * ZExpr.var 0) (-ZExpr.var 0 - ZExpr.var 0) rfl
      rw [eq1]
      exact him
    cases z_mul_eq_zero h2 with
    | inl hneg2 => exact False.elim (Int.noConfusion hneg2)
    | inr h0 => exact False.elim (hNonReal h0)
  | inr hz => exact hz

/-- Non-scalar Krein metric `G_3 = diag(3,1,1)` breaks scalar `I_3` blindness between `U L` and `L U`. -/
def mat3Diag (d0 d1 d2 : Int) : Mat3Z := ⟨⟨d0, 0, 0⟩, ⟨0, d1, 0⟩, ⟨0, 0, d2⟩⟩
def mat3Id : Mat3Z := mat3Diag 1 1 1
def g311 : Mat3Z := mat3Diag 3 1 1
def lDiag5 : Mat3Z := mat3Diag 3 6 3
def uCyc : Mat3Z := ⟨⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 0⟩⟩

def kreinDefectUL25 (g u l5 : Mat3Z) : Mat3Z :=
  mat3Sub (mat3Scale 25 g) (mat3Cong (mat3Mul u l5) g)

def kreinDefectLU25 (g u l5 : Mat3Z) : Mat3Z :=
  mat3Sub (mat3Scale 25 g) (mat3Cong (mat3Mul l5 u) g)

theorem c1_nonscalar_krein_ul_lu_split :
    -- Scalar G = I_3 gives identical inertia (2 pos, 1 neg) on UL and LU (blindness)
    kreinDefectUL25 mat3Id uCyc lDiag5 = mat3Diag 16 (-11) 16 ∧
    kreinDefectLU25 mat3Id uCyc lDiag5 = mat3Diag 16 16 (-11) ∧
    -- Non-scalar G_3 = diag(3,1,1) splits n_-(UL) = 1 vs n_-(LU) = 2:
    kreinDefectUL25 g311 uCyc lDiag5 = mat3Diag 66 (-83) 16 ∧
    kreinDefectLU25 g311 uCyc lDiag5 = mat3Diag 66 (-2) (-11) ∧
    -- Exact sign separation: 16 > 0 (UL third diagonal) vs -11 < 0 (LU third diagonal)
    (0 : Int) < (kreinDefectUL25 g311 uCyc lDiag5).r2.z ∧
    (kreinDefectLU25 g311 uCyc lDiag5).r2.z < 0 :=
  ⟨rfl, rfl, rfl, rfl, z_pos_ofNat_succ 15, z_neg_lt_zero_of_pos (z_pos_ofNat_succ 10)⟩

-- ============================================================================
-- 6. Discrete Z_2 Holonomy Bianchi Boundary (`d^2 = 0 mod 2`)
-- ============================================================================

def triParity (a b c : Bool) : Bool := xor a (xor b c)

theorem c1_tetrahedral_z2_bianchi (a b c d e f : Bool) :
    xor (triParity a b d)
      (xor (triParity a c e)
        (xor (triParity b c f) (triParity d e f))) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

-- ============================================================================
-- 7. Sharp C1 Obstructions (`NO_FORCED_BRIDGE` Boundaries)
-- ============================================================================

def mat2Det (M : Mat2Z) : Int := M.p * M.s - M.q * M.r
def mat2Tr (M : Mat2Z) : Int := M.p + M.s
def mat2Trans (M : Mat2Z) : Mat2Z := ⟨M.p, M.r, M.q, M.s⟩

def mat2Mul (A B : Mat2Z) : Mat2Z :=
  ⟨ A.p * B.p + A.q * B.r, A.p * B.q + A.q * B.s
  , A.r * B.p + A.s * B.r, A.r * B.q + A.s * B.s ⟩

private def splitFactorPair : ZExpr × ZExpr :=
  let vp := ZExpr.var 0; let vq := ZExpr.var 1; let vr := ZExpr.var 2; let vs := ZExpr.var 3
  let det := vp * vs - vq * vr
  let tr := vp + vs
  let trWWt := (vp * vp + vq * vq) + (vr * vr + vs * vs)
  (frickeDiscE det det tr tr trWWt,
   -(((vp - vs) * (vp - vs) + (vq + vr) * (vq + vr)) * ((vq - vr) * (vq - vr))))

/-- Sharp C1 Obstruction (F4): Split `GL_2(Z)` Fricke discriminant is universally `≤ 0`,
    whereas definite Hurwitz Fricke discriminant `4 * crossSq3 ≥ 0`. -/
theorem c1_split_gl2_nonpos_obstruction (W : Mat2Z) :
    let V := mat2Trans W
    frickeDisc (mat2Det W) (mat2Det W) (mat2Tr W) (mat2Tr W) (mat2Tr (mat2Mul W V)) =
      -(((W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r)) * ((W.q - W.r) * (W.q - W.r))) ∧
    frickeDisc (mat2Det W) (mat2Det W) (mat2Tr W) (mat2Tr W) (mat2Tr (mat2Mul W V)) ≤ 0 := by
  dsimp only
  have hfac : frickeDisc (mat2Det W) (mat2Det W) (mat2Tr W) (mat2Tr W) (mat2Tr (mat2Mul W (mat2Trans W))) =
      -(((W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r)) * ((W.q - W.r) * (W.q - W.r))) :=
    zpoly_eq_of_znorm_eq [W.p, W.q, W.r, W.s] splitFactorPair.1 splitFactorPair.2 rfl
  refine ⟨hfac, ?_⟩
  rw [hfac]
  have h1 : 0 ≤ (W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r) :=
    z_add_nonneg (z_sq_nonneg _) (z_sq_nonneg _)
  have h2 : 0 ≤ (W.q - W.r) * (W.q - W.r) := z_sq_nonneg _
  exact z_neg_nonpos_of_nonneg (z_mul_nonneg h1 h2)

/-- Explicit CF witness `cfMatrix [5, 3] = [[16, 5], [3, 1]] ∈ SL_2(Z)`:
    `det = 1`, `frickeDisc = -1156 < 0`, proving `NO_FORCED_BRIDGE` to definite `Quat4Z` (`4*crossSq3 ≥ 0`). -/
def cfMat53 : Mat2Z := mat2Mul ⟨5, 1, 1, 0⟩ ⟨3, 1, 1, 0⟩

theorem c1_split_cf53_strict_neg_witness (A B : Quat4Z) :
    cfMat53 = ⟨16, 5, 3, 1⟩ ∧
    mat2Det cfMat53 = 1 ∧
    frickeDisc (mat2Det cfMat53) (mat2Det cfMat53) (mat2Tr cfMat53) (mat2Tr cfMat53)
      (mat2Tr (mat2Mul cfMat53 (mat2Trans cfMat53))) = -1156 ∧
    frickeDisc (mat2Det cfMat53) (mat2Det cfMat53) (mat2Tr cfMat53) (mat2Tr cfMat53)
      (mat2Tr (mat2Mul cfMat53 (mat2Trans cfMat53))) <
      frickeDisc (quatNormSq4 A) (quatNormSq4 B) (2 * A.w) (2 * B.w) (2 * (quatMul4 A B).w) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hdef := c1_fricke_disc_lagrange_comm A B
  rw [hdef.1, hdef.2]
  have hnonneg : (0 : Int) ≤ 4 * crossSq3 A B := by
    unfold crossSq3
    dsimp only
    exact z_mul_nonneg (z_nonneg_ofNat 4)
      (z_add_nonneg (z_add_nonneg (z_sq_nonneg _) (z_sq_nonneg _)) (z_sq_nonneg _))
  have hneg : (-1156 : Int) < 0 := z_neg_lt_zero_of_pos (z_pos_ofNat_succ 1155)
  have hsub : 0 < 4 * crossSq3 A B - (-1156) := by
    rw [z_sub_eq_add_neg, z_neg_neg]
    exact z_add_nonneg_pos hnonneg (z_pos_ofNat_succ 1155)
  exact z_lt_of_sub_pos hsub

/-- Sharp C1 Obstruction (F3): Obtuse/antipodal Cayley sign flip (`0 < d < n` reverses orientation). -/
theorem c1_obtuse_cayley_sign_flip (n d vx vy : Int)
    (hd : 0 < d) (hobt : d < n) (hv : vx ≠ 0 ∨ vy ≠ 0) :
    d * d - n * n < 0 ∧
    vx * ((d * d - n * n) * vx - (2 * d * n) * vy) +
      vy * ((2 * d * n) * vx + (d * d - n * n) * vy) < 0 := by
  have hdn : d * d - n * n < 0 := z_sub_neg_of_lt (z_sq_lt_sq_of_pos_lt hd hobt)
  have hv_pos : 0 < vx * vx + vy * vy := by
    cases hv with
    | inl hx => exact z_add_pos_nonneg (z_sq_pos_of_ne_zero vx hx) (z_sq_nonneg vy)
    | inr hy => exact z_add_nonneg_pos (z_sq_nonneg vx) (z_sq_pos_of_ne_zero vy hy)
  have hquad :
      vx * ((d * d - n * n) * vx - (2 * d * n) * vy) +
        vy * ((2 * d * n) * vx + (d * d - n * n) * vy) =
      (d * d - n * n) * (vx * vx + vy * vy) := by
    let en := ZExpr.var 0; let ed := ZExpr.var 1; let evx := ZExpr.var 2; let evy := ZExpr.var 3
    let e1 : ZExpr := evx * ((ed * ed - en * en) * evx - (2 * ed * en) * evy) +
                      evy * ((2 * ed * en) * evx + (ed * ed - en * en) * evy)
    let e2 : ZExpr := (ed * ed - en * en) * (evx * evx + evy * evy)
    exact zpoly_eq_of_znorm_eq [n, d, vx, vy] e1 e2 rfl
  refine ⟨hdn, ?_⟩
  rw [hquad]
  exact z_mul_neg_of_neg_of_pos hdn hv_pos

/-- Sharp C1 Obstruction (Abelian Blindness): Any Abelian `U(1)` subalgebra (`y = z = 0`)
    has identically zero cross-product and trivial commutator scalar `||A||^2 ||B||^2`. -/
theorem c1_abelian_commutator_vanishes (A B : Quat4Z)
    (hAy : A.y = 0) (hAz : A.z = 0) (hBy : B.y = 0) (hBz : B.z = 0) :
    crossSq3 A B = 0 ∧ (frickeComm A B).w = quatNormSq4 A * quatNormSq4 B := by
  have hc0 : crossSq3 A B = 0 := by
    unfold crossSq3
    dsimp only
    rw [hAy, hAz, hBy, hBz, z_zero_mul, z_mul_zero, z_zero_mul]
    rfl
  refine ⟨hc0, ?_⟩
  have hw := (c1_comm_w_universal A B).1
  rw [hc0, z_mul_zero, z_sub_eq_add_neg] at hw
  change (frickeComm A B).w = quatNormSq4 A * quatNormSq4 B + 0 at hw
  rw [z_add_zero] at hw
  exact hw

end F0BaytC1Unify
