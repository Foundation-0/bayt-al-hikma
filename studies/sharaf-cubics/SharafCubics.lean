-- SPDX-License-Identifier: Apache-2.0
/-!
Positive cubic roots by rational isolation. All identities are homogeneous or
cleared of denominators. Subtraction of natural numbers is never truncated.
-/
namespace SharafCubics

theorem mulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c+1 => by rw [Nat.mul_succ, Nat.mul_succ b, mulAssoc a b c, Nat.mul_add]

theorem mulSwap (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mulAssoc, Nat.mul_comm a b, mulAssoc]

theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem addWitness {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,rfl⟩ := ih
    exact ⟨d+1,rfl⟩

theorem two : (2:Nat) = 1 + 1 := rfl
theorem three : (3:Nat) = 1 + 1 + 1 := rfl
theorem four : (4:Nat) = 2 * 2 := rfl

local macro "monomials" : conv => `(conv|
  simp only [three, four, two, Nat.mul_add, addMul, Nat.mul_one, Nat.one_mul,
    mulAssoc, mulSwap, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])

local macro "poly" : tactic => `(tactic| ((conv => lhs; monomials); (conv => rhs; monomials) <;> rfl))

def cube (x : Nat) := x*x*x

/-- Unsigned distance, witnessed by an addition on one side of the maximum. -/
def Apart (x m t : Nat) := x = m+t ∨ m = x+t

/-- At a = 3m², f(m) − f(x) for f(x) = ax − x³.
The rightmost product is also the unscaled scalar cubic Bregman gap. -/
theorem linear_gap (x m t : Nat) (h : Apart x m t) :
    cube x + 2*cube m = 3*m*m*x + t*t*(x+2*m) := by
  rcases h with rfl | rfl <;> unfold cube <;> poly

local macro "sortProducts" : conv => `(conv|
  simp only [Nat.mul_add, addMul, Nat.mul_one, Nat.one_mul, mulAssoc, mulSwap,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
local macro "products" : tactic => `(tactic|
  ((conv => lhs; sortProducts); (conv => rhs; sortProducts) <;> rfl))

theorem cancelLE {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b :=
  Nat.le_of_not_lt fun e => Nat.not_lt_of_ge h (Nat.add_lt_add_right e c)

theorem cancelEq {a b c : Nat} (h : a+c = b+c) : a = b :=
  Nat.le_antisymm (cancelLE (Nat.le_of_eq h)) (cancelLE (Nat.le_of_eq h.symm))

theorem distSq (x m t : Nat) (h : Apart x m t) :
    x*x + m*m = t*t + 2*x*m := by
  rcases h with rfl | rfl <;> poly

theorem cubeMul (a b : Nat) : cube (a*b) = cube a * cube b := by unfold cube; products
theorem cubeTwo : cube 2 = 8 := rfl
theorem cubeThree : cube 3 = 27 := rfl

/-- At b = 3u and m = 2u, f(m) − f(x) for f(x) = bx² − x³. -/
theorem square_gap (x u t : Nat) (h : Apart x (2*u) t) :
    cube x + 4*cube u = 3*u*x*x + t*t*(x+u) := by
  apply cancelEq (c := u*x*x + 4*u*u*x)
  calc
    _ = (x*x + 2*u*(2*u))*(x+u) := by unfold cube; poly
    _ = _ := by rw [distSq x (2*u) t h]; poly

theorem strict_gap (x m t k : Nat) (h : Apart x m t) (hn : x ≠ m) (hk : 0 < k) :
    0 < t*t*k := by
  have p : 0 < t := Nat.pos_of_ne_zero fun ht => by
    rw [ht] at h
    exact h.elim hn (fun e => hn e.symm)
  exact Nat.mul_pos (Nat.mul_pos p p) hk

theorem distExists (x y : Nat) : ∃ t, Apart x y t := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,e⟩ := addWitness h
    exact ⟨d, .inr e⟩
  · obtain ⟨d,e⟩ := addWitness h
    exact ⟨d, .inl e⟩

theorem square_peak (x u : Nat) (hu : 0 < u) :
    3*u*x*x ≤ cube x + 4*cube u ∧ (3*u*x*x = cube x + 4*cube u ↔ x = 2*u) := by
  obtain ⟨t,h⟩ := distExists x (2*u)
  constructor
  · rw [square_gap x u t h]; exact Nat.le_add_right _ _
  · constructor
    · intro e
      rw [square_gap x u t h] at e
      exact Decidable.byContradiction fun hn =>
        Nat.ne_of_lt (Nat.lt_add_of_pos_right
          (strict_gap _ _ _ _ h hn (Nat.lt_of_lt_of_le hu (Nat.le_add_left _ _)))) e
    · intro e
      rw [e,square_gap (2*u) u 0 (.inl rfl),Nat.zero_mul,Nat.add_zero]

/-- Homogeneous linear form A z³ + C = B z, at z = x/y. -/
def lhs (A C x y : Nat) := A*cube x + C*cube y
def rhs (B x y : Nat) := B*x*y*y
def threshold (A C : Nat) := 27*A*C*C
def capacity (B : Nat) := 4*cube B

theorem twiceInjective {a b : Nat} (h : 2*a = 2*b) : a = b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) (by decide))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) (by decide))

theorem scaled_gap (u v t : Nat) (h : Apart (2*u) (3*v) t) :
    4*cube u + 27*cube v = 27*u*v*v + t*t*(u+3*v) := by
  apply twiceInjective
  have e := linear_gap (2*u) (3*v) t h
  rw [cubeMul, cubeTwo, cubeMul, cubeThree] at e
  have e₁ : 2*(4*cube u + 27*cube v) = 8*cube u + 2*(27*cube v) := by
    rw [Nat.mul_add, ← mulAssoc]
  have e₂ : 2*(27*u*v*v + t*t*(u+3*v)) =
      3*(3*v)*(3*v)*(2*u) + t*t*(2*u + 2*(3*v)) := by
    rw [show (27:Nat) = 3*3*3 from rfl]; products
  rw [e₁,e₂,e]

/-- Global, radical-free lower certificate for the homogeneous residual. -/
theorem discriminant_gap (A B C x y t : Nat) (h : Apart (2*(B*x)) (3*(C*y)) t) :
    27*C*C*lhs A C x y + capacity B*cube x =
    27*C*C*rhs B x y + threshold A C*cube x + t*t*(B*x+3*(C*y)) := by
  have e := scaled_gap (B*x) (C*y) t h
  rw [cubeMul, cubeMul] at e
  unfold lhs rhs threshold capacity
  calc
    _ = 27*A*C*C*cube x + (4*(cube B*cube x) + 27*(cube C*cube y)) := by
      unfold cube; products
    _ = _ := by rw [e]; products

theorem cubePos {x : Nat} (h : 0 < x) : 0 < cube x := Nat.mul_pos (Nat.mul_pos h h) h

/-- A positive-rational sublevel point forces the discriminant sign. -/
theorem necessary {A B C x y : Nat} (hx : 0 < x) (h : lhs A C x y ≤ rhs B x y) :
    threshold A C ≤ capacity B := by
  obtain ⟨t,e⟩ := distExists (2*(B*x)) (3*(C*y))
  apply Nat.le_of_mul_le_mul_right _ (cubePos hx)
  apply cancelLE (c := 27*C*C*rhs B x y)
  rw [Nat.add_comm, Nat.add_comm (capacity B * _)]
  exact Nat.le_trans (Nat.le_add_right _ (t*t*(B*x+3*(C*y))))
    (by rw [← discriminant_gap A B C x y t e]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

/-- The exact rational point 3C/(2B) decides existence. -/
theorem split_value (A B C : Nat) :
    lhs A C (3*C) (2*B) = C*(threshold A C + 8*cube B) ∧
    rhs B (3*C) (2*B) = C*(capacity B + 8*cube B) := by
  unfold lhs rhs threshold capacity
  rw [cubeMul, cubeThree, cubeMul, cubeTwo]
  constructor
  · unfold cube; products
  · rw [← addMul, show (4+8:Nat) = 3*2*2 from rfl]
    unfold cube; products

theorem split_below {A B C : Nat} (h : threshold A C ≤ capacity B) :
    lhs A C (3*C) (2*B) ≤ rhs B (3*C) (2*B) := by
  rw [(split_value A B C).1, (split_value A B C).2]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)

theorem split_strict {A B C : Nat} (hc : 0 < C) (h : threshold A C < capacity B) :
    lhs A C (3*C) (2*B) < rhs B (3*C) (2*B) := by
  rw [(split_value A B C).1, (split_value A B C).2]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h _) hc

theorem tangent {A B C x y : Nat} (hb : 0 < B) (hx : 0 < x)
    (hd : threshold A C = capacity B) (h : lhs A C x y ≤ rhs B x y) :
    2*(B*x) = 3*(C*y) := by
  obtain ⟨t,e⟩ := distExists (2*(B*x)) (3*(C*y))
  have g := discriminant_gap A B C x y t e
  rw [hd] at g
  have k := Nat.add_le_add_right (Nat.mul_le_mul_left (27*C*C) h) (capacity B*cube x)
  rw [g] at k
  exact Decidable.byContradiction fun hn =>
    Nat.not_lt_of_ge k (Nat.lt_add_of_pos_right
      (strict_gap _ _ t _ e hn (Nat.lt_of_lt_of_le (Nat.mul_pos hb hx) (Nat.le_add_right _ _))))

/-- A pair of endpoints l/d and (l+w)/d, in either sign orientation. -/
def Cross (A B C l w d : Nat) : Prop :=
  (lhs A C l d ≤ rhs B l d ∧ rhs B (l+w) d ≤ lhs A C (l+w) d) ∨
  (rhs B l d ≤ lhs A C l d ∧ lhs A C (l+w) d ≤ rhs B (l+w) d)

theorem scaleL (A C x y k : Nat) : lhs A C (k*x) (k*y) = cube k*lhs A C x y := by
  unfold lhs; rw [cubeMul,cubeMul]; products

theorem scaleR (B x y k : Nat) : rhs B (k*x) (k*y) = cube k*rhs B x y := by
  unfold rhs cube; products

theorem scaleBelow {A B C x y : Nat} (k : Nat) (h : lhs A C x y ≤ rhs B x y) :
    lhs A C (k*x) (k*y) ≤ rhs B (k*x) (k*y) := by
  rw [scaleL, scaleR]; exact Nat.mul_le_mul_left _ h

theorem scaleAbove {A B C x y : Nat} (k : Nat) (h : rhs B x y ≤ lhs A C x y) :
    rhs B (k*x) (k*y) ≤ lhs A C (k*x) (k*y) := by
  rw [scaleL, scaleR]; exact Nat.mul_le_mul_left _ h

def bisect (A B C l w d : Nat) :=
  if (lhs A C l d ≤ rhs B l d ∧ rhs B (2*l+w) (2*d) ≤ lhs A C (2*l+w) (2*d)) ∨
     (rhs B l d ≤ lhs A C l d ∧ lhs A C (2*l+w) (2*d) ≤ rhs B (2*l+w) (2*d))
  then 2*l else 2*l+w

theorem bisect_cross {A B C l w d : Nat} (h : Cross A B C l w d) :
    Cross A B C (bisect A B C l w d) w (2*d) := by
  unfold bisect
  split
  · next e =>
      rcases e with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · exact .inl ⟨scaleBelow 2 e₁,e₂⟩
      · exact .inr ⟨scaleAbove 2 e₁,e₂⟩
  · next e =>
      unfold Cross
      rw [show 2*l+w+w = 2*(l+w) by poly]
      rcases h with ⟨p,q⟩ | ⟨p,q⟩
      · exact .inl ⟨Nat.le_of_not_lt (fun r => e (.inl ⟨p,Nat.le_of_lt r⟩)), scaleAbove 2 q⟩
      · exact .inr ⟨Nat.le_of_not_lt (fun r => e (.inr ⟨p,Nat.le_of_lt r⟩)), scaleBelow 2 q⟩

def grid (d : Nat) : Nat → Nat
  | 0 => d
  | n+1 => 2*grid d n

def lower (A B C l w d : Nat) : Nat → Nat
  | 0 => l
  | n+1 => bisect A B C (lower A B C l w d n) w (grid d n)

theorem grid_exact (d n : Nat) : grid d n = 2^n*d := by
  induction n with
  | zero => exact (Nat.one_mul d).symm
  | succ n ih => rw [grid, ih, Nat.pow_succ]; products

theorem nested (A B C l w d n : Nat) :
    2*lower A B C l w d n ≤ lower A B C l w d (n+1) ∧
    lower A B C l w d (n+1) + w ≤ 2*(lower A B C l w d n + w) := by
  rw [lower, Nat.mul_add, Nat.two_mul w, ← Nat.add_assoc]
  unfold bisect
  split
  · exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  · exact ⟨Nat.le_add_right _ _,Nat.le_refl _⟩

theorem isolation {A B C l w d : Nat} (h : Cross A B C l w d) (n : Nat) :
    Cross A B C (lower A B C l w d n) w (grid d n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact bisect_cross ih

-- The generated constructor injection equality uses propositional extensionality.
-- Only the fields and eliminator are needed.
set_option genInjectivity false in
set_option genSizeOf false in
/-- An interval name for a positive real zero. At depth n it denotes
[p n, p n + w] / (d * 2^n). The last two inequalities are ordinary interval
evaluation of the equation, with no sign-change or rationality requirement. -/
structure ZeroName (A B C : Nat) where
  d : Nat
  w : Nat
  p : Nat → Nat
  hd : 0 < d
  hp : 0 < p 0
  left (n : Nat) : 2*p n ≤ p (n+1)
  right (n : Nat) : p (n+1)+w ≤ 2*(p n+w)
  low (n : Nat) : lhs A C (p n) (grid d n) ≤ rhs B (p n+w) (grid d n)
  high (n : Nat) : rhs B (p n) (grid d n) ≤ lhs A C (p n+w) (grid d n)

theorem monoL {x y : Nat} (A C d : Nat) (h : x ≤ y) :
    lhs A C x d ≤ lhs A C y d :=
  Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.mul_le_mul (Nat.mul_le_mul h h) h)) _

theorem monoR {x y : Nat} (B d : Nat) (h : x ≤ y) : rhs B x d ≤ rhs B y d :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B h))

def fromCross {A B C l w d : Nat} (hl : 0 < l) (hd : 0 < d) (h : Cross A B C l w d) :
    ZeroName A B C where
  d := d
  w := w
  p := lower A B C l w d
  hd := hd
  hp := hl
  left n := (nested A B C l w d n).1
  right n := (nested A B C l w d n).2
  low n := by
    rcases isolation h n with ⟨p,_⟩|⟨_,p⟩
    · exact Nat.le_trans p (monoR _ _ (Nat.le_add_right _ _))
    · exact Nat.le_trans (monoL _ _ _ (Nat.le_add_right _ _)) p
  high n := by
    rcases isolation h n with ⟨_,p⟩|⟨p,_⟩
    · exact Nat.le_trans (monoR _ _ (Nat.le_add_right _ _)) p
    · exact Nat.le_trans p (monoL _ _ _ (Nat.le_add_right _ _))

def magnify (n : Nat) := grid 1 n

theorem grid_mul (d n : Nat) : grid d n = magnify n * d := by
  unfold magnify; rw [grid_exact,grid_exact,Nat.mul_one]

theorem grows (n : Nat) : n < magnify n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change n+1 < 2*magnify n
    rw [Nat.two_mul]
    exact Nat.lt_of_le_of_lt ih (Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le n) ih))

theorem grows_from {p : Nat → Nat} (hp : 0 < p 0) (step : ∀ n, 2*p n ≤ p (n+1)) (n : Nat) :
    magnify n ≤ p n := by
  induction n with
  | zero => exact hp
  | succ n ih => exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (step n)

theorem error_expand (K B w d m x : Nat) :
    K*rhs B (x+w) (m*d) = K*rhs B x (m*d) + K*B*w*d*d*m*m := by
  unfold rhs; products

/-- Quantitative obstruction, valid even for names with no sign change. -/
theorem zero_necessary {A B C : Nat} (r : ZeroName A B C) :
    threshold A C ≤ capacity B := by
  apply Nat.le_of_not_lt
  intro bad
  let k := 27*C*C*B*r.w*r.d*r.d
  let m := magnify k
  let x := r.p k
  let y := grid r.d k
  have km : k < m := grows k
  have mx : m ≤ x := grows_from r.hp r.left k
  have pm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) km
  obtain ⟨t,e⟩ := distExists (2*(B*x)) (3*(C*y))
  have upper : 27*C*C*lhs A C x y ≤ 27*C*C*rhs B x y + k*m*m := by
    have h : 27*C*C*lhs A C x y ≤ 27*C*C*rhs B (x+r.w) y := Nat.mul_le_mul_left _ (r.low k)
    apply Nat.le_trans h
    apply Nat.le_of_eq
    change _ = 27*C*C*rhs B x (grid r.d k) + k*m*m
    unfold y
    rw [grid_mul]
    exact error_expand (27*C*C) B r.w r.d m x
  have gap : k*m*m < cube x :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right km pm) pm)
      (Nat.mul_le_mul (Nat.mul_le_mul mx mx) mx)
  have h := Nat.add_le_add_right upper (capacity B*cube x)
  rw [discriminant_gap A B C x y t e] at h
  have small := Nat.le_trans (Nat.le_add_right _ _) h
  have big : (capacity B+1)*cube x ≤ threshold A C*cube x := Nat.mul_le_mul_right _ bad
  rw [addMul, Nat.one_mul, Nat.add_comm] at big
  rw [Nat.add_assoc] at small
  exact Nat.not_lt_of_ge small (Nat.add_lt_add_left
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_right gap _) big) _)

theorem left_end (A B C : Nat) : rhs B C (2*B) ≤ lhs A C C (2*B) := by
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  have h := Nat.le_add_right (rhs B C (2*B)) (rhs B C (2*B))
  apply Nat.le_trans h
  apply Nat.le_of_eq
  rw [← Nat.two_mul]
  unfold rhs cube; products

theorem right_end {A B : Nat} (C x d : Nat) (ha : 0 < A) (hb : 0 < B) (h : B*d ≤ x) :
    rhs B x d ≤ lhs A C x d := by
  have h₁ := Nat.mul_le_mul_right d (show 1 ≤ B from hb)
  rw [Nat.one_mul] at h₁
  have dx : d ≤ x := Nat.le_trans h₁ h
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  calc
    _ = x*(B*d)*d := by unfold rhs; products
    _ ≤ cube x := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) dx
    _ ≤ A*cube x := by
      have p := Nat.mul_le_mul_right (cube x) (show 1 ≤ A from ha)
      rw [Nat.one_mul] at p
      exact p

theorem left_cross {A B C : Nat} (h : threshold A C ≤ capacity B) :
    Cross A B C C (2*C) (2*B) := by
  refine .inr ⟨left_end A B C, ?_⟩
  rw [show C + 2*C = 3*C by poly]
  exact split_below h

theorem right_cross {A B C : Nat} (ha : 0 < A) (hb : 0 < B) (h : threshold A C ≤ capacity B) :
    Cross A B C (3*C) (B*(2*B)) (2*B) :=
  .inl ⟨split_below h, right_end _ _ _ ha hb (Nat.le_add_left _ _)⟩

theorem positive_root_iff (A B C : Nat) (hb : 0 < B) (hc : 0 < C) :
    Nonempty (ZeroName A B C) ↔ threshold A C ≤ capacity B :=
  ⟨fun ⟨r⟩ => zero_necessary r, fun h =>
    ⟨fromCross hc (Nat.mul_pos (by decide) hb) (left_cross h)⟩⟩

/-- Reversal at positive x exchanges the two families and reverses order. -/
theorem reciprocal (A B C x y : Nat) :
    lhs A C x y = C*cube y + A*cube x ∧ rhs B x y = B*y*y*x := by
  exact ⟨Nat.add_comm _ _, by unfold rhs; products⟩

/- Quantitative strict convexity. The exact slack at the middle point
is A*u*v*(x+y+z) where u=y−x and v=z−y. -/
def slope (x y : Nat) := x*x + x*y + y*y

theorem secant (x y u : Nat) (h : y = x+u) : cube x + u*slope x y = cube y := by
  rw [h]; unfold cube slope; products

theorem slope_step (x y z u v : Nat) (hy : y = x+u) (hz : z = y+v) :
    slope x y + (u+v)*(x+y+z) = slope y z := by
  rw [hz,hy]; unfold slope; products

theorem chord (x y z u v : Nat) (hy : y = x+u) (hz : z = y+v) :
    v*cube x + u*cube z = (u+v)*(cube y + u*v*(x+y+z)) := by
  calc
    _ = v*(cube x + u*slope x y) + u*cube y + (u+v)*(u*v*(x+y+z)) := by
      rw [← secant y z v hz, ← slope_step x y z u v hy hz]
      products
    _ = _ := by rw [secant x y u hy]; products

theorem convexity (A C x y z d u v : Nat) (hy : y = x+u) (hz : z = y+v) :
    v*lhs A C x d + u*lhs A C z d =
    (u+v)*(lhs A C y d + A*(u*v*(x+y+z))) := by
  unfold lhs
  calc
    _ = A*(v*cube x + u*cube z) + (u+v)*(C*cube d) := by products
    _ = _ := by rw [chord x y z u v hy hz]; products

theorem linear_chord (B x y z d u v : Nat) (hy : y = x+u) (hz : z = y+v) :
    v*rhs B x d + u*rhs B z d = (u+v)*rhs B y d := by
  rw [hz,hy]; unfold rhs; products

theorem between_bound {A B C x y z d u v e f : Nat}
    (hy : y = x+u) (hz : z = y+v) (hu : 0 < u)
    (a : lhs A C x d ≤ rhs B x d + e) (b : rhs B y d ≤ lhs A C y d + f)
    (c : lhs A C z d ≤ rhs B z d + e) :
    A*(u*v*(x+y+z)) ≤ f+e := by
  have j := Nat.add_le_add (Nat.mul_le_mul_left v a) (Nat.mul_le_mul_left u c)
  rw [convexity A C x y z d u v hy hz, Nat.mul_add v, Nat.mul_add u,
      show v*rhs B x d + v*e + (u*rhs B z d + u*e) =
        (v*rhs B x d + u*rhs B z d) + (u+v)*e by products,
      linear_chord B x y z d u v hy hz, ← Nat.mul_add] at j
  have k := Nat.le_of_mul_le_mul_left j (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _))
  have r := Nat.le_trans k (Nat.add_le_add_right b e)
  rw [Nat.add_assoc (lhs A C y d),Nat.add_comm (lhs A C y d),Nat.add_comm (lhs A C y d)] at r
  exact cancelLE r

/-- Strict separation of two positive real names on a common starting grid.
For different denominators or a later separating level, first clear denominators
and start at the separating level. -/
def Before {A B C : Nat} (r s : ZeroName A B C) :=
  r.d = s.d ∧ r.p 0 + r.w < s.p 0

theorem separated {A B C : Nat} {r s : ZeroName A B C} (h : Before r s) (n : Nat) :
    r.p n + r.w + magnify n ≤ s.p n := by
  induction n with
  | zero => exact h.2
  | succ n ih =>
    have t := Nat.mul_le_mul_left 2 ih
    rw [Nat.mul_add] at t
    exact Nat.le_trans (Nat.add_le_add_right (r.right n) _) (Nat.le_trans t (s.left n))

def err (B w d : Nat) := B*w*d*d

theorem errEq (B w d x n : Nat) :
    rhs B (x+w) (grid d n) = rhs B x (grid d n) + err B w d*magnify n*magnify n := by
  rw [grid_mul]; unfold rhs err; products

theorem errLow {A B C : Nat} (r : ZeroName A B C) (n : Nat) :
    lhs A C (r.p n) (grid r.d n) ≤
    rhs B (r.p n) (grid r.d n) + err B r.w r.d*magnify n*magnify n := by
  rw [← errEq]; exact r.low n

theorem errHigh {A B C : Nat} (r : ZeroName A B C) (n : Nat) :
    rhs B (r.p n+r.w) (grid r.d n) ≤
    lhs A C (r.p n+r.w) (grid r.d n) + err B r.w r.d*magnify n*magnify n := by
  rw [errEq]; exact Nat.add_le_add_right (r.high n) _

theorem stepWitness {x y m : Nat} (h : x+m ≤ y) : ∃ u, y = x+u ∧ m ≤ u := by
  obtain ⟨d,e⟩ := addWitness h
  rw [Nat.add_assoc] at e
  exact ⟨m+d,e,Nat.le_add_right _ _⟩

theorem too_large {A m u v w n : Nat} (ha : 0 < A) (hu : m ≤ u) (hv : m ≤ v)
    (hw : m ≤ w) (hn : n < m) : n*m*m < A*(u*v*w) := by
  have pm := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  have big := Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw
  have bound := Nat.mul_le_mul_right (u*v*w) (show 1 ≤ A from ha)
  rw [Nat.one_mul] at bound
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right hn pm) pm) (Nat.le_trans big bound)

/-- Three disjoint positive real zeros are impossible. -/
theorem at_most_two {A B C : Nat} (ha : 0 < A) (r s t : ZeroName A B C)
    (hrs : Before r s) (hst : Before s t) : False := by
  let E := err B r.w r.d + err B t.w t.d
  let F := err B s.w s.d
  let n := F+E
  let m := magnify n
  let x := r.p n
  let y := s.p n+s.w
  let z := t.p n
  have h₁ : x+m ≤ y :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ r.w) _) <|
      Nat.le_trans (separated hrs n) (Nat.le_add_right _ _)
  obtain ⟨u,hy,hu⟩ := stepWitness h₁
  obtain ⟨v,hz,hv⟩ := stepWitness (separated hst n)
  have a := errLow r n
  have c := errLow t n
  have a' : lhs A C x (grid r.d n) ≤ rhs B x (grid r.d n) + E*m*m :=
    Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _))) _)
  have c' : lhs A C z (grid t.d n) ≤ rhs B z (grid t.d n) + E*m*m :=
    Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_left _ _))) _)
  rw [hrs.1] at a'
  rw [← hst.1] at c'
  have pm := Nat.lt_of_le_of_lt (Nat.zero_le _) (grows n)
  have bound := between_bound hy hz (Nat.lt_of_lt_of_le pm hu) a' (errHigh s n) c'
  have mx := grows_from r.hp r.left n
  have mw : m ≤ x+y+z := Nat.le_trans mx (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have bad := too_large ha hu hv mw (grows n)
  unfold n at bad
  rw [addMul F E,addMul] at bad
  exact Nat.not_lt_of_ge bound bad

theorem nonnegative {A B C : Nat} (hc : 0 < C) (h : threshold A C = capacity B) (x d : Nat) :
    rhs B x d ≤ lhs A C x d := by
  obtain ⟨t,ht⟩ := distExists (2*(B*x)) (3*(C*d))
  have g := discriminant_gap A B C x d t ht
  rw [h] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 27) hc) hc)
  apply cancelLE (c := capacity B*cube x)
  rw [g]
  exact Nat.le_add_right _ _

/-- Two separated zeros force a strict sublevel point at a rational midpoint. -/
theorem unique_at_threshold {A B C : Nat} (ha : 0 < A) (hc : 0 < C)
    (h : threshold A C = capacity B) (r s : ZeroName A B C) (hrs : Before r s) : False := by
  let E := err B r.w r.d + err B s.w s.d
  let n := cube 2*E
  let m := magnify n
  let x := r.p n
  let z := s.p n
  let d := grid s.d n
  have hx : x+m ≤ z := Nat.le_trans
    (Nat.add_le_add_right (Nat.le_add_right _ r.w) _) (separated hrs n)
  obtain ⟨u,hu,mu⟩ := stepWitness hx
  have a : lhs A C x (grid r.d n) ≤ rhs B x (grid r.d n) + E*m*m :=
    Nat.le_trans (errLow r n) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _))) _)
  rw [hrs.1] at a
  have c : lhs A C z d ≤ rhs B z d + E*m*m :=
    Nat.le_trans (errLow s n) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_left _ _))) _)
  have scaled (q : Nat) (hq : lhs A C q d ≤ rhs B q d + E*m*m) :
      lhs A C (2*q) (2*d) ≤ rhs B (2*q) (2*d) + n*m*m := by
    rw [scaleL,scaleR]
    have k := Nat.mul_le_mul_left (cube 2) hq
    rw [Nat.mul_add, ← mulAssoc (cube 2) (E*m), ← mulAssoc (cube 2) E] at k
    exact k
  have pm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (grows n)
  have hz : 2*z = 2*x+u+u := by rw [hu]; poly
  have mid : rhs B (2*x+u) (2*d) ≤ lhs A C (2*x+u) (2*d) + 0 := nonnegative hc h _ _
  have bound := between_bound rfl hz (Nat.lt_of_lt_of_le pm mu) (scaled x a) mid (scaled z c)
  rw [Nat.zero_add] at bound
  have mw : m ≤ 2*x+(2*x+u)+2*z := Nat.le_trans mu <|
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  exact Nat.not_lt_of_ge bound (too_large ha mu mu mw (grows n))

theorem lower_bound {A B C : Nat} (r : ZeroName A B C) (n : Nat) :
    magnify n*r.p 0 ≤ r.p n := by
  induction n with
  | zero => exact Nat.le_of_eq (Nat.one_mul _)
  | succ n ih =>
    change 2*magnify n*r.p 0 ≤ _
    rw [mulAssoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (r.left n)

theorem upper_bound {A B C : Nat} (r : ZeroName A B C) (n : Nat) :
    r.p n+r.w ≤ magnify n*(r.p 0+r.w) := by
  induction n with
  | zero => exact Nat.le_of_eq (Nat.one_mul _).symm
  | succ n ih =>
    change _ ≤ 2*magnify n*(r.p 0+r.w)
    rw [mulAssoc]
    exact Nat.le_trans (r.right n) (Nat.mul_le_mul_left _ ih)

/-- Once the grid scale exceeds the initial linear error, a strictly
negative right endpoint cannot still be the right endpoint of the name. -/
theorem leaves_split {A B C : Nat} (r : ZeroName A B C)
    (h : lhs A C (r.p 0+r.w) r.d < rhs B (r.p 0+r.w) r.d)
    (n : Nat) (hn : err B r.w r.d < magnify n) :
    r.p n+r.w < magnify n*(r.p 0+r.w) := by
  apply Nat.lt_of_le_of_ne (upper_bound r n)
  intro he
  have b := errHigh r n
  rw [he,grid_mul,scaleR,scaleL] at b
  have pm := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  have k := Nat.mul_le_mul_left (cube (magnify n)) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at k
  have gap : err B r.w r.d*magnify n*magnify n < cube (magnify n) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hn pm) pm
  exact Nat.not_lt_of_ge b (Nat.lt_of_lt_of_le (Nat.add_lt_add_left gap _) k)

theorem grid_tail (d k n : Nat) : grid (grid d k) n = grid d (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => 2*a) ih

def tailName {A B C : Nat} (r : ZeroName A B C) (k : Nat) : ZeroName A B C where
  d := grid r.d k
  w := r.w
  p n := r.p (k+n)
  hd := by
    rw [grid_mul]
    exact Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (grows k)) r.hd
  hp := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) (grows k)) (grows_from r.hp r.left k)
  left n := r.left (k+n)
  right n := r.right (k+n)
  low n := by rw [grid_tail]; exact r.low (k+n)
  high n := by rw [grid_tail]; exact r.high (k+n)

theorem two_positive {A B C : Nat} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (h : threshold A C < capacity B) : ∃ r s : ZeroName A B C, Before r s := by
  have hd : 0 < 2*B := Nat.mul_pos (by decide) hb
  let r := fromCross hc hd (left_cross (Nat.le_of_lt h))
  let s := fromCross (Nat.mul_pos (by decide : 0 < 3) hc) hd (right_cross ha hb (Nat.le_of_lt h))
  have e : r.p 0+r.w = s.p 0 := by change C+2*C = 3*C; poly
  have neg : lhs A C (r.p 0+r.w) r.d < rhs B (r.p 0+r.w) r.d := by
    rw [e]; exact split_strict hc h
  let n := err B r.w r.d
  have sep := leaves_split r neg n (grows n)
  rw [e] at sep
  exact ⟨tailName r n,tailName s n,rfl,Nat.lt_of_lt_of_le sep (lower_bound s n)⟩

theorem two_iff (A B C : Nat) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    (∃ r s : ZeroName A B C, Before r s) ↔ threshold A C < capacity B := by
  refine ⟨?_,two_positive ha hb hc⟩
  rintro ⟨r,s,h⟩
  exact Nat.lt_of_le_of_ne (zero_necessary r) (fun e => unique_at_threshold ha hc e r s h)

def squareL (A C x y : Nat) := A*cube x + C*cube y
def squareR (B x y : Nat) := B*x*x*y

/-- For A x³ + C = B x² read the rational endpoints as d/(l+w), d/l. -/
def SquareCross (A B C l w d : Nat) : Prop :=
  (squareL A C d (l+w) ≤ squareR B d (l+w) ∧ squareR B d l ≤ squareL A C d l) ∨
  (squareR B d (l+w) ≤ squareL A C d (l+w) ∧ squareL A C d l ≤ squareR B d l)

theorem square_isolation {A B C l w d : Nat} (h : Cross C B A l w d) (n : Nat) :
    SquareCross A B C (lower C B A l w d n) w (grid d n) := by
  have g := isolation h n
  unfold Cross at g
  unfold SquareCross squareL squareR
  rw [(reciprocal C B A _ _).1, (reciprocal C B A _ _).2,
      (reciprocal C B A _ _).1, (reciprocal C B A _ _).2] at g
  exact g.elim (fun e => .inr ⟨e.2,e.1⟩) (fun e => .inl ⟨e.2,e.1⟩)

/- Remove the shared-grid convention. A strict inequality between rational
endpoints at any common depth separates the represented real values. -/
def LeftOf {A B C : Nat} (r s : ZeroName A B C) :=
  ∃ n, (r.p n + r.w)*s.d < s.p n*r.d

theorem before_left {A B C : Nat} {r s : ZeroName A B C} (h : Before r s) : LeftOf r s := by
  refine ⟨0,?_⟩
  rw [h.1]
  exact Nat.mul_lt_mul_of_pos_right h.2 s.hd

theorem grid_scale (a d n : Nat) : grid (d*a) n = grid d n*a := by
  rw [grid_mul,grid_mul,mulAssoc]

def scaleName {A B C : Nat} (r : ZeroName A B C) (a : Nat) (ha : 0 < a) : ZeroName A B C where
  d := r.d*a
  w := r.w*a
  p n := r.p n*a
  hd := Nat.mul_pos r.hd ha
  hp := Nat.mul_pos r.hp ha
  left n := by rw [← mulAssoc]; exact Nat.mul_le_mul_right _ (r.left n)
  right n := by
    rw [← addMul,← addMul,← mulAssoc]
    exact Nat.mul_le_mul_right _ (r.right n)
  low n := by
    rw [← addMul,grid_scale,Nat.mul_comm _ a,Nat.mul_comm (grid r.d n) a,
      Nat.mul_comm (r.p n+r.w) a,scaleL,scaleR]
    exact Nat.mul_le_mul_left _ (r.low n)
  high n := by
    rw [← addMul,grid_scale,Nat.mul_comm _ a,Nat.mul_comm (grid r.d n) a,
      Nat.mul_comm (r.p n+r.w) a,scaleL,scaleR]
    exact Nat.mul_le_mul_left _ (r.high n)

theorem later {A B C : Nat} {r s : ZeroName A B C} {n : Nat}
    (h : (r.p n+r.w)*s.d < s.p n*r.d) (k : Nat) :
    (r.p (n+k)+r.w)*s.d < s.p (n+k)*r.d := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have e := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)
    rw [← mulAssoc,← mulAssoc] at e
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (r.right (n+k))) <|
      Nat.lt_of_lt_of_le e (Nat.mul_le_mul_right _ (s.left (n+k)))

theorem align {A B C : Nat} (r s : ZeroName A B C) {n : Nat}
    (h : (r.p n+r.w)*s.d < s.p n*r.d) {k : Nat} (hk : 0 < k) :
    Before (tailName (scaleName r (s.d*k) (Nat.mul_pos s.hd hk)) n)
      (tailName (scaleName s (r.d*k) (Nat.mul_pos r.hd hk)) n) := by
  constructor
  · change grid (r.d*(s.d*k)) n = grid (s.d*(r.d*k)) n
    rw [mulSwap r.d]
  · change r.p n*(s.d*k)+r.w*(s.d*k) < s.p n*(r.d*k)
    rw [← addMul,← mulAssoc,← mulAssoc]
    exact Nat.mul_lt_mul_of_pos_right h hk

theorem sameScale {A B C : Nat} (r : ZeroName A B C) {a b : Nat} (e : a = b)
    (ha : 0 < a) (hb : 0 < b) : scaleName r a ha = scaleName r b hb := by cases e; rfl

theorem no_three {A B C : Nat} (ha : 0 < A) (r s t : ZeroName A B C)
    (h : LeftOf r s) (g : LeftOf s t) : False := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := g
  have a := align r s (later (r := r) (s := s) hn k) t.hd
  have b := align s t (later (r := s) (s := t) hk n) r.hd
  rw [Nat.add_comm k n, sameScale s (Nat.mul_comm t.d r.d)
    (Nat.mul_pos t.hd r.hd) (Nat.mul_pos r.hd t.hd)] at b
  exact at_most_two ha _ _ _ a b

theorem two_roots_iff (A B C : Nat) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    (∃ r s : ZeroName A B C, LeftOf r s) ↔ threshold A C < capacity B := by
  constructor
  · rintro ⟨r,s,n,h⟩
    exact (two_iff A B C ha hb hc).mp ⟨_,_,align r s h Nat.zero_lt_one⟩
  · intro h
    obtain ⟨r,s,hrs⟩ := two_positive ha hb hc h
    exact ⟨r,s,before_left hrs⟩

/-- In the reciprocal chart, ZeroName C B A represents a positive root
of A x³ + C = B x² and LeftOf orders these roots from right to left. -/
theorem square_criterion (A B C : Nat) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    (Nonempty (ZeroName C B A) ↔ 27*C*A*A ≤ 4*cube B) ∧
    ((∃ r s : ZeroName C B A, LeftOf r s) ↔ 27*C*A*A < 4*cube B) :=
  ⟨positive_root_iff C B A hb ha, two_roots_iff C B A hc hb ha⟩

/-- Avoid adjoining an irrational maximizer. With q=A*x², q+v=B,
the square of x*(B-A*x²) times 27*A is 27*q*v². The missing amount
vanishes exactly at 3*q=B for B>0. -/
theorem peak_square_gap (q v t : Nat) (h : Apart (2*q) v t) :
    capacity (q+v) = 27*q*v*v + t*t*(q+4*v) := by
  have g : Apart (2*(q+v)) (3*v) t := by
    rcases h with e|e
    · left; rw [Nat.mul_add,e]; poly
    · right
      calc
        3*v = v+2*v := by poly
        _ = (2*q+t)+2*v := by rw [← e]
        _ = _ := by poly
  have k := scaled_gap (q+v) v t g
  apply cancelEq (c := 27*cube v)
  unfold capacity
  rw [k, show q+v+3*v = q+4*v by poly]
  unfold cube; products

theorem linear_peak (q v : Nat) (hb : 0 < q+v) :
    27*q*v*v ≤ capacity (q+v) ∧ (27*q*v*v = capacity (q+v) ↔ 3*q = q+v) := by
  obtain ⟨t,h⟩ := distExists (2*q) v
  rw [peak_square_gap q v t h]
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · intro he
    have hk : 0 < q+4*v := Nat.lt_of_lt_of_le hb (Nat.add_le_add_left
      (by have p := Nat.mul_le_mul_right v (by decide : 1 ≤ 4); rw [Nat.one_mul] at p; exact p) _)
    have e : 2*q = v := Decidable.byContradiction fun hn =>
      Nat.ne_of_lt (Nat.lt_add_of_pos_right (strict_gap _ _ _ _ h hn hk)) he
    rw [← e]; poly
  · intro he
    have e : 2*q = v := cancelEq (c := q) (by
      rw [show 2*q+q = 3*q by poly, he, Nat.add_comm])
    have ht : t = 0 := by
      rw [e] at h
      rcases h with w|w <;> exact cancelEq (c := v) (by rw [Nat.add_comm,← w,Nat.zero_add])
    rw [ht,Nat.zero_mul,Nat.add_zero]

/-- Simultaneous isolation for z³+1=3z and, by inversion, x³+1=3x². -/
theorem example_brackets :
    grid 6 8 = 1536 ∧ lower 1 3 1 1 2 6 8 = 532 ∧ lower 1 3 1 3 18 6 8 = 2352 :=
  ⟨rfl,rfl,rfl⟩

end SharafCubics
