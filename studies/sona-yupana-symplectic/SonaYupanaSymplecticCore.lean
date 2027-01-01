/-!
# Chokwe Sona F2-Symplectic Bicycle Rank & Andean Yupana Radix-b Dichotomy

Pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom syntax/notation escapes) of classical grid and linear-algebra identities and a modern radix model motivated by historical artefacts (not a reconstruction):

- **Pillar A (Chokwe Sona F2-Symplectic Bicycle Rank Theorem):**
  Universal F2 linear algebra (echelon basis, cardinality dimension, rank-nullity,
  orthogonal complement), universal Darboux symplectic decomposition and even-rank
  theorem for all alternating F2 matrices, universal bipartite cycle-Gram bicycle
  dimension law `dim(C cap C*) = nu - rank_F2(C C^T)`, universal Chokwe Sona plait
  short exact sequence `c_P(T) = k(T) + dim(C(T) cap C*(T))` for all `m x n` grids
  and all mirror subsets, universal bare-grid `gcd(m, n)` torus unfolding theorem,
  and exact kernel-verified censuses on `2x2`, `2x3`, `2x4`, `3x3`, and full `3x4`.

- **Pillar B (Andean Yupana Universal Radix-b Carry-Free Closure Dichotomy):**
  Universal unsigned 2-step local quotient-remainder addition over `{0, ..., D}` in
  radix `b >= 2`: exact closure biconditional `Closed(b, D) <-> b >= 3 /\ D >= b + 1`
  (for `D >= 1`), exact `b + 2` failing-quadruple law at `D = b` (`12` at `b = 10`; the closure ceiling 11 equals the sum of the illustrative weights), universal binary `b = 2`
  impossibility for all `D >= 1`, multi-digit positional exactness and radius-1
  locality, illustrative `{1, 2, 3, 5}` completeness, and binary 3:2 CSA escape.
-/

namespace SonaYupanaSymplectic

-- ============================================================================
-- Section 1: Pure-Init Helpers and F2 Field Arithmetic
-- ============================================================================

private theorem ite_true_rw {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_rw {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem dite_pos_rw {α : Sort u} {c : Prop} [Decidable c]
    {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by
  split
  · rfl
  · contradiction

private theorem dite_neg_rw {α : Sort u} {c : Prop} [Decidable c]
    {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by
  split
  · contradiction
  · rfl

/-- The prime field F_2 with two elements. -/
inductive F2 where
  | zero : F2
  | one : F2
  deriving DecidableEq, Repr

namespace F2

def add : F2 → F2 → F2
  | zero, b => b
  | one, zero => one
  | one, one => zero

def mul : F2 → F2 → F2
  | zero, zero => zero
  | zero, one => zero
  | one, zero => zero
  | one, one => one

def neg (a : F2) : F2 := a

instance : OfNat F2 0 := ⟨F2.zero⟩
instance : OfNat F2 1 := ⟨F2.one⟩
instance : Add F2 := ⟨F2.add⟩
instance : Mul F2 := ⟨F2.mul⟩
instance : Neg F2 := ⟨F2.neg⟩

theorem zero_def : (0 : F2) = F2.zero := rfl
theorem one_def : (1 : F2) = F2.one := rfl

theorem zero_ne_one : (0 : F2) ≠ 1 := by decide
theorem one_ne_zero : (1 : F2) ≠ 0 := by decide

theorem eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem add_comm (a b : F2) : a + b = b + a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : F2) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem zero_add (a : F2) : (0 : F2) + a = a := by
  cases a <;> rfl

theorem add_zero (a : F2) : a + (0 : F2) = a := by
  cases a <;> rfl

theorem add_self (a : F2) : a + a = 0 := by
  cases a <;> rfl

theorem add_left_cancel {a b c : F2} (h : a + b = a + c) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases h

theorem add_eq_zero_iff (a b : F2) : a + b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

theorem add_eq_iff (a b c : F2) : a + b = c ↔ a = b + c := by
  cases a <;> cases b <;> cases c <;> decide

theorem mul_comm (a b : F2) : a * b = b * a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : F2) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem zero_mul (a : F2) : (0 : F2) * a = 0 := by
  cases a <;> rfl

theorem mul_zero (a : F2) : a * (0 : F2) = 0 := by
  cases a <;> rfl

theorem one_mul (a : F2) : (1 : F2) * a = a := by
  cases a <;> rfl

theorem mul_one (a : F2) : a * (1 : F2) = a := by
  cases a <;> rfl

theorem mul_self (a : F2) : a * a = a := by
  cases a <;> rfl

theorem left_distrib (a b c : F2) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem right_distrib (a b c : F2) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl

def ofBool (b : Bool) : F2 := if b then 1 else 0

end F2

-- ============================================================================
-- Section 2: Finite Vectors, Matrices, Sums, and List Counting Utilities
-- ============================================================================

abbrev Vec (n : Nat) := Fin n → F2
abbrev Mat (m n : Nat) := Fin m → Fin n → F2

def vecZero (n : Nat) : Vec n := fun _ => 0

def vecAdd {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i

def vecScale {n : Nat} (a : F2) (u : Vec n) : Vec n := fun i => a * u i

def vecUnit {n : Nat} (k : Fin n) : Vec n := fun i => if i = k then 1 else 0

def vecHead {n : Nat} (v : Vec (n + 1)) : F2 := v ⟨0, Nat.zero_lt_succ n⟩

def vecTail {n : Nat} (v : Vec (n + 1)) : Vec n :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def vecCons {n : Nat} (a : F2) (v : Vec n) : Vec (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨k + 1, h⟩ => v ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem vecAdd_comm {n : Nat} (u v : Vec n) : vecAdd u v = vecAdd v u := by
  funext i; exact F2.add_comm (u i) (v i)

theorem vecAdd_assoc {n : Nat} (u v w : Vec n) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; exact F2.add_assoc (u i) (v i) (w i)

theorem vecAdd_zero {n : Nat} (u : Vec n) : vecAdd u (vecZero n) = u := by
  funext i; exact F2.add_zero (u i)

theorem vecZero_add {n : Nat} (u : Vec n) : vecAdd (vecZero n) u = u := by
  funext i; exact F2.zero_add (u i)

theorem vecAdd_self {n : Nat} (u : Vec n) : vecAdd u u = vecZero n := by
  funext i; exact F2.add_self (u i)

theorem vecAdd_cancel_left {n : Nat} (u v : Vec n) : vecAdd u (vecAdd u v) = v := by
  rw [← vecAdd_assoc, vecAdd_self, vecZero_add]

theorem vecAdd_cancel_right {n : Nat} (u v : Vec n) : vecAdd (vecAdd u v) v = u := by
  rw [vecAdd_assoc, vecAdd_self, vecAdd_zero]

theorem vecScale_zero {n : Nat} (u : Vec n) : vecScale 0 u = vecZero n := by
  funext i; exact F2.zero_mul (u i)

theorem vecScale_one {n : Nat} (u : Vec n) : vecScale 1 u = u := by
  funext i; exact F2.one_mul (u i)

theorem vecScale_add {n : Nat} (a : F2) (u v : Vec n) :
    vecScale a (vecAdd u v) = vecAdd (vecScale a u) (vecScale a v) := by
  funext i; exact F2.left_distrib a (u i) (v i)

theorem vecHead_cons {n : Nat} (a : F2) (v : Vec n) : vecHead (vecCons a v) = a := rfl

theorem vecTail_cons {n : Nat} (a : F2) (v : Vec n) : vecTail (vecCons a v) = v := by
  funext ⟨i, hi⟩; rfl

theorem vecCons_head_tail {n : Nat} (v : Vec (n + 1)) :
    vecCons (vecHead v) (vecTail v) = v := by
  funext ⟨i, hi⟩
  cases i <;> rfl

theorem vecCons_inj {n : Nat} {a b : F2} {u v : Vec n}
    (h : vecCons a u = vecCons b v) : a = b ∧ u = v := by
  constructor
  · have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
    exact h0
  · funext ⟨i, hi⟩
    have hi' := congrFun h ⟨i + 1, Nat.succ_lt_succ hi⟩
    exact hi'

theorem vecCons_add {n : Nat} (a b : F2) (u v : Vec n) :
    vecAdd (vecCons a u) (vecCons b v) = vecCons (a + b) (vecAdd u v) := by
  funext ⟨i, hi⟩
  cases i <;> rfl

theorem vecCons_zero {n : Nat} : vecCons (0 : F2) (vecZero n) = vecZero (n + 1) := by
  funext ⟨i, hi⟩
  cases i <;> rfl

/-- Sum over `Fin n` in F_2. -/
def f2Sum : {n : Nat} → (Fin n → F2) → F2
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + f2Sum (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem f2Sum_zero (n : Nat) : f2Sum (fun _ : Fin n => (0 : F2)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [f2Sum, F2.zero_add]
    exact ih

theorem f2Sum_congr {n : Nat} {f g : Fin n → F2} (h : ∀ i, f i = g i) :
    f2Sum f = f2Sum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [f2Sum]
    rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

theorem f2Sum_add {n : Nat} (f g : Fin n → F2) :
    f2Sum (fun i => f i + g i) = f2Sum f + f2Sum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [f2Sum]
    rw [ih]
    rw [F2.add_assoc, ← F2.add_assoc (g ⟨0, _⟩), F2.add_comm (g ⟨0, _⟩),
        F2.add_assoc, ← F2.add_assoc]

theorem f2Sum_scale {n : Nat} (a : F2) (f : Fin n → F2) :
    f2Sum (fun i => a * f i) = a * f2Sum f := by
  induction n with
  | zero => exact (F2.mul_zero a).symm
  | succ k ih =>
    simp only [f2Sum]
    rw [ih, F2.left_distrib]

theorem f2Sum_scale_right {n : Nat} (f : Fin n → F2) (a : F2) :
    f2Sum (fun i => f i * a) = f2Sum f * a := by
  calc
    f2Sum (fun i => f i * a) = f2Sum (fun i => a * f i) :=
      f2Sum_congr (fun i => F2.mul_comm (f i) a)
    _ = a * f2Sum f := f2Sum_scale a f
    _ = f2Sum f * a := F2.mul_comm a (f2Sum f)

theorem f2Sum_swap {m n : Nat} (f : Fin m → Fin n → F2) :
    f2Sum (fun i => f2Sum (fun j => f i j)) = f2Sum (fun j => f2Sum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [f2Sum]
    exact (f2Sum_zero n).symm
  | succ k ih =>
    simp only [f2Sum]
    rw [ih (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)]
    rw [← f2Sum_add]

theorem f2Sum_ite_eq {n : Nat} (k : Fin n) (f : Fin n → F2) :
    f2Sum (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        simp only [f2Sum, ↓reduceIte]
        have hrest : f2Sum (fun i : Fin m =>
            if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = ⟨0, hk⟩
            then f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) = 0 := by
          calc
            _ = f2Sum (fun _ : Fin m => (0 : F2)) := by
              apply f2Sum_congr
              intro i
              have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) ≠ ⟨0, hk⟩ := by
                intro heq
                have := congrArg Fin.val heq
                exact Nat.succ_ne_zero i.val this
              exact ite_false_rw hne
            _ = 0 := f2Sum_zero m
        rw [hrest, F2.add_zero]
      | succ kv' =>
        simp only [f2Sum]
        have hne0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨kv' + 1, hk⟩ := by
          intro heq
          have := congrArg Fin.val heq
          exact Nat.succ_ne_zero kv' this.symm
        rw [ite_false_rw hne0, F2.zero_add]
        have hcongr :
            f2Sum (fun i : Fin m =>
              if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = ⟨kv' + 1, hk⟩
              then f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) =
            f2Sum (fun i : Fin m =>
              if i = ⟨kv', Nat.lt_of_succ_lt_succ hk⟩
              then f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) := by
          apply f2Sum_congr
          intro i
          by_cases h : i = ⟨kv', Nat.lt_of_succ_lt_succ hk⟩
          · have h' : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = ⟨kv' + 1, hk⟩ := by
              apply Fin.ext
              exact congrArg (fun x => x.val + 1) h
            rw [ite_true_rw h', ite_true_rw h]
          · have h' : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) ≠ ⟨kv' + 1, hk⟩ := by
              intro heq
              apply h
              apply Fin.ext
              exact Nat.succ.inj (congrArg Fin.val heq)
            rw [ite_false_rw h', ite_false_rw h]
        rw [hcongr]
        exact ih ⟨kv', Nat.lt_of_succ_lt_succ hk⟩ (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def dot {n : Nat} (u v : Vec n) : F2 := f2Sum (fun i => u i * v i)

def matMulVec {m n : Nat} (A : Mat m n) (v : Vec n) : Vec m :=
  fun i => dot (A i) v

def matTranspose {m n : Nat} (A : Mat m n) : Mat n m := fun j i => A i j

def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => f2Sum (fun t => A i t * B t j)

def matId (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0

theorem dot_comm {n : Nat} (u v : Vec n) : dot u v = dot v u :=
  f2Sum_congr (fun i => F2.mul_comm (u i) (v i))

theorem dot_zero_left {n : Nat} (v : Vec n) : dot (vecZero n) v = 0 := by
  calc
    dot (vecZero n) v = f2Sum (fun _ : Fin n => (0 : F2)) :=
      f2Sum_congr (fun i => F2.zero_mul (v i))
    _ = 0 := f2Sum_zero n

theorem dot_zero_right {n : Nat} (u : Vec n) : dot u (vecZero n) = 0 := by
  rw [dot_comm]; exact dot_zero_left u

theorem dot_add_left {n : Nat} (u v w : Vec n) :
    dot (vecAdd u v) w = dot u w + dot v w := by
  unfold dot
  rw [← f2Sum_add]
  exact f2Sum_congr (fun i => F2.right_distrib (u i) (v i) (w i))

theorem dot_add_right {n : Nat} (u v w : Vec n) :
    dot u (vecAdd v w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_scale_left {n : Nat} (a : F2) (u v : Vec n) :
    dot (vecScale a u) v = a * dot u v := by
  unfold dot
  rw [← f2Sum_scale]
  exact f2Sum_congr (fun i => F2.mul_assoc a (u i) (v i))

theorem dot_scale_right {n : Nat} (a : F2) (u v : Vec n) :
    dot u (vecScale a v) = a * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem dot_unit_right {n : Nat} (u : Vec n) (k : Fin n) :
    dot u (vecUnit k) = u k := by
  unfold dot vecUnit
  calc
    f2Sum (fun i => u i * (if i = k then 1 else 0))
        = f2Sum (fun i => if i = k then u i else 0) := by
          apply f2Sum_congr
          intro i
          by_cases h : i = k
          · rw [ite_true_rw h, ite_true_rw h, F2.mul_one]
          · rw [ite_false_rw h, ite_false_rw h, F2.mul_zero]
    _ = u k := f2Sum_ite_eq k u

theorem dot_unit_left {n : Nat} (k : Fin n) (u : Vec n) :
    dot (vecUnit k) u = u k := by
  rw [dot_comm]; exact dot_unit_right u k

theorem dot_self_eq_sum {n : Nat} (u : Vec n) :
    dot u u = f2Sum u :=
  f2Sum_congr (fun i => F2.mul_self (u i))

theorem matMulVec_add {m n : Nat} (A : Mat m n) (u v : Vec n) :
    matMulVec A (vecAdd u v) = vecAdd (matMulVec A u) (matMulVec A v) := by
  funext i; exact dot_add_right (A i) u v

theorem matMulVec_zero {m n : Nat} (A : Mat m n) :
    matMulVec A (vecZero n) = vecZero m := by
  funext i; exact dot_zero_right (A i)

theorem matMulVec_scale {m n : Nat} (A : Mat m n) (a : F2) (u : Vec n) :
    matMulVec A (vecScale a u) = vecScale a (matMulVec A u) := by
  funext i; exact dot_scale_right a (A i) u

theorem matMulVec_id {n : Nat} (v : Vec n) : matMulVec (matId n) v = v := by
  funext i
  unfold matMulVec matId dot
  calc
    f2Sum (fun j => (if i = j then (1 : F2) else 0) * v j)
        = f2Sum (fun j => if j = i then v j else 0) := by
          apply f2Sum_congr
          intro j
          by_cases h : j = i
          · rw [ite_true_rw h.symm, ite_true_rw h, F2.one_mul]
          · have h' : i ≠ j := fun heq => h heq.symm
            rw [ite_false_rw h', ite_false_rw h, F2.zero_mul]
    _ = v i := f2Sum_ite_eq i v

theorem matMulVec_assoc {m k n : Nat} (A : Mat m k) (B : Mat k n) (v : Vec n) :
    matMulVec (matMul A B) v = matMulVec A (matMulVec B v) := by
  funext i
  unfold matMulVec matMul dot
  calc
    f2Sum (fun j => f2Sum (fun t => A i t * B t j) * v j)
        = f2Sum (fun j => f2Sum (fun t => (A i t * B t j) * v j)) :=
          f2Sum_congr (fun j => (f2Sum_scale_right (fun t => A i t * B t j) (v j)).symm)
    _ = f2Sum (fun t => f2Sum (fun j => (A i t * B t j) * v j)) := f2Sum_swap _
    _ = f2Sum (fun t => f2Sum (fun j => A i t * (B t j * v j))) :=
          f2Sum_congr (fun t => f2Sum_congr (fun j => F2.mul_assoc _ _ _))
    _ = f2Sum (fun t => A i t * f2Sum (fun j => B t j * v j)) :=
          f2Sum_congr (fun t => f2Sum_scale _ _)

theorem dot_matMulVec_transpose {m n : Nat} (A : Mat m n) (x : Vec m) (y : Vec n) :
    dot x (matMulVec A y) = dot (matMulVec (matTranspose A) x) y := by
  unfold dot matMulVec matTranspose
  calc
    f2Sum (fun i => x i * f2Sum (fun j => A i j * y j))
        = f2Sum (fun i => f2Sum (fun j => x i * (A i j * y j))) :=
          f2Sum_congr (fun i => (f2Sum_scale _ _).symm)
    _ = f2Sum (fun j => f2Sum (fun i => x i * (A i j * y j))) := f2Sum_swap _
    _ = f2Sum (fun j => f2Sum (fun i => (A i j * x i) * y j)) := by
          apply f2Sum_congr; intro j; apply f2Sum_congr; intro i
          rw [← F2.mul_assoc, F2.mul_comm (x i) (A i j)]
    _ = f2Sum (fun j => f2Sum (fun i => A i j * x i) * y j) :=
          f2Sum_congr (fun j => f2Sum_scale_right _ _)

-- ----------------------------------------------------------------------------
-- Finite Enumeration and Exact List-Based Counting (Pure Init)
-- ----------------------------------------------------------------------------

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFin n).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hf : ∀ a b, f a = f b → a = b) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rcases List.nodup_cons.mp h with ⟨ha, ht⟩
    simp only [List.map, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact ha (hf b a hfb ▸ hb)

private def decImp {p q : Prop} [Decidable p] [Decidable q] : Decidable (p → q) :=
  if hp : p then
    if hq : q then isTrue (fun _ => hq) else isFalse (fun h => hq (h hp))
  else
    isTrue (fun h => absurd h hp)

theorem allFin_mem {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact List.Mem.head _
      | succ v' =>
        apply List.Mem.tail
        exact List.mem_map.mpr ⟨⟨v', Nat.lt_of_succ_lt_succ hv⟩, ih _, rfl⟩

theorem allFin_nodup (n : Nat) : (allFin n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    simp only [allFin]
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
      have := congrArg Fin.val hj
      exact Nat.succ_ne_zero j.val this
    · exact nodup_map_of_inj (fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val hab))) ih

theorem allFin_length (n : Nat) : (allFin n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allFin, List.length_cons, List.length_map, ih]

def allVecs : (n : Nat) → List (Vec n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (vecCons 0) ++ (allVecs n).map (vecCons 1)

theorem allVecs_mem {n : Nat} (v : Vec n) : v ∈ allVecs n := by
  induction n with
  | zero =>
    have hv : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    rw [hv]; exact List.Mem.head _
  | succ k ih =>
    rw [← vecCons_head_tail v]
    simp only [allVecs, List.mem_append]
    cases F2.eq_zero_or_one (vecHead v) with
    | inl h0 =>
      rw [h0]
      exact Or.inl (List.mem_map_of_mem (ih (vecTail v)))
    | inr h1 =>
      rw [h1]
      exact Or.inr (List.mem_map_of_mem (ih (vecTail v)))

theorem allVecs_nodup (n : Nat) : (allVecs n).Nodup := by
  induction n with
  | zero =>
    simp only [allVecs, List.nodup_cons, List.not_mem_nil, not_false_eq_true, true_and]
    exact List.Pairwise.nil
  | succ k ih =>
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj (fun _ _ hab => (vecCons_inj hab).2) ih
    · exact nodup_map_of_inj (fun _ _ hab => (vecCons_inj hab).2) ih
    · intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      exact F2.zero_ne_one (vecCons_inj heq).1

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

instance decEqVec (n : Nat) : DecidableEq (Vec n) := fun u v =>
  if h : (allFin n).all (fun i => decide (u i = v i)) then
    isTrue (by
      funext i
      have h1 := List.all_eq_true.mp h i (allFin_mem i)
      exact of_decide_eq_true h1)
  else
    isFalse (by
      intro heq
      apply h
      rw [List.all_eq_true]
      intro i _
      exact decide_eq_true (congrFun heq i))

def decForallFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∀ i : Fin n, P i) :=
  if h : (allFin n).all (fun i => decide (P i)) then
    isTrue (fun i => of_decide_eq_true (List.all_eq_true.mp h i (allFin_mem i)))
  else
    isFalse (fun hall => h (List.all_eq_true.mpr (fun i _ => decide_eq_true (hall i))))

def decExistsFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ i : Fin n, P i) :=
  if h : (allFin n).any (fun i => decide (P i)) then
    isTrue (by
      rcases List.any_eq_true.mp h with ⟨i, _, hi⟩
      exact ⟨i, of_decide_eq_true hi⟩)
  else
    isFalse (fun ⟨i, hi⟩ => h (List.any_eq_true.mpr ⟨i, allFin_mem i, decide_eq_true hi⟩))

def decForallVec {n : Nat} (P : Vec n → Prop) [DecidablePred P] :
    Decidable (∀ v : Vec n, P v) :=
  if h : (allVecs n).all (fun v => decide (P v)) then
    isTrue (fun v => of_decide_eq_true (List.all_eq_true.mp h v (allVecs_mem v)))
  else
    isFalse (fun hall => h (List.all_eq_true.mpr (fun v _ => decide_eq_true (hall v))))

def decExistsVec {n : Nat} (P : Vec n → Prop) [DecidablePred P] :
    Decidable (∃ v : Vec n, P v) :=
  if h : (allVecs n).any (fun v => decide (P v)) then
    isTrue (by
      rcases List.any_eq_true.mp h with ⟨v, _, hv⟩
      exact ⟨v, of_decide_eq_true hv⟩)
  else
    isFalse (fun ⟨v, hv⟩ => h (List.any_eq_true.mpr ⟨v, allVecs_mem v, decide_eq_true hv⟩))

-- Nodup list cardinality lemmas (pure Init)
private theorem nodup_filter_of_nodup {α : Type} {l : List α} {p : α → Bool}
    (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rcases List.nodup_cons.mp h with ⟨ha, ht⟩
    simp only [List.filter]
    cases hp : p a
    · exact ih ht
    · rw [List.nodup_cons]
      exact ⟨fun hm => ha (List.mem_filter.mp hm).1, ih ht⟩

private theorem length_erase_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    by_cases hax : x = a
    · subst hax
      simp [List.erase]
    · have hbeq : (x == a) = false := beq_false_of_ne hax
      simp only [List.erase, hbeq, List.length_cons]
      cases h with
      | head => exact absurd rfl hax
      | tail _ ht =>
        have := ih ht
        omega

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x a : α} {l : List α}
    (hx : x ∈ l) (hne : x ≠ a) : x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons y t ih =>
    by_cases hya : y = a
    · subst hya
      simp only [List.erase, beq_self_eq_true]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ ht => exact ht
    · have hbeq : (y == a) = false := beq_false_of_ne hya
      simp only [List.erase, hbeq]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, ht⟩
    have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
    have hsub' : ∀ x, x ∈ t → x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha (heq ▸ hx)
      exact mem_erase_of_ne (hsub x (List.Mem.tail _ hx)) hne
    have hle := ih ht hsub'
    have her := length_erase_of_mem ha2
    simp only [List.length_cons]
    omega

private theorem nodup_subset_eq_mem_of_length_eq {α : Type} [DecidableEq α]
    {l1 l2 : List α} (h1 : l1.Nodup)
    (hsub : ∀ x, x ∈ l1 → x ∈ l2) (hlen : l1.length = l2.length) :
    ∀ x, x ∈ l2 → x ∈ l1 := by
  intro x hx2
  apply Classical.byContradiction
  intro hnx1
  have hnod : (x :: l1).Nodup := List.nodup_cons.mpr ⟨hnx1, h1⟩
  have hsub' : ∀ y, y ∈ x :: l1 → y ∈ l2 := by
    intro y hy
    cases hy with
    | head => exact hx2
    | tail _ ht => exact hsub y ht
  have hle := nodup_length_le_of_subset hnod hsub'
  simp only [List.length_cons] at hle
  omega

private theorem nodup_bij_length_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {l1 : List α} {l2 : List β} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (f : α → β) (g : β → α)
    (hf_mem : ∀ x, x ∈ l1 → f x ∈ l2)
    (hg_mem : ∀ y, y ∈ l2 → g y ∈ l1)
    (hgf : ∀ x, x ∈ l1 → g (f x) = x)
    (hfg : ∀ y, y ∈ l2 → f (g y) = y) :
    l1.length = l2.length := by
  have h12 : l1.length ≤ l2.length := by
    have hnod : (l1.map f).Nodup := by
      have : ∀ l : List α, l.Nodup → (∀ x, x ∈ l → x ∈ l1) → (l.map f).Nodup := by
        intro l hl hsub
        induction l with
        | nil => exact List.Pairwise.nil
        | cons a t ih =>
          rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
          simp only [List.map, List.nodup_cons]
          refine ⟨?_, ih ht (fun x hx => hsub x (List.Mem.tail _ hx))⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
          have ha1 := hsub a (List.Mem.head _)
          have hb1 := hsub b (List.Mem.tail _ hb)
          have hab : a = b := by
            have := congrArg g hfb
            rw [hgf a ha1, hgf b hb1] at this
            exact this.symm
          exact ha (hab ▸ hb)
      exact this l1 h1 (fun _ hx => hx)
    have hle := nodup_length_le_of_subset hnod (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hf_mem x hx)
    simpa [List.length_map] using hle
  have h21 : l2.length ≤ l1.length := by
    have hnod : (l2.map g).Nodup := by
      have : ∀ l : List β, l.Nodup → (∀ y, y ∈ l → y ∈ l2) → (l.map g).Nodup := by
        intro l hl hsub
        induction l with
        | nil => exact List.Pairwise.nil
        | cons a t ih =>
          rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
          simp only [List.map, List.nodup_cons]
          refine ⟨?_, ih ht (fun y hy => hsub y (List.Mem.tail _ hy))⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, hgb⟩
          have ha2 := hsub a (List.Mem.head _)
          have hb2 := hsub b (List.Mem.tail _ hb)
          have hab : a = b := by
            have := congrArg f hgb
            rw [hfg a ha2, hfg b hb2] at this
            exact this.symm
          exact ha (hab ▸ hb)
      exact this l2 h2 (fun _ hy => hy)
    have hle := nodup_length_le_of_subset hnod (fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact hg_mem y hy)
    simpa [List.length_map] using hle
  omega

private theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ k =>
      have : 2 ^ (k + 1) ≥ 2 := by
        have hk : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by omega)
        rw [Nat.pow_succ]; omega
      simp at h; omega
  | succ k ih =>
    cases b with
    | zero =>
      have hk : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by omega)
      rw [Nat.pow_succ] at h; simp at h; omega
    | succ j =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      have hkj : 2 ^ k = 2 ^ j := by omega
      exact congrArg Nat.succ (ih hkj)

private theorem pow2_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hna
    have hlt : b < a := Nat.lt_of_not_le hna
    have hpow : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hlt
    omega
  · intro h
    exact Nat.pow_le_pow_right (by omega) h

-- ============================================================================
-- Section 3: F2 Subspaces, Constructive Echelon Basis, Dimension, Rank-Nullity
-- ============================================================================

/-- A decidable linear subspace of F_2^n (additive closure suffices over F_2). -/
structure Subspace (n : Nat) where
  mem : Vec n → Prop
  dec : DecidablePred mem
  zero_mem : mem (vecZero n)
  add_mem : ∀ {u v}, mem u → mem v → mem (vecAdd u v)

attribute [instance] Subspace.dec

def subList {n : Nat} (W : Subspace n) : List (Vec n) :=
  (allVecs n).filter (fun v => decide (W.mem v))

def cardSub {n : Nat} (W : Subspace n) : Nat := (subList W).length

theorem subList_nodup {n : Nat} (W : Subspace n) : (subList W).Nodup :=
  nodup_filter_of_nodup (allVecs_nodup n)

theorem mem_subList_iff {n : Nat} (W : Subspace n) (v : Vec n) :
    v ∈ subList W ↔ W.mem v := by
  unfold subList
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩; exact of_decide_eq_true h
  · intro h; exact ⟨allVecs_mem v, decide_eq_true h⟩

theorem cardSub_pos {n : Nat} (W : Subspace n) : 0 < cardSub W := by
  unfold cardSub
  have hmem : vecZero n ∈ subList W := (mem_subList_iff W (vecZero n)).mpr W.zero_mem
  cases h : subList W with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => exact Nat.zero_lt_succ _

def topSub (n : Nat) : Subspace n where
  mem := fun _ => True
  dec := fun _ => isTrue trivial
  zero_mem := trivial
  add_mem := fun _ _ => trivial

def botSub (n : Nat) : Subspace n where
  mem := fun v => v = vecZero n
  dec := fun v => decEqVec n v (vecZero n)
  zero_mem := rfl
  add_mem := fun hu hv => by rw [hu, hv, vecZero_add]

def interSub {n : Nat} (U V : Subspace n) : Subspace n where
  mem := fun v => U.mem v ∧ V.mem v
  dec := fun v => @instDecidableAnd _ _ (U.dec v) (V.dec v)
  zero_mem := ⟨U.zero_mem, V.zero_mem⟩
  add_mem := fun ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ => ⟨U.add_mem hu1 hv1, V.add_mem hu2 hv2⟩

def linComb {d n : Nat} (B : Fin d → Vec n) (c : Vec d) : Vec n :=
  fun j => f2Sum (fun i => c i * B i j)

theorem linComb_zero {d n : Nat} (B : Fin d → Vec n) :
    linComb B (vecZero d) = vecZero n := by
  funext j
  unfold linComb vecZero
  calc
    f2Sum (fun i => (0 : F2) * B i j) = f2Sum (fun _ : Fin d => (0 : F2)) :=
      f2Sum_congr (fun i => F2.zero_mul _)
    _ = 0 := f2Sum_zero d

theorem linComb_add {d n : Nat} (B : Fin d → Vec n) (c1 c2 : Vec d) :
    linComb B (vecAdd c1 c2) = vecAdd (linComb B c1) (linComb B c2) := by
  funext j
  unfold linComb vecAdd
  rw [← f2Sum_add]
  exact f2Sum_congr (fun i => F2.right_distrib (c1 i) (c2 i) (B i j))

/-- An echelon basis of `W : Subspace n` of length `d` with strictly increasing pivots. -/
structure EchelonBasis {n : Nat} (W : Subspace n) (d : Nat) where
  vec : Fin d → Vec n
  piv : Fin d → Fin n
  mem_W : ∀ i, W.mem (vec i)
  piv_lt : ∀ i j : Fin d, i.val < j.val → (piv i).val < (piv j).val
  piv_one : ∀ i : Fin d, vec i (piv i) = 1
  piv_zero_above : ∀ i j : Fin d, i.val < j.val → vec j (piv i) = 0
  span : ∀ w : Vec n, W.mem w → ∃ c : Vec d, linComb vec c = w

/-- Linear combination of subspace elements stays in the subspace. -/
theorem linComb_mem_subspace {n : Nat} (W : Subspace n) :
    ∀ {d : Nat} (B : Fin d → Vec n), (∀ i, W.mem (B i)) → ∀ c : Vec d, W.mem (linComb B c) := by
  intro d
  induction d with
  | zero =>
    intro B _ c
    have : linComb B c = vecZero n := by funext j; rfl
    rw [this]; exact W.zero_mem
  | succ k ih =>
    intro B hB c
    have hsplit : linComb B c =
        vecAdd (vecScale (c ⟨0, Nat.zero_lt_succ k⟩) (B ⟨0, Nat.zero_lt_succ k⟩))
          (linComb (fun i : Fin k => B ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                   (fun i : Fin k => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
      funext j; rfl
    rw [hsplit]
    apply W.add_mem
    · cases F2.eq_zero_or_one (c ⟨0, Nat.zero_lt_succ k⟩) with
      | inl h0 => rw [h0, vecScale_zero]; exact W.zero_mem
      | inr h1 => rw [h1, vecScale_one]; exact hB ⟨0, Nat.zero_lt_succ k⟩
    · exact ih (fun i => B ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hB ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) _

theorem echelon_linComb_injective {n d : Nat} {W : Subspace n} (E : EchelonBasis W d)
    {c1 c2 : Vec d} (h : linComb E.vec c1 = linComb E.vec c2) : c1 = c2 := by
  have hzero : linComb E.vec (vecAdd c1 c2) = vecZero n := by
    rw [linComb_add, h, vecAdd_self]
  suffices hall : ∀ i : Fin d, vecAdd c1 c2 i = 0 by
    funext i
    exact (F2.add_eq_zero_iff (c1 i) (c2 i)).mp (hall i)
  intro i
  -- Strong induction on i.val
  have hstrong : ∀ m : Nat, (hm : m < d) → vecAdd c1 c2 ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have hcoord := congrFun hzero (E.piv ⟨m, hm⟩)
      unfold linComb vecZero at hcoord
      have hcollapse :
          f2Sum (fun k : Fin d => vecAdd c1 c2 k * E.vec k (E.piv ⟨m, hm⟩)) =
          f2Sum (fun k : Fin d => if k = ⟨m, hm⟩ then vecAdd c1 c2 k else 0) := by
        apply f2Sum_congr
        intro k
        by_cases hlt : k.val < m
        · have hne : k ≠ ⟨m, hm⟩ := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
          rw [ite_false_rw hne, ih k.val hlt k.isLt, F2.zero_mul]
        · by_cases heq : k.val = m
          · have hk : k = ⟨m, hm⟩ := Fin.ext heq
            rw [ite_true_rw hk, hk, E.piv_one ⟨m, hm⟩, F2.mul_one]
          · have hgt : m < k.val := by omega
            have hne : k ≠ ⟨m, hm⟩ := fun he => heq (congrArg Fin.val he)
            rw [ite_false_rw hne, E.piv_zero_above ⟨m, hm⟩ k hgt, F2.mul_zero]
      rw [hcollapse, f2Sum_ite_eq ⟨m, hm⟩ (vecAdd c1 c2)] at hcoord
      exact hcoord
  exact hstrong i.val i.isLt

/-- Every F_2 subspace admits an echelon basis of length `d <= n` and has cardinality `2^d`. -/
theorem subspace_exists_echelon_basis :
    ∀ {n : Nat} (W : Subspace n), ∃ d : Nat, d ≤ n ∧ Nonempty (EchelonBasis W d) := by
  intro n
  induction n with
  | zero =>
    intro W
    refine ⟨0, Nat.le_refl 0, ⟨{
      vec := fun i => Fin.elim0 i
      piv := fun i => Fin.elim0 i
      mem_W := fun i => Fin.elim0 i
      piv_lt := fun i => Fin.elim0 i
      piv_one := fun i => Fin.elim0 i
      piv_zero_above := fun i => Fin.elim0 i
      span := fun w _ => ⟨fun i => Fin.elim0 i, by funext j; exact Fin.elim0 j⟩
    }⟩⟩
  | succ k ih =>
    intro W
    let W0 : Subspace k := {
      mem := fun u => W.mem (vecCons 0 u)
      dec := fun u => W.dec (vecCons 0 u)
      zero_mem := by rw [vecCons_zero]; exact W.zero_mem
      add_mem := fun hu hv => by
        have h := W.add_mem hu hv
        rw [vecCons_add, F2.zero_add] at h
        exact h
    }
    rcases ih W0 with ⟨d, hdle, ⟨E0⟩⟩
    -- Check whether there exists v* in W with head 1
    letI : DecidablePred (fun u : Vec k => W.mem (vecCons 1 u)) := fun u => W.dec (vecCons 1 u)
    have hdec : Decidable (∃ u : Vec k, W.mem (vecCons 1 u)) := decExistsVec _
    cases hdec with
    | isFalse hnone =>
      -- Every vector in W has head 0
      refine ⟨d, Nat.le_succ_of_le hdle, ⟨{
        vec := fun i => vecCons 0 (E0.vec i)
        piv := fun i => ⟨(E0.piv i).val + 1, Nat.succ_lt_succ (E0.piv i).isLt⟩
        mem_W := fun i => E0.mem_W i
        piv_lt := fun i j hij => Nat.succ_lt_succ (E0.piv_lt i j hij)
        piv_one := fun i => E0.piv_one i
        piv_zero_above := fun i j hij => E0.piv_zero_above i j hij
        span := fun w hw => by
          have hhead : vecHead w = 0 := by
            cases F2.eq_zero_or_one (vecHead w) with
            | inl h0 => exact h0
            | inr h1 =>
              exfalso
              apply hnone
              refine ⟨vecTail w, ?_⟩
              rw [← h1, vecCons_head_tail]
              exact hw
          have hw0 : W0.mem (vecTail w) := by
            show W.mem (vecCons 0 (vecTail w))
            rw [← hhead, vecCons_head_tail]
            exact hw
          rcases E0.span (vecTail w) hw0 with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          funext ⟨j, hj⟩
          cases j with
          | zero =>
            unfold linComb
            calc
              f2Sum (fun i => c i * vecCons 0 (E0.vec i) ⟨0, Nat.zero_lt_succ k⟩)
                  = f2Sum (fun _ : Fin d => (0 : F2)) :=
                    f2Sum_congr (fun i => F2.mul_zero (c i))
              _ = 0 := f2Sum_zero d
              _ = w ⟨0, hj⟩ := hhead.symm
          | succ j' =>
            exact congrFun hc ⟨j', Nat.lt_of_succ_lt_succ hj⟩
      }⟩⟩
    | isTrue hex =>
      -- Pick a witness u* with vecCons 1 u* in W
      have hu_spec : ∃ u : Vec k, W.mem (vecCons 1 u) := hex
      let uStar : Vec k := Classical.choose hu_spec
      have huStar : W.mem (vecCons 1 uStar) := Classical.choose_spec hu_spec
      refine ⟨d + 1, Nat.succ_le_succ hdle, ⟨{
        vec := fun i => match i with
          | ⟨0, _⟩ => vecCons 1 uStar
          | ⟨m + 1, hm⟩ => vecCons 0 (E0.vec ⟨m, Nat.lt_of_succ_lt_succ hm⟩)
        piv := fun i => match i with
          | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ k⟩
          | ⟨m + 1, hm⟩ => ⟨(E0.piv ⟨m, Nat.lt_of_succ_lt_succ hm⟩).val + 1,
                            Nat.succ_lt_succ (E0.piv ⟨m, Nat.lt_of_succ_lt_succ hm⟩).isLt⟩
        mem_W := fun i => by
          cases i with
          | mk v hv =>
            cases v with
            | zero => exact huStar
            | succ v' => exact E0.mem_W ⟨v', Nat.lt_of_succ_lt_succ hv⟩
        piv_lt := fun i j hij => by
          cases i with
          | mk vi hvi =>
            cases j with
            | mk vj hvj =>
              cases vi with
              | zero =>
                cases vj with
                | zero => exact absurd hij (Nat.lt_irrefl 0)
                | succ vj' => exact Nat.zero_lt_succ _
              | succ vi' =>
                cases vj with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ vj' =>
                  exact Nat.succ_lt_succ (E0.piv_lt ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩
                    ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩ (Nat.lt_of_succ_lt_succ hij))
        piv_one := fun i => by
          cases i with
          | mk v hv =>
            cases v with
            | zero => rfl
            | succ v' => exact E0.piv_one ⟨v', Nat.lt_of_succ_lt_succ hv⟩
        piv_zero_above := fun i j hij => by
          cases i with
          | mk vi hvi =>
            cases j with
            | mk vj hvj =>
              cases vi with
              | zero =>
                cases vj with
                | zero => exact absurd hij (Nat.lt_irrefl 0)
                | succ vj' => rfl
              | succ vi' =>
                cases vj with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ vj' =>
                  exact E0.piv_zero_above ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩
                    ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩ (Nat.lt_of_succ_lt_succ hij)
        span := fun w hw => by
          cases F2.eq_zero_or_one (vecHead w) with
          | inl h0 =>
            have hw0 : W0.mem (vecTail w) := by
              show W.mem (vecCons 0 (vecTail w))
              rw [← h0, vecCons_head_tail]; exact hw
            rcases E0.span (vecTail w) hw0 with ⟨c0, hc0⟩
            refine ⟨vecCons 0 c0, ?_⟩
            funext ⟨j, hj⟩
            cases j with
            | zero =>
              simp only [linComb, f2Sum, vecCons, F2.zero_mul, F2.zero_add]
              calc
                f2Sum (fun i : Fin d => c0 i * 0) = f2Sum (fun _ : Fin d => (0 : F2)) :=
                  f2Sum_congr (fun i => F2.mul_zero (c0 i))
                _ = 0 := f2Sum_zero d
                _ = w ⟨0, hj⟩ := h0.symm
            | succ j' =>
              simp only [linComb, f2Sum, vecCons, F2.zero_mul, F2.zero_add]
              exact congrFun hc0 ⟨j', Nat.lt_of_succ_lt_succ hj⟩
          | inr h1 =>
            have hw' : W.mem (vecAdd w (vecCons 1 uStar)) := W.add_mem hw huStar
            have hhead0 : vecHead (vecAdd w (vecCons 1 uStar)) = 0 := by
              show vecHead w + 1 = 0
              rw [h1]; rfl
            have hw0 : W0.mem (vecTail (vecAdd w (vecCons 1 uStar))) := by
              show W.mem (vecCons 0 (vecTail (vecAdd w (vecCons 1 uStar))))
              rw [← hhead0, vecCons_head_tail]; exact hw'
            rcases E0.span (vecTail (vecAdd w (vecCons 1 uStar))) hw0 with ⟨c0, hc0⟩
            refine ⟨vecCons 1 c0, ?_⟩
            funext ⟨j, hj⟩
            cases j with
            | zero =>
              simp only [linComb, f2Sum, vecCons, F2.one_mul]
              have hrest : f2Sum (fun i : Fin d => c0 i * 0) = 0 := by
                calc
                  f2Sum (fun i : Fin d => c0 i * 0) = f2Sum (fun _ : Fin d => (0 : F2)) :=
                    f2Sum_congr (fun i => F2.mul_zero (c0 i))
                  _ = 0 := f2Sum_zero d
              rw [hrest, F2.add_zero]
              exact h1.symm
            | succ j' =>
              simp only [linComb, f2Sum, vecCons, F2.one_mul]
              have hc := congrFun hc0 ⟨j', Nat.lt_of_succ_lt_succ hj⟩
              dsimp only [linComb, vecTail, vecAdd, vecCons] at hc
              change uStar ⟨j', Nat.lt_of_succ_lt_succ hj⟩ +
                f2Sum (fun i : Fin d => c0 i * E0.vec i ⟨j', Nat.lt_of_succ_lt_succ hj⟩) =
                w ⟨j' + 1, hj⟩
              rw [hc]
              rw [F2.add_comm (w _), ← F2.add_assoc, F2.add_self, F2.zero_add]
      }⟩⟩

theorem cardSub_eq_pow_of_echelon {n d : Nat} {W : Subspace n} (E : EchelonBasis W d) :
    cardSub W = 2 ^ d := by
  unfold cardSub
  have hbij : (allVecs d).length = (subList W).length := by
    let g : Vec n → Vec d := fun w =>
      if hw : W.mem w then Classical.choose (E.span w hw) else vecZero d
    apply nodup_bij_length_eq (allVecs_nodup d) (subList_nodup W) (linComb E.vec) g
    · intro c _
      exact (mem_subList_iff W _).mpr (linComb_mem_subspace W E.vec E.mem_W c)
    · intro w _
      exact allVecs_mem (g w)
    · intro c _
      have hw : W.mem (linComb E.vec c) := linComb_mem_subspace W E.vec E.mem_W c
      simp only [g, dite_pos_rw hw]
      exact echelon_linComb_injective E (Classical.choose_spec (E.span (linComb E.vec c) hw))
    · intro w hw
      have hwm : W.mem w := (mem_subList_iff W w).mp hw
      simp only [g, dite_pos_rw hwm]
      exact Classical.choose_spec (E.span w hwm)
  rw [← hbij, allVecs_length]

theorem cardSub_is_pow2 {n : Nat} (W : Subspace n) :
    ∃ d : Nat, d ≤ n ∧ cardSub W = 2 ^ d := by
  rcases subspace_exists_echelon_basis W with ⟨d, hd, ⟨E⟩⟩
  exact ⟨d, hd, cardSub_eq_pow_of_echelon E⟩

/-- Exact F_2-dimension of a subspace `W : Subspace n`, defined via `Nat.log2 (cardSub W)`. -/
def dim {n : Nat} (W : Subspace n) : Nat := Nat.log2 (cardSub W)

private theorem nat_log2_pow2 (d : Nat) : Nat.log2 (2 ^ d) = d := by
  induction d with
  | zero => decide
  | succ k ih =>
    have hge : 2 ≤ 2 ^ (k + 1) := by
      have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      rw [Nat.pow_succ]; omega
    rw [Nat.log2_def]
    rw [ite_true_rw hge]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ k) (by omega)
    rw [hdiv, ih]

theorem cardSub_eq_pow_dim {n : Nat} (W : Subspace n) :
    cardSub W = 2 ^ dim W := by
  rcases cardSub_is_pow2 W with ⟨d, _, hd⟩
  unfold dim
  rw [hd, nat_log2_pow2]

theorem dim_eq_of_cardSub_eq_pow {n d : Nat} {W : Subspace n} (h : cardSub W = 2 ^ d) :
    dim W = d := by
  have h1 := cardSub_eq_pow_dim W
  rw [h] at h1
  exact (pow2_inj h1).symm

theorem dim_le {n : Nat} (W : Subspace n) : dim W ≤ n := by
  rcases cardSub_is_pow2 W with ⟨d, hdn, hd⟩
  have heq : dim W = d := dim_eq_of_cardSub_eq_pow hd
  omega

theorem dim_top (n : Nat) : dim (topSub n) = n := by
  apply dim_eq_of_cardSub_eq_pow
  unfold cardSub subList topSub
  have hfilt : (allVecs n).filter (fun _ => true) = allVecs n := by
    induction allVecs n with
    | nil => rfl
    | cons a t ih => simp [List.filter, ih]
  change ((allVecs n).filter (fun _ => true)).length = 2 ^ n
  rw [hfilt, allVecs_length]

theorem dim_bot (n : Nat) : dim (botSub n) = 0 := by
  apply dim_eq_of_cardSub_eq_pow
  have hbij : (subList (botSub n)).length = ([vecZero n] : List (Vec n)).length := by
    apply nodup_bij_length_eq (subList_nodup (botSub n))
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩)
      (fun _ => vecZero n) (fun _ => vecZero n)
    · intro _ _; exact List.Mem.head _
    · intro _ _; exact (mem_subList_iff (botSub n) _).mpr rfl
    · intro x hx; exact ((mem_subList_iff (botSub n) x).mp hx).symm
    · intro y hy; cases hy with | head => rfl | tail _ hn => cases hn
  exact hbij

theorem dim_le_of_sub {n : Nat} {U V : Subspace n} (h : ∀ v, U.mem v → V.mem v) :
    dim U ≤ dim V := by
  apply pow2_le_iff.mp
  rw [← cardSub_eq_pow_dim U, ← cardSub_eq_pow_dim V]
  exact nodup_length_le_of_subset (subList_nodup U) (fun v hv =>
    (mem_subList_iff V v).mpr (h v ((mem_subList_iff U v).mp hv)))

theorem subspace_mem_iff_of_le_and_dim_eq {n : Nat} {U V : Subspace n}
    (hsub : ∀ v, U.mem v → V.mem v) (hdim : dim U = dim V) :
    ∀ v, U.mem v ↔ V.mem v := by
  have hlen : (subList U).length = (subList V).length := by
    change cardSub U = cardSub V
    rw [cardSub_eq_pow_dim U, cardSub_eq_pow_dim V, hdim]
  have hback := nodup_subset_eq_mem_of_length_eq (subList_nodup U)
    (fun v hv => (mem_subList_iff V v).mpr (hsub v ((mem_subList_iff U v).mp hv))) hlen
  intro v
  exact ⟨hsub v, fun hv => (mem_subList_iff U v).mp (hback v ((mem_subList_iff V v).mpr hv))⟩

theorem dim_eq_zero_iff {n : Nat} (W : Subspace n) :
    dim W = 0 ↔ ∀ v, W.mem v → v = vecZero n := by
  constructor
  · intro h0 v hv
    have hsub : ∀ u, (botSub n).mem u → W.mem u := by
      intro u hu; rw [hu]; exact W.zero_mem
    have hiff := subspace_mem_iff_of_le_and_dim_eq hsub (by rw [dim_bot, h0]) v
    exact hiff.mpr hv
  · intro hall
    have h1 : dim (botSub n) ≤ dim W := dim_le_of_sub (fun u hu => by rw [hu]; exact W.zero_mem)
    have h2 : dim W ≤ dim (botSub n) := dim_le_of_sub hall
    rw [dim_bot] at h1 h2
    omega

theorem dim_eq_of_bij {m n : Nat} {U : Subspace m} {V : Subspace n}
    (f : Vec m → Vec n) (g : Vec n → Vec m)
    (hf : ∀ u, U.mem u → V.mem (f u))
    (hg : ∀ v, V.mem v → U.mem (g v))
    (hgf : ∀ u, U.mem u → g (f u) = u)
    (hfg : ∀ v, V.mem v → f (g v) = v) :
    dim U = dim V := by
  have hcard : cardSub U = cardSub V := by
    unfold cardSub
    exact nodup_bij_length_eq (subList_nodup U) (subList_nodup V) f g
      (fun u hu => (mem_subList_iff V _).mpr (hf u ((mem_subList_iff U u).mp hu)))
      (fun v hv => (mem_subList_iff U _).mpr (hg v ((mem_subList_iff V v).mp hv)))
      (fun u hu => hgf u ((mem_subList_iff U u).mp hu))
      (fun v hv => hfg v ((mem_subList_iff V v).mp hv))
  rw [cardSub_eq_pow_dim U, cardSub_eq_pow_dim V] at hcard
  exact pow2_inj hcard

-- Linear Maps, Kernel, Image, and Universal Rank-Nullity / Exact-Sequence Law
structure LinMap (m n : Nat) where
  fn : Vec m → Vec n
  map_zero : fn (vecZero m) = vecZero n
  map_add : ∀ u v, fn (vecAdd u v) = vecAdd (fn u) (fn v)

def kerSub {m n : Nat} (f : LinMap m n) : Subspace m where
  mem := fun u => f.fn u = vecZero n
  dec := fun u => decEqVec n (f.fn u) (vecZero n)
  zero_mem := f.map_zero
  add_mem := fun hu hv => by rw [f.map_add, hu, hv, vecZero_add]

def imSub {m n : Nat} (f : LinMap m n) : Subspace n where
  mem := fun y => ∃ x : Vec m, f.fn x = y
  dec := fun y => @decExistsVec m (fun x => f.fn x = y) (fun x => decEqVec n (f.fn x) y)
  zero_mem := ⟨vecZero m, f.map_zero⟩
  add_mem := fun ⟨x1, hx1⟩ ⟨x2, hx2⟩ => ⟨vecAdd x1 x2, by rw [f.map_add, hx1, hx2]⟩

def subKer {m n : Nat} (W : Subspace m) (f : LinMap m n) : Subspace m :=
  interSub W (kerSub f)

def subIm {m n : Nat} (W : Subspace m) (f : LinMap m n) : Subspace n where
  mem := fun y => ∃ x : Vec m, W.mem x ∧ f.fn x = y
  dec := fun y =>
    @decExistsVec m (fun x => W.mem x ∧ f.fn x = y)
      (fun x => @instDecidableAnd _ _ (W.dec x) (decEqVec n (f.fn x) y))
  zero_mem := ⟨vecZero m, W.zero_mem, f.map_zero⟩
  add_mem := fun ⟨x1, hw1, hx1⟩ ⟨x2, hw2, hx2⟩ =>
    ⟨vecAdd x1 x2, W.add_mem hw1 hw2, by rw [f.map_add, hx1, hx2]⟩

def rank {m n : Nat} (f : LinMap m n) : Nat := dim (imSub f)
def nullity {m n : Nat} (f : LinMap m n) : Nat := dim (kerSub f)

-- Product list cardinality helper
private def listProd {α β : Type} (l1 : List α) (l2 : List β) : List (α × β) :=
  l1.flatMap (fun a => l2.map (fun b => (a, b)))

private theorem mem_listProd_iff {α β : Type} {l1 : List α} {l2 : List β} {p : α × β} :
    p ∈ listProd l1 l2 ↔ p.1 ∈ l1 ∧ p.2 ∈ l2 := by
  unfold listProd
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    rcases List.mem_map.mp hb with ⟨b, hb2, hpeq⟩
    rw [← hpeq]; exact ⟨ha, hb2⟩
  · intro ⟨h1, h2⟩
    exact ⟨p.1, h1, List.mem_map.mpr ⟨p.2, h2, rfl⟩⟩

private theorem listProd_length {α β : Type} (l1 : List α) (l2 : List β) :
    (listProd l1 l2).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp [listProd]
  | cons a t ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map]
    change l2.length + (listProd t l2).length = (t.length + 1) * l2.length
    rw [ih, Nat.succ_mul]
    omega

private theorem listProd_nodup {α β : Type} {l1 : List α} {l2 : List β}
    (h1 : l1.Nodup) (h2 : l2.Nodup) : (listProd l1 l2).Nodup := by
  induction l1 with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, ht⟩
    simp only [listProd, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih ht, ?_⟩
    · exact nodup_map_of_inj (fun _ _ hb => (Prod.mk.inj hb).2) h2
    · intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      have hy' : (a, b) ∈ listProd t l2 := heq ▸ hy
      exact ha (mem_listProd_iff.mp hy').1

/-- Universal Rank-Nullity on any subspace `W`: `dim W = dim (f(W)) + dim (W cap ker f)`. -/
theorem subspace_rank_nullity {m n : Nat} (W : Subspace m) (f : LinMap m n) :
    dim W = dim (subIm W f) + dim (subKer W f) := by
  have hcard : cardSub W = cardSub (subIm W f) * cardSub (subKer W f) := by
    unfold cardSub
    rw [← listProd_length]
    letI : DecidablePred (fun y : Vec n => ∃ x : Vec m, W.mem x ∧ f.fn x = y) := (subIm W f).dec
    let sec : Vec n → Vec m := fun y =>
      if hy : ∃ x : Vec m, W.mem x ∧ f.fn x = y then Classical.choose hy else vecZero m
    have hsec_W : ∀ y, (subIm W f).mem y → W.mem (sec y) := by
      intro y hy
      have hy' : ∃ x : Vec m, W.mem x ∧ f.fn x = y := hy
      dsimp only [sec]; rw [dite_pos_rw hy']; exact (Classical.choose_spec hy').1
    have hsec_f : ∀ y, (subIm W f).mem y → f.fn (sec y) = y := by
      intro y hy
      have hy' : ∃ x : Vec m, W.mem x ∧ f.fn x = y := hy
      dsimp only [sec]; rw [dite_pos_rw hy']; exact (Classical.choose_spec hy').2
    let fwd : Vec m → Vec n × Vec m := fun x => (f.fn x, vecAdd x (sec (f.fn x)))
    let bwd : Vec n × Vec m → Vec m := fun p => vecAdd (sec p.1) p.2
    apply nodup_bij_length_eq (subList_nodup W)
      (listProd_nodup (subList_nodup (subIm W f)) (subList_nodup (subKer W f))) fwd bwd
    · intro x hx
      have hxw : W.mem x := (mem_subList_iff W x).mp hx
      have him : (subIm W f).mem (f.fn x) := ⟨x, hxw, rfl⟩
      rw [mem_listProd_iff]
      refine ⟨(mem_subList_iff (subIm W f) _).mpr him,
              (mem_subList_iff (subKer W f) _).mpr ⟨W.add_mem hxw (hsec_W _ him), ?_⟩⟩
      change f.fn (vecAdd x (sec (f.fn x))) = vecZero n
      rw [f.map_add, hsec_f _ him, vecAdd_self]
    · intro p hp
      rcases mem_listProd_iff.mp hp with ⟨hp1, hp2⟩
      have h1 : (subIm W f).mem p.1 := (mem_subList_iff _ _).mp hp1
      have h2 : (subKer W f).mem p.2 := (mem_subList_iff _ _).mp hp2
      exact (mem_subList_iff W _).mpr (W.add_mem (hsec_W p.1 h1) h2.1)
    · intro x _
      show vecAdd (sec (f.fn x)) (vecAdd x (sec (f.fn x))) = x
      rw [vecAdd_comm x, vecAdd_cancel_left]
    · intro p hp
      rcases mem_listProd_iff.mp hp with ⟨hp1, hp2⟩
      have h1 : (subIm W f).mem p.1 := (mem_subList_iff _ _).mp hp1
      have h2 : (subKer W f).mem p.2 := (mem_subList_iff _ _).mp hp2
      have hfp : f.fn (vecAdd (sec p.1) p.2) = p.1 := by
        rw [f.map_add, hsec_f p.1 h1, h2.2, vecAdd_zero]
      apply Prod.ext
      · exact hfp
      · show vecAdd (vecAdd (sec p.1) p.2) (sec (f.fn (vecAdd (sec p.1) p.2))) = p.2
        rw [hfp, vecAdd_comm (sec p.1) p.2, vecAdd_cancel_right]
  rw [cardSub_eq_pow_dim W, cardSub_eq_pow_dim (subIm W f), cardSub_eq_pow_dim (subKer W f),
      ← Nat.pow_add] at hcard
  exact pow2_inj hcard

/-- Universal Rank-Nullity Theorem over F_2: `rank f + nullity f = m`. -/
theorem rank_nullity_f2 {m n : Nat} (f : LinMap m n) :
    rank f + nullity f = m := by
  have h := subspace_rank_nullity (topSub m) f
  rw [dim_top] at h
  have him : dim (subIm (topSub m) f) = rank f := by
    apply dim_eq_of_bij id id
    · rintro y ⟨x, _, hx⟩; exact ⟨x, hx⟩
    · rintro y ⟨x, hx⟩; exact ⟨x, trivial, hx⟩
    · intro _ _; rfl
    · intro _ _; rfl
  have hker : dim (subKer (topSub m) f) = nullity f := by
    apply dim_eq_of_bij id id
    · intro x hx; exact hx.2
    · intro x hx; exact ⟨trivial, hx⟩
    · intro _ _; rfl
    · intro _ _; rfl
  rw [him, hker] at h
  exact h.symm

-- Orthogonal Complement over F_2
def perpSub {n : Nat} (W : Subspace n) : Subspace n where
  mem := fun v => ∀ w : Vec n, W.mem w → dot w v = 0
  dec := fun v =>
    @decForallVec n (fun w => W.mem w → dot w v = 0)
      (fun w => @decImp _ _ (W.dec w) inferInstance)
  zero_mem := fun w _ => dot_zero_right w
  add_mem := fun hu hv w hw => by rw [dot_add_right, hu w hw, hv w hw, F2.zero_add]

/-- Back-substitution using an echelon basis constructs a vector with prescribed dot products. -/
private theorem echelon_dual_surjective {n d : Nat} {W : Subspace n} (E : EchelonBasis W d)
    (y : Vec d) : ∃ x : Vec n, ∀ i : Fin d, dot (E.vec i) x = y i := by
  -- Construct x recursively from i = d - 1 down to 0, supported only on pivot coordinates.
  have aux : ∀ r : Nat, r ≤ d →
      ∃ x : Vec n,
        (∀ j : Fin n, (∀ k : Fin d, d - r ≤ k.val → j ≠ E.piv k) → x j = 0) ∧
        (∀ k : Fin d, d - r ≤ k.val → dot (E.vec k) x = y k) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨vecZero n, fun _ _ => rfl, fun k hk => by omega⟩
    | succ r' ih =>
      intro hr
      rcases ih (Nat.le_of_succ_le hr) with ⟨x0, hx0_supp, hx0_dot⟩
      let idx : Nat := d - (r' + 1)
      have hidx : idx < d := by omega
      let k0 : Fin d := ⟨idx, hidx⟩
      let delta : F2 := y k0 + dot (E.vec k0) x0
      let x1 : Vec n := vecAdd x0 (vecScale delta (vecUnit (E.piv k0)))
      refine ⟨x1, ?_, ?_⟩
      · intro j hj
        have hne0 : j ≠ E.piv k0 := hj k0 (Nat.le_refl idx)
        have hsupp0 : x0 j = 0 := hx0_supp j (fun k hk => hj k (by omega))
        show x0 j + delta * (if j = E.piv k0 then 1 else 0) = 0
        rw [hsupp0, ite_false_rw hne0, F2.mul_zero, F2.zero_add]
      · intro k hk
        show dot (E.vec k) (vecAdd x0 (vecScale delta (vecUnit (E.piv k0)))) = y k
        rw [dot_add_right, dot_scale_right, dot_unit_right]
        by_cases heq : k.val = idx
        · have hk0 : k = k0 := Fin.ext heq
          rw [hk0, E.piv_one k0, F2.mul_one]
          show dot (E.vec k0) x0 + (y k0 + dot (E.vec k0) x0) = y k0
          rw [F2.add_comm (y k0), ← F2.add_assoc, F2.add_self, F2.zero_add]
        · have hgt : idx < k.val := by omega
          have hge : d - r' ≤ k.val := by omega
          rw [E.piv_zero_above k0 k hgt, F2.mul_zero, F2.add_zero]
          exact hx0_dot k hge
  rcases aux d (Nat.le_refl d) with ⟨x, _, hdot⟩
  exact ⟨x, fun i => hdot i (by omega)⟩

/-- Universal Orthogonal Complement Dimension Law over F_2: `dim W + dim W^perp = n`. -/
theorem dim_add_dim_perp {n : Nat} (W : Subspace n) :
    dim W + dim (perpSub W) = n := by
  rcases subspace_exists_echelon_basis W with ⟨d, _, ⟨E⟩⟩
  have hdimW : dim W = d := dim_eq_of_cardSub_eq_pow (cardSub_eq_pow_of_echelon E)
  let Phi : LinMap n d := {
    fn := fun x i => dot (E.vec i) x
    map_zero := by funext i; exact dot_zero_right (E.vec i)
    map_add := fun u v => by funext i; exact dot_add_right (E.vec i) u v
  }
  have hrn := rank_nullity_f2 Phi
  have hrank : rank Phi = d := by
    have htop : dim (imSub Phi) = dim (topSub d) := by
      apply dim_eq_of_bij id id
      · intro _ _; trivial
      · intro y _
        rcases echelon_dual_surjective E y with ⟨x, hx⟩
        exact ⟨x, funext hx⟩
      · intro _ _; rfl
      · intro _ _; rfl
    rw [dim_top] at htop
    exact htop
  have hnull : nullity Phi = dim (perpSub W) := by
    apply dim_eq_of_bij id id
    · intro x hx w hw
      rcases E.span w hw with ⟨c, rfl⟩
      unfold dot linComb
      calc
        f2Sum (fun j => f2Sum (fun i => c i * E.vec i j) * x j)
            = f2Sum (fun j => f2Sum (fun i => (c i * E.vec i j) * x j)) :=
              f2Sum_congr (fun j => (f2Sum_scale_right _ _).symm)
        _ = f2Sum (fun i => f2Sum (fun j => (c i * E.vec i j) * x j)) := f2Sum_swap _
        _ = f2Sum (fun i => f2Sum (fun j => c i * (E.vec i j * x j))) :=
              f2Sum_congr (fun i => f2Sum_congr (fun j => F2.mul_assoc _ _ _))
        _ = f2Sum (fun i => c i * dot (E.vec i) x) :=
              f2Sum_congr (fun i => f2Sum_scale _ _)
        _ = f2Sum (fun _ : Fin d => (0 : F2)) := by
              apply f2Sum_congr; intro i
              have hi : dot (E.vec i) x = 0 := congrFun hx i
              rw [hi, F2.mul_zero]
        _ = 0 := f2Sum_zero d
    · intro x hx
      funext i
      exact hx (E.vec i) (E.mem_W i)
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hdimW, ← hrank, ← hnull]
  exact hrn

/-- Double Orthogonal Complement Involution: `(W^perp)^perp = W`. -/
theorem perp_perp_mem_iff {n : Nat} (W : Subspace n) (v : Vec n) :
    (perpSub (perpSub W)).mem v ↔ W.mem v := by
  have hsub : ∀ u, W.mem u → (perpSub (perpSub W)).mem u := by
    intro u hu w hw
    rw [dot_comm]; exact hw u hu
  have hdim : dim W = dim (perpSub (perpSub W)) := by
    have h1 := dim_add_dim_perp W
    have h2 := dim_add_dim_perp (perpSub W)
    omega
  exact (subspace_mem_iff_of_le_and_dim_eq hsub hdim v).symm

-- ============================================================================
-- Section 4: Pillar A1 — Universal Alternating F2 Even-Rank & Darboux Theorem
-- ============================================================================

/-- An `n x n` matrix over F_2 is alternating iff it is symmetric with zero diagonal. -/
def IsAlternating {n : Nat} (G : Mat n n) : Prop :=
  (∀ i : Fin n, G i i = 0) ∧ (∀ i j : Fin n, G i j = G j i)

def matLin {m n : Nat} (A : Mat m n) : LinMap n m where
  fn := matMulVec A
  map_zero := matMulVec_zero A
  map_add := matMulVec_add A

def matRank {m n : Nat} (A : Mat m n) : Nat := rank (matLin A)
def matNullity {m n : Nat} (A : Mat m n) : Nat := nullity (matLin A)

theorem matRank_add_nullity {m n : Nat} (A : Mat m n) :
    matRank A + matNullity A = n :=
  rank_nullity_f2 (matLin A)

/-- For any alternating F_2 matrix `G` and any vector `v`, the quadratic form `v^T G v = 0`. -/
theorem alternating_quad_zero {n : Nat} {G : Mat n n} (hG : IsAlternating G) (v : Vec n) :
    dot v (matMulVec G v) = 0 := by
  -- Induction on n
  induction n with
  | zero => rfl
  | succ k ih =>
    let G' : Mat k k := fun i j => G ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
                                     ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hG' : IsAlternating G' :=
      ⟨fun i => hG.1 _, fun i j => hG.2 _ _⟩
    let v0 : F2 := v ⟨0, Nat.zero_lt_succ k⟩
    let vt : Vec k := vecTail v
    let r0 : Vec k := fun j => G ⟨0, Nat.zero_lt_succ k⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have h0diag : G ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ = 0 := hG.1 _
    have htail :
        f2Sum (fun i : Fin k =>
          v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ *
            (G ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ k⟩ * v ⟨0, Nat.zero_lt_succ k⟩ +
             f2Sum (fun j : Fin k =>
               G ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
                 v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)))
        = f2Sum (fun i : Fin k => vt i * (r0 i * v0)) + dot vt (matMulVec G' vt) := by
      unfold dot matMulVec
      rw [← f2Sum_add]
      apply f2Sum_congr
      intro i
      rw [F2.left_distrib, hG.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ k⟩]
      rfl
    have hterm1 : v0 * f2Sum (fun j : Fin k => r0 j * vt j) =
                  f2Sum (fun j : Fin k => vt j * (r0 j * v0)) := by
      rw [← f2Sum_scale]
      apply f2Sum_congr
      intro j
      rw [F2.mul_comm (vt j), F2.mul_comm (r0 j) v0, F2.mul_assoc]
    simp only [dot, matMulVec, f2Sum]
    rw [h0diag, F2.zero_mul, F2.zero_add, htail, ih hG' vt, F2.add_zero]
    change v0 * f2Sum (fun j : Fin k => r0 j * vt j) +
           f2Sum (fun i : Fin k => vt i * (r0 i * v0)) = 0
    rw [hterm1, F2.add_self]

theorem symmetric_bilinear_comm {n : Nat} {G : Mat n n} (hsym : ∀ i j, G i j = G j i)
    (u v : Vec n) : dot u (matMulVec G v) = dot v (matMulVec G u) := by
  have ht : matTranspose G = G := by funext i j; exact hsym j i
  rw [dot_matMulVec_transpose, ht, dot_comm]

/-- The G-radical of a subspace `W`: vectors in `W` orthogonal to all of `W` under `G`. -/
def radSub {n : Nat} (G : Mat n n) (W : Subspace n) : Subspace n where
  mem := fun v => W.mem v ∧ ∀ u : Vec n, W.mem u → dot v (matMulVec G u) = 0
  dec := fun v =>
    @instDecidableAnd _ _ (W.dec v)
      (@decForallVec n (fun u => W.mem u → dot v (matMulVec G u) = 0)
        (fun u => @decImp _ _ (W.dec u) inferInstance))
  zero_mem := ⟨W.zero_mem, fun u _ => dot_zero_left _⟩
  add_mem := fun ⟨hw1, hr1⟩ ⟨hw2, hr2⟩ =>
    ⟨W.add_mem hw1 hw2, fun u hu => by rw [dot_add_left, hr1 u hu, hr2 u hu, F2.zero_add]⟩

/-- Constructive Darboux symplectic pairs inside a subspace `W` for an alternating form `G`. -/
structure SymplecticPairs {n : Nat} (G : Mat n n) (W : Subspace n) (r : Nat) where
  p : Fin r → Vec n
  q : Fin r → Vec n
  p_mem : ∀ i, W.mem (p i)
  q_mem : ∀ i, W.mem (q i)
  pp_zero : ∀ i j, dot (p i) (matMulVec G (p j)) = 0
  qq_zero : ∀ i j, dot (q i) (matMulVec G (q j)) = 0
  pq_delta : ∀ i j, dot (p i) (matMulVec G (q j)) = if i = j then 1 else 0

/-- Universal Darboux Symplectic Decomposition over F_2 (all `n`, all alternating `G`, all `W`). -/
theorem alternating_darboux_symplectic_decomposition {n : Nat} {G : Mat n n}
    (hG : IsAlternating G) :
    ∀ (W : Subspace n), ∃ r : Nat,
      dim W = 2 * r + dim (radSub G W) ∧ Nonempty (SymplecticPairs G W r) := by
  -- Strong induction on `dim W`
  suffices aux : ∀ d : Nat, ∀ (W : Subspace n), dim W = d →
      ∃ r : Nat, dim W = 2 * r + dim (radSub G W) ∧ Nonempty (SymplecticPairs G W r) by
    intro W; exact aux (dim W) W rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro W hdimW
    -- Decide whether there exist u, v in W with dot u (G v) = 1
    letI : DecidablePred (fun u : Vec n =>
        W.mem u ∧ ∃ v : Vec n, W.mem v ∧ dot u (matMulVec G v) = 1) :=
      fun u => @instDecidableAnd _ _ (W.dec u)
        (@decExistsVec n (fun v => W.mem v ∧ dot u (matMulVec G v) = 1)
          (fun v => @instDecidableAnd _ _ (W.dec v) inferInstance))
    have hdec := decExistsVec (fun u : Vec n =>
      W.mem u ∧ ∃ v : Vec n, W.mem v ∧ dot u (matMulVec G v) = 1)
    cases hdec with
    | isFalse hnone =>
      -- Every pair in W has bilinear value 0, so radSub G W = W and r = 0!
      have hrad : dim (radSub G W) = dim W := by
        apply dim_eq_of_bij id id
        · intro v hv; exact hv.1
        · intro v hv
          refine ⟨hv, fun u hu => ?_⟩
          cases F2.eq_zero_or_one (dot v (matMulVec G u)) with
          | inl h0 => exact h0
          | inr h1 => exact absurd ⟨v, hv, u, hu, h1⟩ hnone
        · intro _ _; rfl
        · intro _ _; rfl
      refine ⟨0, by omega, ⟨{
        p := fun i => Fin.elim0 i
        q := fun i => Fin.elim0 i
        p_mem := fun i => Fin.elim0 i
        q_mem := fun i => Fin.elim0 i
        pp_zero := fun i => Fin.elim0 i
        qq_zero := fun i => Fin.elim0 i
        pq_delta := fun i => Fin.elim0 i
      }⟩⟩
    | isTrue hex =>
      let p0 : Vec n := Classical.choose hex
      have hp0_spec := Classical.choose_spec hex
      have hp0 : W.mem p0 := hp0_spec.1
      let q0 : Vec n := Classical.choose hp0_spec.2
      have hq0_spec := Classical.choose_spec hp0_spec.2
      have hq0 : W.mem q0 := hq0_spec.1
      have hpq : dot p0 (matMulVec G q0) = 1 := hq0_spec.2
      have hqp : dot q0 (matMulVec G p0) = 1 := by
        rw [symmetric_bilinear_comm hG.2]; exact hpq
      have hpp : dot p0 (matMulVec G p0) = 0 := alternating_quad_zero hG p0
      have hqq : dot q0 (matMulVec G q0) = 0 := alternating_quad_zero hG q0
      -- Define symplectic orthogonal complement W' inside W
      let W' : Subspace n := {
        mem := fun u => W.mem u ∧ dot p0 (matMulVec G u) = 0 ∧ dot q0 (matMulVec G u) = 0
        dec := fun u => @instDecidableAnd _ _ (W.dec u)
          (@instDecidableAnd _ _ inferInstance inferInstance)
        zero_mem := ⟨W.zero_mem, by rw [matMulVec_zero, dot_zero_right],
                                 by rw [matMulVec_zero, dot_zero_right]⟩
        add_mem := fun ⟨hw1, hp1, hq1⟩ ⟨hw2, hp2, hq2⟩ =>
          ⟨W.add_mem hw1 hw2,
           by rw [matMulVec_add, dot_add_right, hp1, hp2, F2.zero_add],
           by rw [matMulVec_add, dot_add_right, hq1, hq2, F2.zero_add]⟩
      }
      -- Symplectic projection pi(u) = u + <q0, G u> p0 + <p0, G u> q0
      let pi : Vec n → Vec n := fun u =>
        vecAdd u (vecAdd (vecScale (dot q0 (matMulVec G u)) p0)
                         (vecScale (dot p0 (matMulVec G u)) q0))
      have hpi_mem : ∀ u, W.mem u → W'.mem (pi u) := by
        intro u hu
        have h1 : W.mem (vecScale (dot q0 (matMulVec G u)) p0) := by
          cases F2.eq_zero_or_one (dot q0 (matMulVec G u)) with
          | inl h0 => rw [h0, vecScale_zero]; exact W.zero_mem
          | inr h1 => rw [h1, vecScale_one]; exact hp0
        have h2 : W.mem (vecScale (dot p0 (matMulVec G u)) q0) := by
          cases F2.eq_zero_or_one (dot p0 (matMulVec G u)) with
          | inl h0 => rw [h0, vecScale_zero]; exact W.zero_mem
          | inr h1 => rw [h1, vecScale_one]; exact hq0
        refine ⟨W.add_mem hu (W.add_mem h1 h2), ?_, ?_⟩
        · simp only [pi, matMulVec_add, matMulVec_scale, dot_add_right, dot_scale_right,
                     hpp, hpq, F2.mul_zero, F2.mul_one, F2.zero_add, F2.add_self]
        · simp only [pi, matMulVec_add, matMulVec_scale, dot_add_right, dot_scale_right,
                     hqp, hqq, F2.mul_zero, F2.mul_one, F2.add_zero, F2.add_self]
      -- Bijection W <-> W' x F_2^2 gives cardSub W = 4 * cardSub W', hence dim W = dim W' + 2!
      have hcard_step : cardSub W = cardSub W' * 4 := by
        unfold cardSub
        have h4 : (allVecs 2).length = 4 := allVecs_length 2
        rw [← h4, ← listProd_length]
        let fwd : Vec n → Vec n × Vec 2 := fun u =>
          (pi u, vecCons (dot q0 (matMulVec G u)) (vecCons (dot p0 (matMulVec G u)) (vecZero 0)))
        let bwd : Vec n × Vec 2 → Vec n := fun x =>
          vecAdd x.1 (vecAdd (vecScale (x.2 ⟨0, by omega⟩) p0) (vecScale (x.2 ⟨1, by omega⟩) q0))
        apply nodup_bij_length_eq (subList_nodup W)
          (listProd_nodup (subList_nodup W') (allVecs_nodup 2)) fwd bwd
        · intro u hu
          rw [mem_listProd_iff]
          exact ⟨(mem_subList_iff W' _).mpr (hpi_mem u ((mem_subList_iff W u).mp hu)),
                 allVecs_mem _⟩
        · intro x hx
          rcases mem_listProd_iff.mp hx with ⟨hx1, _⟩
          have hw' := (mem_subList_iff W' x.1).mp hx1
          have h1 : W.mem (vecScale (x.2 ⟨0, by omega⟩) p0) := by
            cases F2.eq_zero_or_one (x.2 ⟨0, by omega⟩) with
            | inl h0 => rw [h0, vecScale_zero]; exact W.zero_mem
            | inr h1 => rw [h1, vecScale_one]; exact hp0
          have h2 : W.mem (vecScale (x.2 ⟨1, by omega⟩) q0) := by
            cases F2.eq_zero_or_one (x.2 ⟨1, by omega⟩) with
            | inl h0 => rw [h0, vecScale_zero]; exact W.zero_mem
            | inr h1 => rw [h1, vecScale_one]; exact hq0
          exact (mem_subList_iff W _).mpr (W.add_mem hw'.1 (W.add_mem h1 h2))
        · intro u _
          show vecAdd (vecAdd u (vecAdd (vecScale (dot q0 (matMulVec G u)) p0)
                                        (vecScale (dot p0 (matMulVec G u)) q0)))
                      (vecAdd (vecScale (dot q0 (matMulVec G u)) p0)
                              (vecScale (dot p0 (matMulVec G u)) q0)) = u
          exact vecAdd_cancel_right _ _
        · intro x hx
          rcases mem_listProd_iff.mp hx with ⟨hx1, _⟩
          have hw' := (mem_subList_iff W' x.1).mp hx1
          have hq_bwd : dot q0 (matMulVec G (bwd x)) = x.2 ⟨0, by omega⟩ := by
            simp only [bwd, matMulVec_add, matMulVec_scale, dot_add_right, dot_scale_right,
                       hw'.2.2, hqp, hqq, F2.zero_add, F2.mul_one, F2.mul_zero, F2.add_zero]
          have hp_bwd : dot p0 (matMulVec G (bwd x)) = x.2 ⟨1, by omega⟩ := by
            simp only [bwd, matMulVec_add, matMulVec_scale, dot_add_right, dot_scale_right,
                       hw'.2.1, hpp, hpq, F2.zero_add, F2.mul_one, F2.mul_zero]
          apply Prod.ext
          · show vecAdd (bwd x)
              (vecAdd (vecScale (dot q0 (matMulVec G (bwd x))) p0)
                      (vecScale (dot p0 (matMulVec G (bwd x))) q0)) = x.1
            rw [hq_bwd, hp_bwd]
            exact vecAdd_cancel_right x.1 _
          · funext ⟨j, hj⟩
            dsimp only [fwd]
            rw [hq_bwd, hp_bwd]
            cases j with
            | zero => rfl
            | succ j' =>
              cases j' with
              | zero => rfl
              | succ j'' => omega
      have hdim_step : dim W = dim W' + 2 := by
        rw [cardSub_eq_pow_dim W, cardSub_eq_pow_dim W'] at hcard_step
        have h4 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h4, ← Nat.pow_add] at hcard_step
        exact pow2_inj hcard_step
      -- Radical is preserved: radSub G W' = radSub G W!
      have hrad_eq : dim (radSub G W') = dim (radSub G W) := by
        apply dim_eq_of_bij id id
        · intro w ⟨hw', hrad'⟩
          refine ⟨hw'.1, fun u hu => ?_⟩
          have hu_decomp : u = vecAdd (pi u)
              (vecAdd (vecScale (dot q0 (matMulVec G u)) p0)
                      (vecScale (dot p0 (matMulVec G u)) q0)) :=
            (vecAdd_cancel_right u _).symm
          have hGu : matMulVec G u =
              vecAdd (matMulVec G (pi u))
                (vecAdd (vecScale (dot q0 (matMulVec G u)) (matMulVec G p0))
                        (vecScale (dot p0 (matMulVec G u)) (matMulVec G q0))) := by
            conv => lhs; rw [hu_decomp]
            rw [matMulVec_add G (pi u), matMulVec_add G (vecScale (dot q0 (matMulVec G u)) p0),
                matMulVec_scale, matMulVec_scale]
          change dot w (matMulVec G u) = 0
          rw [hGu, dot_add_right, dot_add_right, dot_scale_right, dot_scale_right]
          have hwp : dot w (matMulVec G p0) = 0 := by
            rw [symmetric_bilinear_comm hG.2]; exact hw'.2.1
          have hwq : dot w (matMulVec G q0) = 0 := by
            rw [symmetric_bilinear_comm hG.2]; exact hw'.2.2
          rw [hrad' (pi u) (hpi_mem u hu), hwp, hwq, F2.mul_zero, F2.mul_zero, F2.zero_add, F2.zero_add]
        · intro w ⟨hw, hrad⟩
          have hwp : dot p0 (matMulVec G w) = 0 := by
            rw [symmetric_bilinear_comm hG.2]; exact hrad p0 hp0
          have hwq : dot q0 (matMulVec G w) = 0 := by
            rw [symmetric_bilinear_comm hG.2]; exact hrad q0 hq0
          exact ⟨⟨hw, hwp, hwq⟩, fun u hu' => hrad u hu'.1⟩
        · intro _ _; rfl
        · intro _ _; rfl
      -- Apply strong induction hypothesis to W' (dim W' = d - 2 < d)!
      rcases ih (dim W') (by omega) W' rfl with ⟨r', hr', ⟨S'⟩⟩
      refine ⟨r' + 1, by omega, ⟨{
        p := fun i => match i with
          | ⟨0, _⟩ => p0
          | ⟨k + 1, hk⟩ => S'.p ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        q := fun i => match i with
          | ⟨0, _⟩ => q0
          | ⟨k + 1, hk⟩ => S'.q ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        p_mem := fun i => by
          cases i with
          | mk v hv =>
            cases v with
            | zero => exact hp0
            | succ v' => exact (S'.p_mem ⟨v', Nat.lt_of_succ_lt_succ hv⟩).1
        q_mem := fun i => by
          cases i with
          | mk v hv =>
            cases v with
            | zero => exact hq0
            | succ v' => exact (S'.q_mem ⟨v', Nat.lt_of_succ_lt_succ hv⟩).1
        pp_zero := fun i j => by
          cases i with
          | mk vi hvi =>
            cases j with
            | mk vj hvj =>
              cases vi with
              | zero =>
                cases vj with
                | zero => exact hpp
                | succ vj' => exact (S'.p_mem ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩).2.1
              | succ vi' =>
                cases vj with
                | zero =>
                  rw [symmetric_bilinear_comm hG.2]
                  exact (S'.p_mem ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩).2.1
                | succ vj' =>
                  exact S'.pp_zero ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩
                                   ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩
        qq_zero := fun i j => by
          cases i with
          | mk vi hvi =>
            cases j with
            | mk vj hvj =>
              cases vi with
              | zero =>
                cases vj with
                | zero => exact hqq
                | succ vj' => exact (S'.q_mem ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩).2.2
              | succ vi' =>
                cases vj with
                | zero =>
                  rw [symmetric_bilinear_comm hG.2]
                  exact (S'.q_mem ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩).2.2
                | succ vj' =>
                  exact S'.qq_zero ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩
                                   ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩
        pq_delta := fun i j => by
          cases i with
          | mk vi hvi =>
            cases j with
            | mk vj hvj =>
              cases vi with
              | zero =>
                cases vj with
                | zero =>
                  have heq : (⟨0, hvi⟩ : Fin (r' + 1)) = ⟨0, hvj⟩ := rfl
                  rw [ite_true_rw heq]; exact hpq
                | succ vj' =>
                  have hne : (⟨0, hvi⟩ : Fin (r' + 1)) ≠ ⟨vj' + 1, hvj⟩ := by
                    intro h; exact Nat.succ_ne_zero vj' (congrArg Fin.val h).symm
                  rw [ite_false_rw hne]
                  exact (S'.q_mem ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩).2.1
              | succ vi' =>
                cases vj with
                | zero =>
                  have hne : (⟨vi' + 1, hvi⟩ : Fin (r' + 1)) ≠ ⟨0, hvj⟩ := by
                    intro h; exact Nat.succ_ne_zero vi' (congrArg Fin.val h)
                  rw [ite_false_rw hne]
                  rw [symmetric_bilinear_comm hG.2]
                  exact (S'.p_mem ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩).2.2
                | succ vj' =>
                  have h := S'.pq_delta ⟨vi', Nat.lt_of_succ_lt_succ hvi⟩
                                        ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩
                  by_cases he : vi' = vj'
                  · have h1 : (⟨vi' + 1, hvi⟩ : Fin (r' + 1)) = ⟨vj' + 1, hvj⟩ :=
                      Fin.ext (congrArg Nat.succ he)
                    have h2 : (⟨vi', Nat.lt_of_succ_lt_succ hvi⟩ : Fin r') =
                              ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩ := Fin.ext he
                    rw [ite_true_rw h2] at h
                    dsimp only
                    rw [ite_true_rw h1]
                    exact h
                  · have h1 : (⟨vi' + 1, hvi⟩ : Fin (r' + 1)) ≠ ⟨vj' + 1, hvj⟩ :=
                      fun heq => he (Nat.succ.inj (congrArg Fin.val heq))
                    have h2 : (⟨vi', Nat.lt_of_succ_lt_succ hvi⟩ : Fin r') ≠
                              ⟨vj', Nat.lt_of_succ_lt_succ hvj⟩ :=
                      fun heq => he (congrArg Fin.val heq)
                    rw [ite_false_rw h2] at h
                    dsimp only
                    rw [ite_false_rw h1]
                    exact h
      }⟩⟩

/-- Radical of `topSub n` under symmetric `G` equals `ker (matLin G)`. -/
theorem radSub_top_dim_eq_nullity {n : Nat} {G : Mat n n} (hsym : ∀ i j, G i j = G j i) :
    dim (radSub G (topSub n)) = matNullity G := by
  apply dim_eq_of_bij id id
  · intro v ⟨_, hrad⟩
    funext i
    have hi := hrad (vecUnit i) trivial
    rw [symmetric_bilinear_comm hsym, dot_unit_left] at hi
    exact hi
  · intro v hker
    change matMulVec G v = vecZero n at hker
    refine ⟨trivial, fun u _ => ?_⟩
    dsimp only [id]
    rw [symmetric_bilinear_comm hsym, hker, dot_zero_right]
  · intro _ _; rfl
  · intro _ _; rfl

/-- Universal Even-Rank Theorem: EVERY alternating `n x n` matrix over F_2 has EVEN rank. -/
theorem alternating_rank_even {n : Nat} {G : Mat n n} (hG : IsAlternating G) :
    ∃ r : Nat, matRank G = 2 * r := by
  rcases alternating_darboux_symplectic_decomposition hG (topSub n) with ⟨r, hr, _⟩
  rw [dim_top, radSub_top_dim_eq_nullity hG.2] at hr
  have hrn := matRank_add_nullity G
  exact ⟨r, by omega⟩

theorem alternating_rank_mod_two {n : Nat} {G : Mat n n} (hG : IsAlternating G) :
    matRank G % 2 = 0 := by
  rcases alternating_rank_even hG with ⟨r, hr⟩
  omega

/-- Invertibility over F_2 is equivalent to full rank and to trivial kernel. -/
theorem f2_mat_invertible_iff_full_rank {n : Nat} (G : Mat n n) :
    (∃ H : Mat n n, matMul G H = matId n ∧ matMul H G = matId n) ↔ matRank G = n := by
  constructor
  · rintro ⟨H, hGH, _⟩
    have hsurj : dim (imSub (matLin G)) = dim (topSub n) := by
      apply dim_eq_of_bij id id
      · intro _ _; trivial
      · intro y _
        refine ⟨matMulVec H y, ?_⟩
        change matMulVec G (matMulVec H y) = y
        rw [← matMulVec_assoc, hGH, matMulVec_id]
      · intro _ _; rfl
      · intro _ _; rfl
    rw [dim_top] at hsurj
    exact hsurj
  · intro hrank
    have hrn := matRank_add_nullity G
    have hnull0 : matNullity G = 0 := by omega
    have hinj : ∀ u v : Vec n, matMulVec G u = matMulVec G v → u = v := by
      intro u v huv
      have hker : (kerSub (matLin G)).mem (vecAdd u v) := by
        change matMulVec G (vecAdd u v) = vecZero n
        rw [matMulVec_add, huv, vecAdd_self]
      have hz := (dim_eq_zero_iff (kerSub (matLin G))).mp hnull0 (vecAdd u v) hker
      funext i
      exact (F2.add_eq_zero_iff (u i) (v i)).mp (congrFun hz i)
    have hsurj : ∀ y : Vec n, ∃ x : Vec n, matMulVec G x = y := by
      have hiff := subspace_mem_iff_of_le_and_dim_eq
        (U := imSub (matLin G)) (V := topSub n) (fun _ _ => trivial) (by rw [dim_top]; exact hrank)
      intro y
      exact (hiff y).mpr trivial
    -- Build right inverse H column by column from preimages of unit vectors
    let H : Mat n n := fun i j => Classical.choose (hsurj (vecUnit j)) i
    have hcol : ∀ j : Fin n, matMulVec G (fun i => H i j) = vecUnit j :=
      fun j => Classical.choose_spec (hsurj (vecUnit j))
    have hGH : matMul G H = matId n := by
      funext i j
      have hc := congrFun (hcol j) i
      exact hc
    have hHG : matMul H G = matId n := by
      funext i j
      have hvec : matMulVec (matMul H G) (vecUnit j) = vecUnit j := by
        apply hinj
        have hGHG : matMul G (matMul H G) = G := by
          funext a b
          calc
            matMul G (matMul H G) a b
                = matMulVec (matMul G (matMul H G)) (vecUnit b) a := by
                  unfold matMulVec; rw [dot_unit_right]
            _ = matMulVec G (matMulVec H (matMulVec G (vecUnit b))) a := by
                  rw [matMulVec_assoc, matMulVec_assoc]
            _ = matMulVec (matMul G H) (matMulVec G (vecUnit b)) a := by
                  rw [← matMulVec_assoc]
            _ = matMulVec G (vecUnit b) a := by rw [hGH, matMulVec_id]
            _ = G a b := by unfold matMulVec; rw [dot_unit_right]
        rw [← matMulVec_assoc, hGHG]
      have hij := congrFun hvec i
      unfold matMulVec at hij
      rw [dot_unit_right] at hij
      exact hij
    exact ⟨H, hGH, hHG⟩

/-- Universal Symplectic Non-Degeneracy Parity Wall:
    an invertible (full-rank) alternating `n x n` F_2-matrix can exist ONLY when `n` is EVEN. -/
theorem alternating_nondegenerate_even_dim {n : Nat} {G : Mat n n}
    (hG : IsAlternating G) (hfull : matRank G = n) :
    ∃ r : Nat, n = 2 * r := by
  rcases alternating_rank_even hG with ⟨r, hr⟩
  exact ⟨r, by omega⟩

theorem alternating_invertible_even_dim {n : Nat} {G : Mat n n}
    (hG : IsAlternating G) (hinv : ∃ H : Mat n n, matMul G H = matId n ∧ matMul H G = matId n) :
    ∃ r : Nat, n = 2 * r :=
  alternating_nondegenerate_even_dim hG ((f2_mat_invertible_iff_full_rank G).mp hinv)

/-- Universal Alternating Bordering Theorem: bordering an `n x n` alternating matrix by
    `(v, v^T, 0)` changes its rank by either `0` or `+2` (and nullity by `+1` or `-1`). -/
theorem alternating_bordering_rank_step {n : Nat} (A : Mat n n) (hA : IsAlternating A)
    (v : Vec n) :
    let G : Mat (n + 1) (n + 1) := fun i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨j' + 1, hj⟩ => v ⟨j', Nat.lt_of_succ_lt_succ hj⟩
      | ⟨i' + 1, hi⟩, ⟨0, _⟩ => v ⟨i', Nat.lt_of_succ_lt_succ hi⟩
      | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ => A ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩
    IsAlternating G ∧
    (((imSub (matLin A)).mem v → matRank G = matRank A ∧ matNullity G = matNullity A + 1) ∧
     (¬ (imSub (matLin A)).mem v → matRank G = matRank A + 2 ∧ matNullity G + 1 = matNullity A)) := by
  intro G
  have hG : IsAlternating G := by
    constructor
    · intro ⟨i, hi⟩; cases i with | zero => rfl | succ i' => exact hA.1 ⟨i', Nat.lt_of_succ_lt_succ hi⟩
    · intro ⟨i, hi⟩ ⟨j, hj⟩
      cases i <;> cases j
      · rfl
      · rfl
      · rfl
      · exact hA.2 _ _
  have hG_eval : ∀ (y : F2) (x : Vec n),
      matMulVec G (vecCons y x) = vecCons (dot v x) (vecAdd (vecScale y v) (matMulVec A x)) := by
    intro y x
    funext ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [matMulVec, dot, f2Sum, G, vecCons, F2.zero_mul, F2.zero_add]
    | succ i' =>
      simp only [matMulVec, dot, f2Sum, G, vecCons, vecAdd, vecScale]
      rw [F2.mul_comm (v ⟨i', Nat.lt_of_succ_lt_succ hi⟩) y]
  refine ⟨hG, ?_, ?_⟩
  · -- Case 1: v = A w in im(A)
    rintro ⟨w, hw⟩
    change matMulVec A w = v at hw
    have hwv : dot v w = 0 := by
      rw [← hw, dot_comm]
      exact alternating_quad_zero hA w
    have hnull : matNullity G = matNullity A + 1 := by
      have hcard : cardSub (kerSub (matLin G)) = cardSub (kerSub (matLin A)) * 2 := by
        unfold cardSub
        have h2 : (allVecs 1).length = 2 := allVecs_length 1
        rw [← h2, ← listProd_length]
        let fwd : Vec (n + 1) → Vec n × Vec 1 := fun u =>
          (vecAdd (vecTail u) (vecScale (vecHead u) w), vecCons (vecHead u) (vecZero 0))
        let bwd : Vec n × Vec 1 → Vec (n + 1) := fun p =>
          vecCons (p.2 ⟨0, by omega⟩) (vecAdd p.1 (vecScale (p.2 ⟨0, by omega⟩) w))
        apply nodup_bij_length_eq (subList_nodup (kerSub (matLin G)))
          (listProd_nodup (subList_nodup (kerSub (matLin A))) (allVecs_nodup 1)) fwd bwd
        · intro u hu
          have hker : matMulVec G u = vecZero (n + 1) := (mem_subList_iff _ _).mp hu
          rw [← vecCons_head_tail u, hG_eval] at hker
          have htail : vecAdd (vecScale (vecHead u) v) (matMulVec A (vecTail u)) = vecZero n := by
            funext i; exact congrFun hker ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          rw [mem_listProd_iff]
          refine ⟨(mem_subList_iff _ _).mpr ?_, allVecs_mem _⟩
          change matMulVec A (vecAdd (vecTail u) (vecScale (vecHead u) w)) = vecZero n
          rw [matMulVec_add, matMulVec_scale, hw, vecAdd_comm]
          exact htail
        · intro p hp
          rcases mem_listProd_iff.mp hp with ⟨hp1, _⟩
          have hAx : matMulVec A p.1 = vecZero n := (mem_subList_iff _ _).mp hp1
          apply (mem_subList_iff _ _).mpr
          change matMulVec G (bwd p) = vecZero (n + 1)
          rw [hG_eval]
          have hdot1 : dot v (vecAdd p.1 (vecScale (p.2 ⟨0, by omega⟩) w)) = 0 := by
            rw [dot_add_right, dot_scale_right, hwv, F2.mul_zero, F2.add_zero]
            rw [← hw, dot_comm, symmetric_bilinear_comm hA.2, hAx, dot_zero_right]
          have htail1 : vecAdd (vecScale (p.2 ⟨0, by omega⟩) v)
              (matMulVec A (vecAdd p.1 (vecScale (p.2 ⟨0, by omega⟩) w))) = vecZero n := by
            rw [matMulVec_add, hAx, vecZero_add, matMulVec_scale, hw, vecAdd_self]
          rw [hdot1, htail1, vecCons_zero]
        · intro u _
          show vecCons (vecHead u)
            (vecAdd (vecAdd (vecTail u) (vecScale (vecHead u) w)) (vecScale (vecHead u) w)) = u
          rw [vecAdd_cancel_right, vecCons_head_tail]
        · intro p _
          apply Prod.ext
          · show vecAdd (vecAdd p.1 (vecScale (p.2 ⟨0, by omega⟩) w))
                        (vecScale (p.2 ⟨0, by omega⟩) w) = p.1
            exact vecAdd_cancel_right _ _
          · funext ⟨j, hj⟩
            cases j with | zero => rfl | succ j' => omega
      rw [cardSub_eq_pow_dim, cardSub_eq_pow_dim, ← Nat.pow_succ] at hcard
      exact pow2_inj hcard
    have h1 := matRank_add_nullity G
    have h2 := matRank_add_nullity A
    exact ⟨by omega, hnull⟩
  · -- Case 2: v not in im(A). Since im(A)^perp = ker(A), there exists z in ker(A) with dot z v = 1!
    intro hnotim
    have him_perp : ∀ z : Vec n, (perpSub (imSub (matLin A))).mem z ↔ (kerSub (matLin A)).mem z := by
      intro z
      constructor
      · intro hzp
        funext i
        have hi := hzp (matMulVec A (vecUnit i)) ⟨vecUnit i, rfl⟩
        rw [dot_comm, symmetric_bilinear_comm hA.2, dot_unit_left] at hi
        exact hi
      · intro hzk w ⟨x, hx⟩
        change matMulVec A z = vecZero n at hzk
        change matMulVec A x = w at hx
        rw [← hx, dot_comm, symmetric_bilinear_comm hA.2, hzk, dot_zero_right]
    have hex_z : ∃ z : Vec n, (kerSub (matLin A)).mem z ∧ dot z v = 1 := by
      apply Classical.byContradiction
      intro hnoz
      apply hnotim
      rw [← perp_perp_mem_iff (imSub (matLin A)) v]
      intro z hzp
      have hzk := (him_perp z).mp hzp
      cases F2.eq_zero_or_one (dot z v) with
      | inl h0 => exact h0
      | inr h1 => exact absurd ⟨z, hzk, h1⟩ hnoz
    rcases hex_z with ⟨z, hzk, hzv⟩
    have hzk' : matMulVec A z = vecZero n := hzk
    -- Define the linear functional L : Vec n -> Vec 1, L(x) = <v, x> restricted to ker(A)
    let L : LinMap n 1 := {
      fn := fun x _ => dot v x
      map_zero := by funext _; exact dot_zero_right v
      map_add := fun a b => by funext _; exact dot_add_right v a b
    }
    have hrnL := subspace_rank_nullity (kerSub (matLin A)) L
    have himL : dim (subIm (kerSub (matLin A)) L) = 1 := by
      have htop : dim (subIm (kerSub (matLin A)) L) = dim (topSub 1) := by
        apply dim_eq_of_bij id id
        · intro _ _; trivial
        · intro y _
          cases F2.eq_zero_or_one (y ⟨0, by omega⟩) with
          | inl h0 =>
            refine ⟨vecZero n, (kerSub (matLin A)).zero_mem, ?_⟩
            funext ⟨j, hj⟩
            cases j with
            | zero =>
              change dot v (vecZero n) = y ⟨0, hj⟩
              rw [h0]; exact dot_zero_right v
            | succ _ => omega
          | inr h1 =>
            refine ⟨z, hzk, ?_⟩
            funext ⟨j, hj⟩
            cases j with
            | zero =>
              change dot v z = y ⟨0, hj⟩
              rw [h1, dot_comm]; exact hzv
            | succ _ => omega
        · intro _ _; rfl
        · intro _ _; rfl
      rw [dim_top] at htop
      exact htop
    -- Show ker(G) is in bijection with subKer (ker A) L via (0, x) <-> x!
    have hkerG_eq : matNullity G = dim (subKer (kerSub (matLin A)) L) := by
      apply dim_eq_of_bij vecTail (vecCons 0)
      · intro u hu
        have hGu : matMulVec G u = vecZero (n + 1) := hu
        rw [← vecCons_head_tail u, hG_eval] at hGu
        have h0 : dot v (vecTail u) = 0 := congrFun hGu ⟨0, Nat.zero_lt_succ n⟩
        have ht : vecAdd (vecScale (vecHead u) v) (matMulVec A (vecTail u)) = vecZero n := by
          funext i; exact congrFun hGu ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        -- Dot ht with z in ker(A) forces vecHead u = 0!
        have hhead0 : vecHead u = 0 := by
          have hdz : dot z (vecAdd (vecScale (vecHead u) v) (matMulVec A (vecTail u))) = 0 := by
            rw [ht, dot_zero_right]
          rw [dot_add_right, dot_scale_right, hzv, F2.mul_one,
              symmetric_bilinear_comm hA.2, hzk', dot_zero_right, F2.add_zero] at hdz
          exact hdz
        rw [hhead0, vecScale_zero, vecZero_add] at ht
        exact ⟨ht, by funext _; exact h0⟩
      · intro x ⟨hAx, hLx⟩
        have hAx' : matMulVec A x = vecZero n := hAx
        change matMulVec G (vecCons 0 x) = vecZero (n + 1)
        rw [hG_eval, vecScale_zero, vecZero_add, hAx']
        have hvx : dot v x = 0 := congrFun hLx ⟨0, by omega⟩
        rw [hvx, vecCons_zero]
      · intro u hu
        have hGu : matMulVec G u = vecZero (n + 1) := hu
        rw [← vecCons_head_tail u, hG_eval] at hGu
        have ht : vecAdd (vecScale (vecHead u) v) (matMulVec A (vecTail u)) = vecZero n := by
          funext i; exact congrFun hGu ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have hhead0 : vecHead u = 0 := by
          have hdz : dot z (vecAdd (vecScale (vecHead u) v) (matMulVec A (vecTail u))) = 0 := by
            rw [ht, dot_zero_right]
          rw [dot_add_right, dot_scale_right, hzv, F2.mul_one,
              symmetric_bilinear_comm hA.2, hzk', dot_zero_right, F2.add_zero] at hdz
          exact hdz
        rw [← hhead0, vecCons_head_tail]
      · intro x _; exact vecTail_cons 0 x
    have h1 := matRank_add_nullity G
    have h2 := matRank_add_nullity A
    change matNullity A = dim (subIm (kerSub (matLin A)) L) + dim (subKer (kerSub (matLin A)) L) at hrnL
    omega

-- ============================================================================
-- Section 5: Pillar A2 — Graph Bicycle Space, Cycle-Gram Law, Bipartite Wall
-- ============================================================================

/-- A finite graph with `V` vertices and `E` edges. -/
structure FinGraph where
  V : Nat
  E : Nat
  src : Fin E → Fin V
  dst : Fin E → Fin V

/-- Incidence matrix `inc v e = [src e = v] + [dst e = v]` over F_2. -/
def incMat (G : FinGraph) : Mat G.V G.E :=
  fun v e => (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)

def boundaryMap (G : FinGraph) : LinMap G.E G.V := matLin (incMat G)
def coboundaryMap (G : FinGraph) : LinMap G.V G.E := matLin (matTranspose (incMat G))

theorem coboundary_apply (G : FinGraph) (x : Vec G.V) (e : Fin G.E) :
    (coboundaryMap G).fn x e = x (G.src e) + x (G.dst e) := by
  change f2Sum (fun v : Fin G.V =>
    ((if G.src e = v then (1 : F2) else 0) + (if G.dst e = v then (1 : F2) else 0)) * x v) =
    x (G.src e) + x (G.dst e)
  have h1 :
      f2Sum (fun v : Fin G.V =>
        ((if G.src e = v then (1 : F2) else 0) + (if G.dst e = v then (1 : F2) else 0)) * x v) =
      f2Sum (fun v : Fin G.V => if v = G.src e then x v else 0) +
      f2Sum (fun v : Fin G.V => if v = G.dst e then x v else 0) := by
    rw [← f2Sum_add]
    apply f2Sum_congr
    intro v
    rw [F2.right_distrib]
    have hs : (if G.src e = v then (1 : F2) else 0) * x v =
              if v = G.src e then x v else 0 := by
      by_cases h : v = G.src e
      · rw [ite_true_rw h.symm, ite_true_rw h, F2.one_mul]
      · have h' : G.src e ≠ v := fun he => h he.symm
        rw [ite_false_rw h', ite_false_rw h, F2.zero_mul]
    have hd : (if G.dst e = v then (1 : F2) else 0) * x v =
              if v = G.dst e then x v else 0 := by
      by_cases h : v = G.dst e
      · rw [ite_true_rw h.symm, ite_true_rw h, F2.one_mul]
      · have h' : G.dst e ≠ v := fun he => h he.symm
        rw [ite_false_rw h', ite_false_rw h, F2.zero_mul]
    rw [hs, hd]
  rw [h1, f2Sum_ite_eq (G.src e) x, f2Sum_ite_eq (G.dst e) x]

/-- Cycle space `C(G) = ker(boundary)`, cut space `C*(G) = im(coboundary)`, bicycle space `C cap C*`. -/
def cycleSpace (G : FinGraph) : Subspace G.E := kerSub (boundaryMap G)
def cutSpace (G : FinGraph) : Subspace G.E := imSub (coboundaryMap G)
def bicycleSpace (G : FinGraph) : Subspace G.E := interSub (cycleSpace G) (cutSpace G)

/-- Cyclomatic number `nu(G) = dim C(G)` and connected-component dimension `k(G) = dim ker(d^T)`. -/
def cyclomaticNum (G : FinGraph) : Nat := dim (cycleSpace G)
def compDim (G : FinGraph) : Nat := dim (kerSub (coboundaryMap G))
def bicycleDim (G : FinGraph) : Nat := dim (bicycleSpace G)

theorem boundary_coboundary_adj (G : FinGraph) (x : Vec G.V) (c : Vec G.E) :
    dot x ((boundaryMap G).fn c) = dot ((coboundaryMap G).fn x) c :=
  dot_matMulVec_transpose (incMat G) x c

/-- Fundamental Orthogonal Duality: `C(G) = C*(G)^perp` and `C*(G) = C(G)^perp`. -/
theorem cycleSpace_eq_cutSpace_perp (G : FinGraph) (c : Vec G.E) :
    (cycleSpace G).mem c ↔ (perpSub (cutSpace G)).mem c := by
  constructor
  · intro hc w ⟨x, hx⟩
    rw [← hx, ← boundary_coboundary_adj, hc, dot_zero_right]
  · intro hperp
    funext v
    have hv := hperp ((coboundaryMap G).fn (vecUnit v)) ⟨vecUnit v, rfl⟩
    rw [← boundary_coboundary_adj, dot_unit_left] at hv
    exact hv

theorem cutSpace_eq_cycleSpace_perp (G : FinGraph) (w : Vec G.E) :
    (cutSpace G).mem w ↔ (perpSub (cycleSpace G)).mem w := by
  rw [← perp_perp_mem_iff (cutSpace G) w]
  constructor
  · intro h c hc
    exact h c ((cycleSpace_eq_cutSpace_perp G c).mp hc)
  · intro h c hc
    exact h c ((cycleSpace_eq_cutSpace_perp G c).mpr hc)

/-- Universal Euler Cyclomatic Identity over F_2: `nu(G) + |V| = |E| + k(G)`. -/
theorem euler_cyclomatic_identity (G : FinGraph) :
    cyclomaticNum G + G.V = G.E + compDim G := by
  have hrn := rank_nullity_f2 (coboundaryMap G)
  have hperp := dim_add_dim_perp (cutSpace G)
  have hcyc : cyclomaticNum G = dim (perpSub (cutSpace G)) := by
    apply dim_eq_of_bij id id
    · intro c hc; exact (cycleSpace_eq_cutSpace_perp G c).mp hc
    · intro c hc; exact (cycleSpace_eq_cutSpace_perp G c).mpr hc
    · intro _ _; rfl
    · intro _ _; rfl
  change dim (cutSpace G) + compDim G = G.V at hrn
  omega

/-- A cycle basis `C_T` of `cycleSpace G` of size `nu`: injective linear map onto `C(G)`. -/
structure CycleBasis (G : FinGraph) (nu : Nat) where
  rows : Fin nu → Vec G.E
  mem_cycle : ∀ i, matMulVec (incMat G) (rows i) = vecZero G.V
  inj : ∀ u v : Vec nu, linComb rows u = linComb rows v → u = v
  span : ∀ c : Vec G.E, matMulVec (incMat G) c = vecZero G.V → ∃ u : Vec nu, linComb rows u = c

def cycleGram {G : FinGraph} {nu : Nat} (C : CycleBasis G nu) : Mat nu nu :=
  fun i j => dot (C.rows i) (C.rows j)

theorem cycleBasis_size_eq_cyclomaticNum {G : FinGraph} {nu : Nat} (C : CycleBasis G nu) :
    nu = cyclomaticNum G := by
  unfold cyclomaticNum
  have hdim : dim (topSub nu) = dim (cycleSpace G) := by
    let g : Vec G.E → Vec nu := fun c =>
      if hc : (cycleSpace G).mem c then Classical.choose (C.span c hc) else vecZero nu
    apply dim_eq_of_bij (linComb C.rows) g
    · intro u _; exact linComb_mem_subspace (cycleSpace G) C.rows C.mem_cycle u
    · intro _ _; trivial
    · intro u _
      have hu := linComb_mem_subspace (cycleSpace G) C.rows C.mem_cycle u
      simp only [g, dite_pos_rw hu]
      exact C.inj _ _ (Classical.choose_spec (C.span (linComb C.rows u) hu))
    · intro c hc
      simp only [g, dite_pos_rw hc]
      exact Classical.choose_spec (C.span c hc)
  rw [dim_top] at hdim
  exact hdim

/-- Universal Bicycle-Space Dimension Law:
    `dim_F2(C(G) cap C*(G)) = nu(G) - rank_F2(C_G C_G^T)` for EVERY graph `G` and cycle basis `C`. -/
theorem bicycle_dim_eq_nullity_sub_gram_rank {G : FinGraph} {nu : Nat} (C : CycleBasis G nu) :
    bicycleDim G = matNullity (cycleGram C) ∧
    bicycleDim G + matRank (cycleGram C) = cyclomaticNum G := by
  have hnu : nu = cyclomaticNum G := cycleBasis_size_eq_cyclomaticNum C
  have hdot_gram : ∀ (u : Vec nu) (i : Fin nu),
      matMulVec (cycleGram C) u i = dot (C.rows i) (linComb C.rows u) := by
    intro u i
    unfold matMulVec cycleGram dot linComb
    calc
      f2Sum (fun j => f2Sum (fun e => C.rows i e * C.rows j e) * u j)
          = f2Sum (fun j => f2Sum (fun e => (C.rows i e * C.rows j e) * u j)) :=
            f2Sum_congr (fun j => (f2Sum_scale_right _ _).symm)
      _ = f2Sum (fun e => f2Sum (fun j => (C.rows i e * C.rows j e) * u j)) := f2Sum_swap _
      _ = f2Sum (fun e => f2Sum (fun j => C.rows i e * (u j * C.rows j e))) := by
            apply f2Sum_congr; intro e; apply f2Sum_congr; intro j
            rw [F2.mul_assoc, F2.mul_comm (C.rows j e) (u j)]
      _ = f2Sum (fun e => C.rows i e * f2Sum (fun j => u j * C.rows j e)) :=
            f2Sum_congr (fun e => f2Sum_scale _ _)
  have hker_iff : ∀ u : Vec nu,
      (kerSub (matLin (cycleGram C))).mem u ↔ (bicycleSpace G).mem (linComb C.rows u) := by
    intro u
    constructor
    · intro hker
      refine ⟨linComb_mem_subspace (cycleSpace G) C.rows C.mem_cycle u, ?_⟩
      rw [cutSpace_eq_cycleSpace_perp]
      intro c hc
      rcases C.span c hc with ⟨w, rfl⟩
      -- <linComb C w, linComb C u> = sum_i w_i <C_i, linComb C u> = sum_i w_i * 0 = 0
      unfold dot linComb
      calc
        f2Sum (fun e => f2Sum (fun i => w i * C.rows i e) * f2Sum (fun j => u j * C.rows j e))
            = f2Sum (fun e => f2Sum (fun i => (w i * C.rows i e) * linComb C.rows u e)) :=
              f2Sum_congr (fun e => (f2Sum_scale_right _ _).symm)
        _ = f2Sum (fun i => f2Sum (fun e => (w i * C.rows i e) * linComb C.rows u e)) :=
              f2Sum_swap _
        _ = f2Sum (fun i => f2Sum (fun e => w i * (C.rows i e * linComb C.rows u e))) :=
              f2Sum_congr (fun i => f2Sum_congr (fun e => F2.mul_assoc _ _ _))
        _ = f2Sum (fun i => w i * dot (C.rows i) (linComb C.rows u)) :=
              f2Sum_congr (fun i => f2Sum_scale _ _)
        _ = f2Sum (fun _ : Fin nu => (0 : F2)) := by
              apply f2Sum_congr; intro i
              have hker' : matMulVec (cycleGram C) u = vecZero nu := hker
              rw [← hdot_gram u i, congrFun hker' i]
              exact F2.mul_zero (w i)
        _ = 0 := f2Sum_zero nu
    · intro ⟨_, hcut⟩
      funext i
      change matMulVec (cycleGram C) u i = 0
      rw [hdot_gram u i]
      exact (cutSpace_eq_cycleSpace_perp G _).mp hcut (C.rows i) (C.mem_cycle i)
  have hbij : matNullity (cycleGram C) = bicycleDim G := by
    let g : Vec G.E → Vec nu := fun c =>
      if hc : (cycleSpace G).mem c then Classical.choose (C.span c hc) else vecZero nu
    apply dim_eq_of_bij (linComb C.rows) g
    · intro u hu; exact (hker_iff u).mp hu
    · intro c hc
      simp only [g, dite_pos_rw hc.1]
      rw [hker_iff, Classical.choose_spec (C.span c hc.1)]
      exact hc
    · intro u _
      have hu := linComb_mem_subspace (cycleSpace G) C.rows C.mem_cycle u
      simp only [g, dite_pos_rw hu]
      exact C.inj _ _ (Classical.choose_spec (C.span (linComb C.rows u) hu))
    · intro c hc
      simp only [g, dite_pos_rw hc.1]
      exact Classical.choose_spec (C.span c hc.1)
  have hrn := matRank_add_nullity (cycleGram C)
  exact ⟨hbij.symm, by omega⟩

/-- Existence of a cycle basis for EVERY finite graph (from our constructive echelon basis!). -/
theorem graph_exists_cycleBasis (G : FinGraph) :
    Nonempty (CycleBasis G (cyclomaticNum G)) := by
  rcases subspace_exists_echelon_basis (cycleSpace G) with ⟨d, _, ⟨E⟩⟩
  have hd : d = cyclomaticNum G := (dim_eq_of_cardSub_eq_pow (cardSub_eq_pow_of_echelon E)).symm
  subst hd
  exact ⟨{
    rows := E.vec
    mem_cycle := E.mem_W
    inj := fun _ _ h => echelon_linComb_injective E h
    span := E.span
  }⟩

/-- A graph is bipartite iff there exists a 2-coloring `chi : V -> F_2` differing on every edge. -/
def IsBipartite (G : FinGraph) : Prop :=
  ∃ chi : Vec G.V, ∀ e : Fin G.E, chi (G.src e) + chi (G.dst e) = 1

/-- In any bipartite graph, every cycle has EVEN Hamming weight (`<c, c> = 0` over F_2). -/
theorem bipartite_cycle_even_weight {G : FinGraph} (hbip : IsBipartite G)
    {c : Vec G.E} (hc : (cycleSpace G).mem c) : dot c c = 0 := by
  rcases hbip with ⟨chi, hchi⟩
  have h1 : (coboundaryMap G).fn chi = fun _ => (1 : F2) := by
    funext e
    rw [coboundary_apply]
    exact hchi e
  calc
    dot c c = f2Sum c := dot_self_eq_sum c
    _ = dot (fun _ => (1 : F2)) c := by
          unfold dot; exact (f2Sum_congr (fun e => F2.one_mul (c e))).symm
    _ = dot ((coboundaryMap G).fn chi) c := by rw [h1]
    _ = dot chi ((boundaryMap G).fn c) := (boundary_coboundary_adj G chi c).symm
    _ = dot chi (vecZero G.V) := by rw [hc]
    _ = 0 := dot_zero_right chi

/-- In any bipartite graph, EVERY cycle-basis Gram matrix `C_G C_G^T` is ALTERNATING over F_2. -/
theorem bipartite_cycleGram_alternating {G : FinGraph} (hbip : IsBipartite G)
    {nu : Nat} (C : CycleBasis G nu) : IsAlternating (cycleGram C) := by
  constructor
  · intro i; exact bipartite_cycle_even_weight hbip (C.mem_cycle i)
  · intro i j; exact dot_comm (C.rows i) (C.rows j)

/-- Universal Bipartite Parity Wall & Monolinearity Characterization:
    On ANY bipartite graph `G`, `rank_F2(C_G C_G^T)` is EVEN, `dim B(G) == nu(G) (mod 2)`,
    and `k(G) + dim B(G) = 1` (with `k(G) >= 1`) holds IFF `k(G) = 1` and `C_G C_G^T` is
    symplectically non-degenerate (invertible over F_2), FORCING `nu(G)` to be EVEN! -/
theorem bipartite_bicycle_parity_wall {G : FinGraph} (hbip : IsBipartite G)
    {nu : Nat} (C : CycleBasis G nu) :
    (∃ r : Nat, matRank (cycleGram C) = 2 * r) ∧
    (bicycleDim G % 2 = cyclomaticNum G % 2) ∧
    (1 ≤ compDim G →
      (compDim G + bicycleDim G = 1 ↔
        compDim G = 1 ∧
        (∃ H : Mat nu nu, matMul (cycleGram C) H = matId nu ∧
                          matMul H (cycleGram C) = matId nu))) ∧
    (1 ≤ compDim G → compDim G + bicycleDim G = 1 → ∃ r : Nat, cyclomaticNum G = 2 * r) := by
  have halt := bipartite_cycleGram_alternating hbip C
  have heven := alternating_rank_even halt
  have hbic := bicycle_dim_eq_nullity_sub_gram_rank C
  have hnu := cycleBasis_size_eq_cyclomaticNum C
  rcases heven with ⟨r, hr⟩
  refine ⟨⟨r, hr⟩, ?_, ?_, ?_⟩
  · omega
  · intro hk
    rw [f2_mat_invertible_iff_full_rank]
    constructor
    · intro h1
      exact ⟨by omega, by omega⟩
    · rintro ⟨hk1, hfull⟩
      omega
  · intro hk h1
    exact ⟨r, by omega⟩

-- ============================================================================
-- Section 6: Pillar B — Andean Yupana Universal Radix-b Carry-Free Dichotomy
-- ============================================================================

/-- Interim residue digit `r = (x + y) mod b` of 2-step local quotient-remainder addition. -/
def yupanaInterim (b x y : Nat) : Nat := (x + y) % b

/-- Outgoing carry transfer `q = (x + y) / b` of 2-step local quotient-remainder addition. -/
def yupanaCarry (b x y : Nat) : Nat := (x + y) / b

/-- Local 2-step output digit `z = ((x + y) mod b) + ((x' + y') / b)`. -/
def yupanaStep (b x y x' y' : Nat) : Nat := yupanaInterim b x y + yupanaCarry b x' y'

/-- Unsigned digit set `{0, ..., D}` is closed under 2-step local addition in radix `b`. -/
def YupanaClosed (b D : Nat) : Prop :=
  ∀ x y x' y' : Nat, x ≤ D → y ≤ D → x' ≤ D → y' ≤ D → yupanaStep b x y x' y' ≤ D

/-- Exact algebraic sufficiency: for EVERY `b >= 3` and EVERY `D >= b + 1`,
    unsigned 2-step local addition over `{0, ..., D}` closes unconditionally. -/
theorem yupana_closed_of_ge_three_and_ge_succ {b D : Nat} (hb : 3 ≤ b) (hD : b + 1 ≤ D) :
    YupanaClosed b D := by
  intro x y x' y' _ _ hx' hy'
  unfold yupanaStep yupanaInterim yupanaCarry
  have hbpos : 0 < b := by omega
  have hr : (x + y) % b ≤ b - 1 := by
    have hlt := Nat.mod_lt (x + y) hbpos
    omega
  have hsum : x' + y' ≤ 2 * D := by omega
  -- Key identity: b * (D - b + 2) - 2 * D = (b - 2) * (D - b) >= 1
  have hkey : 2 * D < b * (D - b + 2) := by
    have hprod : 1 ≤ (b - 2) * (D - b) := Nat.mul_pos (by omega) (by omega)
    have hid : b * (D - b + 2) = 2 * D + (b - 2) * (D - b) := by
      have h1 : b = (b - 2) + 2 := by omega
      have h2 : D - b + 2 = (D - b) + 2 := rfl
      have h3 : D = (D - b) + b := by omega
      calc
        b * (D - b + 2) = b * (D - b) + b * 2 := Nat.mul_add b (D - b) 2
        _ = ((b - 2) + 2) * (D - b) + b * 2 := by rw [← h1]
        _ = (b - 2) * (D - b) + 2 * (D - b) + b * 2 := by rw [Nat.add_mul]
        _ = 2 * ((D - b) + b) + (b - 2) * (D - b) := by omega
        _ = 2 * D + (b - 2) * (D - b) := by rw [← h3]
    omega
  have hlt_mul : x' + y' < b * (D - b + 2) := Nat.lt_of_le_of_lt hsum hkey
  have hq_lt : (x' + y') / b < D - b + 2 := by
    rw [Nat.div_lt_iff_lt_mul hbpos]
    rw [Nat.mul_comm] at hlt_mul
    exact hlt_mul
  omega

/-- Tightness at the minimal closed bound `D = b + 1`: output achieves `z = b + 1` for all `b >= 3`. -/
theorem yupana_tight_at_succ {b : Nat} (hb : 3 ≤ b) :
    yupanaStep b (b - 1) 0 b b = b + 1 := by
  unfold yupanaStep yupanaInterim yupanaCarry
  have hbpos : 0 < b := by omega
  have hr : (b - 1 + 0) % b = b - 1 := by
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hq : (b + b) / b = 2 := by
    have h2b : b + b = 2 * b := by omega
    rw [h2b]
    exact Nat.mul_div_cancel 2 hbpos
  rw [hr, hq]
  omega

/-- Universal Sharpness at `D = b`: for EVERY `b >= 3`, closure FAILS at `D = b`
    with explicit witness `(b - 1, 0, b, b)` producing `z = b + 1 > b`. -/
theorem yupana_fails_at_eq_radix {b : Nat} (hb : 3 ≤ b) :
    ¬ YupanaClosed b b := by
  intro hcl
  have hz := hcl (b - 1) 0 b b (by omega) (by omega) (Nat.le_refl b) (Nat.le_refl b)
  rw [yupana_tight_at_succ hb] at hz
  omega

/-- Exact Failure Characterization at `D = b`: for EVERY `b >= 3`, a quadruple
    `(x, y, x', y') in {0..b}^4` exceeds `b` IFF `(x + y) % b = b - 1` and `x' = b` and `y' = b`. -/
theorem yupana_fail_at_eq_radix_iff {b x y x' y' : Nat} (hb : 3 ≤ b)
    (_hx : x ≤ b) (_hy : y ≤ b) (hx' : x' ≤ b) (hy' : y' ≤ b) :
    b < yupanaStep b x y x' y' ↔ ((x + y) % b = b - 1 ∧ x' = b ∧ y' = b) := by
  unfold yupanaStep yupanaInterim yupanaCarry
  have hbpos : 0 < b := by omega
  have hr_le : (x + y) % b ≤ b - 1 := by
    have := Nat.mod_lt (x + y) hbpos; omega
  have hq_le : (x' + y') / b ≤ 2 := by
    have hlt : x' + y' < 3 * b := by omega
    have hdiv : (x' + y') / b < 3 := (Nat.div_lt_iff_lt_mul hbpos).mpr hlt
    omega
  constructor
  · intro hgt
    have hq2 : (x' + y') / b = 2 := by omega
    have hr1 : (x + y) % b = b - 1 := by omega
    have hge2b : 2 * b ≤ x' + y' := by
      have hdm := Nat.div_add_mod (x' + y') b
      rw [hq2] at hdm
      omega
    exact ⟨hr1, by omega, by omega⟩
  · rintro ⟨hr1, hx'eq, hy'eq⟩
    rw [hx'eq, hy'eq]
    have hq : (b + b) / b = 2 := by
      have h2b : b + b = 2 * b := by omega
      rw [h2b]; exact Nat.mul_div_cancel 2 hbpos
    rw [hr1, hq]
    omega

/-- Exact count of failing quadruples `(x, y, x', y') in {0..D}^4` for radix `b`. -/
def yupanaFailCount (b D : Nat) : Nat :=
  ((List.range (D + 1)).flatMap fun x =>
   (List.range (D + 1)).flatMap fun y =>
   (List.range (D + 1)).flatMap fun x' =>
   (List.range (D + 1)).filter fun y' => decide (D < yupanaStep b x y x' y')).length

private theorem count_filter_range_eq (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).length =
      (List.range n).foldl (fun acc k => acc + if p k then 1 else 0) 0 := by
  have aux : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc k => acc + if p k then 1 else 0) init = init + (l.filter p).length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.filter]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih init
      · simp only [↓reduceIte, List.length_cons]
        rw [ih (init + 1)]
        omega
  rw [aux (List.range n) 0, Nat.zero_add]

private theorem flatMap_length_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem filter_range_singleton {N a : Nat} (ha : a < N) :
    ((List.range N).filter (fun k => decide (k = a))).length = 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : a = m
    · have hleft : ((List.range m).filter (fun k => decide (k = a))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro k hk
        have hlt := List.mem_range.mp hk
        simp [show k ≠ a by omega]
      rw [h] at hleft ⊢
      simp [hleft]
    · have hlt : a < m := by omega
      have hright : ([m].filter (fun k => decide (k = a))).length = 0 := by
        simp [show m ≠ a by omega]
      rw [ih hlt, hright]

private theorem filter_range_pair {N a c : Nat} (ha : a < N) (hc : c < N) (hne : a ≠ c) :
    ((List.range N).filter (fun k => decide (k = a ∨ k = c))).length = 2 := by
  induction N with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases ham : a = m
    · have hcm : c < m := by omega
      have hleft :
          ((List.range m).filter (fun k => decide (k = a ∨ k = c))).length =
          ((List.range m).filter (fun k => decide (k = c))).length := by
        congr 1
        apply List.filter_congr
        intro k hk
        have hklt := List.mem_range.mp hk
        by_cases hkc : k = c
        · rw [decide_eq_true (Or.inr hkc), decide_eq_true hkc]
        · rw [decide_eq_false (by intro h; rcases h with h1 | h2 <;> omega),
              decide_eq_false hkc]
      rw [hleft, filter_range_singleton hcm]
      simp [ham]
    · by_cases hcm : c = m
      · have ham' : a < m := by omega
        have hleft :
            ((List.range m).filter (fun k => decide (k = a ∨ k = c))).length =
            ((List.range m).filter (fun k => decide (k = a))).length := by
          congr 1
          apply List.filter_congr
          intro k hk
          have hklt := List.mem_range.mp hk
          by_cases hka : k = a
          · rw [decide_eq_true (Or.inl hka), decide_eq_true hka]
          · rw [decide_eq_false (by intro h; rcases h with h1 | h2 <;> omega),
                decide_eq_false hka]
        rw [hleft, filter_range_singleton ham']
        simp [hcm]
      · have hright : ([m].filter (fun k => decide (k = a ∨ k = c))).length = 0 := by
          simp [show m ≠ a by omega, show m ≠ c by omega]
        rw [ih (by omega) (by omega), hright]

private theorem sum_map_const (l : List Nat) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

/-- Universal Sharpness Census at `D = b`: for EVERY `b >= 3`, there are EXACTLY `b + 2`
    failing quadruples in `{0..b}^4` (giving `12` at decimal `b = 10`). -/
theorem yupana_exact_fail_count_at_eq_radix {b : Nat} (hb : 3 ≤ b) :
    yupanaFailCount b b = b + 2 := by
  unfold yupanaFailCount
  -- For fixed x, y <= b, the inner (x', y') sum is 1 iff (x+y)%b = b - 1, else 0.
  have hinner : ∀ x y : Nat, x ≤ b → y ≤ b →
      ((List.range (b + 1)).flatMap fun x' =>
       (List.range (b + 1)).filter fun y' => decide (b < yupanaStep b x y x' y')).length =
      if (x + y) % b = b - 1 then 1 else 0 := by
    intro x y hx hy
    rw [flatMap_length_sum]
    by_cases hmod : (x + y) % b = b - 1
    · rw [ite_true_rw hmod]
      have hmap :
          (List.range (b + 1)).map (fun x' =>
            ((List.range (b + 1)).filter fun y' => decide (b < yupanaStep b x y x' y')).length) =
          (List.range (b + 1)).map (fun x' => if x' = b then 1 else 0) := by
        apply List.map_congr_left
        intro x' hx'
        have hx'le : x' ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hx')
        by_cases hxb : x' = b
        · rw [hxb, ite_true_rw rfl]
          have hfc :
              (List.range (b + 1)).filter (fun y' => decide (b < yupanaStep b x y b y')) =
              (List.range (b + 1)).filter (fun y' => decide (y' = b)) := by
            apply List.filter_congr
            intro y' hy'
            have hy'le : y' ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hy')
            have hiff := yupana_fail_at_eq_radix_iff hb hx hy (Nat.le_refl b) hy'le
            by_cases hyb : y' = b
            · rw [decide_eq_true (hiff.mpr ⟨hmod, rfl, hyb⟩), decide_eq_true hyb]
            · rw [decide_eq_false (fun h => hyb (hiff.mp h).2.2), decide_eq_false hyb]
          rw [hfc]
          exact filter_range_singleton (Nat.lt_succ_self b)
        · rw [ite_false_rw hxb]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y' hy'
          have hy'le : y' ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hy')
          have hnf : ¬ (b < yupanaStep b x y x' y') :=
            fun h => hxb ((yupana_fail_at_eq_radix_iff hb hx hy hx'le hy'le).mp h).2.1
          rw [decide_eq_false hnf]; decide
      rw [hmap, List.range_succ, List.map_append, List.sum_append]
      have hzeros : (List.range b).map (fun x' => if x' = b then 1 else 0) =
                    (List.range b).map (fun _ => 0) := by
        apply List.map_congr_left
        intro x' hx'
        have hlt := List.mem_range.mp hx'
        exact ite_false_rw (by omega)
      rw [hzeros, sum_map_const, Nat.mul_zero]
      simp
    · rw [ite_false_rw hmod]
      have hmap :
          (List.range (b + 1)).map (fun x' =>
            ((List.range (b + 1)).filter fun y' => decide (b < yupanaStep b x y x' y')).length) =
          (List.range (b + 1)).map (fun _ => 0) := by
        apply List.map_congr_left
        intro x' hx'
        have hx'le : x' ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hx')
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y' hy'
        have hy'le : y' ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hy')
        have hnf : ¬ (b < yupanaStep b x y x' y') :=
          fun h => hmod ((yupana_fail_at_eq_radix_iff hb hx hy hx'le hy'le).mp h).1
        rw [decide_eq_false hnf]; decide
      rw [hmap, sum_map_const, Nat.mul_zero]
  -- Count pairs (x, y) in {0..b}^2 with (x + y) % b = b - 1
  have hxy : ∀ x : Nat, x ≤ b →
      ((List.range (b + 1)).map (fun y =>
        ((List.range (b + 1)).flatMap fun x' =>
         (List.range (b + 1)).filter fun y' => decide (b < yupanaStep b x y x' y')).length)).sum =
      if x = b - 1 then 2 else 1 := by
    intro x hx
    have hstep1 :
        (List.range (b + 1)).map (fun y =>
          ((List.range (b + 1)).flatMap fun x' =>
           (List.range (b + 1)).filter fun y' => decide (b < yupanaStep b x y x' y')).length) =
        (List.range (b + 1)).map (fun y => if (x + y) % b = b - 1 then 1 else 0) := by
      apply List.map_congr_left
      intro y hy
      exact hinner x y hx (Nat.lt_succ_iff.mp (List.mem_range.mp hy))
    rw [hstep1]
    have hsum_filt : ∀ (P : Nat → Prop) [DecidablePred P],
        ((List.range (b + 1)).map (fun y => if P y then 1 else 0)).sum =
        ((List.range (b + 1)).filter (fun y => decide (P y))).length := by
      intro P _
      induction List.range (b + 1) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter]
        by_cases hpa : P a
        · rw [ite_true_rw hpa, decide_eq_true hpa]; simp only [List.length_cons, ih]; omega
        · rw [ite_false_rw hpa, decide_eq_false hpa]; simp only [ih]; omega
    rw [hsum_filt (fun y => (x + y) % b = b - 1)]
    -- Helper: for x, y <= b, (x + y) % b = b - 1 <-> x + y = b - 1 \/ x + y = 2*b - 1
    have hmod_iff : ∀ y : Nat, y ≤ b →
        ((x + y) % b = b - 1 ↔ x + y = b - 1 ∨ x + y = 2 * b - 1) := by
      intro y hy
      have hbpos : 0 < b := by omega
      constructor
      · intro hm
        have hdm := Nat.div_add_mod (x + y) b
        have hqlt : (x + y) / b < 3 := (Nat.div_lt_iff_lt_mul hbpos).mpr (by omega)
        generalize hq : (x + y) / b = q at hdm hqlt
        have hqcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
        rcases hqcases with h0 | h1 | h2
        · rw [h0, hm, Nat.mul_zero, Nat.zero_add] at hdm; exact Or.inl hdm.symm
        · rw [h1, hm, Nat.mul_one] at hdm; exact Or.inr (by omega)
        · rw [h2, hm] at hdm; omega
      · intro hor
        rcases hor with h1 | h2
        · rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        · have heq : x + y = b + (b - 1) := by omega
          rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
    by_cases hxm1 : x = b - 1
    · rw [hxm1, ite_true_rw rfl]
      have hfc :
          (List.range (b + 1)).filter (fun y => decide ((b - 1 + y) % b = b - 1)) =
          (List.range (b + 1)).filter (fun y => decide (y = 0 ∨ y = b)) := by
        apply List.filter_congr
        intro y hy
        have hyle : y ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hy)
        have hiff := hmod_iff y hyle
        rw [hxm1] at hiff
        by_cases hy0b : y = 0 ∨ y = b
        · rw [decide_eq_true (hiff.mpr (by rcases hy0b with rfl | rfl <;> omega)),
              decide_eq_true hy0b]
        · rw [decide_eq_false (by intro hm; apply hy0b; rcases hiff.mp hm with h1 | h2 <;> omega),
              decide_eq_false hy0b]
      rw [hfc]
      exact filter_range_pair (by omega) (Nat.lt_succ_self b) (by omega)
    · rw [ite_false_rw hxm1]
      by_cases hxb : x = b
      · rw [hxb]
        have hfc :
            (List.range (b + 1)).filter (fun y => decide ((b + y) % b = b - 1)) =
            (List.range (b + 1)).filter (fun y => decide (y = b - 1)) := by
          apply List.filter_congr
          intro y hy
          have hyle : y ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hy)
          have hiff := hmod_iff y hyle
          rw [hxb] at hiff
          by_cases hyb1 : y = b - 1
          · rw [decide_eq_true (hiff.mpr (Or.inr (by omega))), decide_eq_true hyb1]
          · rw [decide_eq_false (by intro hm; apply hyb1; rcases hiff.mp hm with h1 | h2 <;> omega),
                decide_eq_false hyb1]
        rw [hfc]
        exact filter_range_singleton (by omega)
      · have hxlt : x < b - 1 := by omega
        have hfc :
            (List.range (b + 1)).filter (fun y => decide ((x + y) % b = b - 1)) =
            (List.range (b + 1)).filter (fun y => decide (y = b - 1 - x)) := by
          apply List.filter_congr
          intro y hy
          have hyle : y ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hy)
          have hiff := hmod_iff y hyle
          by_cases hyc : y = b - 1 - x
          · rw [decide_eq_true (hiff.mpr (Or.inl (by omega))), decide_eq_true hyc]
          · rw [decide_eq_false (by intro hm; apply hyc; rcases hiff.mp hm with h1 | h2 <;> omega),
                decide_eq_false hyc]
        rw [hfc]
        exact filter_range_singleton (by omega)
  rw [flatMap_length_sum]
  have houter :
      (List.range (b + 1)).map (fun x =>
        ((List.range (b + 1)).flatMap fun y =>
         (List.range (b + 1)).flatMap fun x' =>
         (List.range (b + 1)).filter fun y' => decide (b < yupanaStep b x y x' y')).length) =
      (List.range (b + 1)).map (fun x => if x = b - 1 then 2 else 1) := by
    apply List.map_congr_left
    intro x hx
    rw [flatMap_length_sum]
    exact hxy x (Nat.lt_succ_iff.mp (List.mem_range.mp hx))
  rw [houter]
  -- Split range (b + 1) as range (b - 1) ++ [b - 1] ++ [b]
  have hrange : List.range (b + 1) = List.range (b - 1) ++ [b - 1, b] := by
    have h1 : b + 1 = (b - 1) + 1 + 1 := by omega
    conv => lhs; rw [h1, List.range_succ, List.range_succ]
    simp only [List.append_assoc]
    have h2 : (b - 1) + 1 = b := by omega
    rw [h2]; rfl
  rw [hrange, List.map_append, List.sum_append]
  have hpre : (List.range (b - 1)).map (fun x => if x = b - 1 then 2 else 1) =
              (List.range (b - 1)).map (fun _ => 1) := by
    apply List.map_congr_left
    intro x hx
    have hlt := List.mem_range.mp hx
    exact ite_false_rw (by omega)
  rw [hpre, sum_map_const, List.length_range, Nat.mul_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte]
  rw [ite_false_rw (show b ≠ b - 1 by omega)]
  omega

/-- Decimal corollary (`b = 10`): `{0..10}` fails on exactly `12` quadruples, while `{0..11}`
    closes for this defined local model; no historical equivalence is claimed. -/
theorem yupana_decimal_ten_fails_twelve :
    yupanaFailCount 10 10 = 12 ∧ YupanaClosed 10 11 ∧ ¬ YupanaClosed 10 10 :=
  ⟨yupana_exact_fail_count_at_eq_radix (by omega),
   yupana_closed_of_ge_three_and_ge_succ (by omega) (by omega),
   yupana_fails_at_eq_radix (by omega)⟩

/-- Universal Failure Below Radix: for EVERY `b >= 2` and `1 <= D <= b`, closure FAILS. -/
theorem yupana_fails_of_le_radix {b D : Nat} (hb : 2 ≤ b) (hD1 : 1 ≤ D) (hDb : D ≤ b) :
    ¬ YupanaClosed b D := by
  intro hcl
  by_cases hlt : D + 1 < b
  · -- x = D, y = 1, x' = 0, y' = 0 gives z = D + 1 > D
    have hz := hcl D 1 0 0 (Nat.le_refl D) hD1 (Nat.zero_le D) (Nat.zero_le D)
    unfold yupanaStep yupanaInterim yupanaCarry at hz
    rw [Nat.mod_eq_of_lt hlt, Nat.add_zero, Nat.zero_div] at hz
    omega
  · by_cases heq1 : D = b - 1
    · -- x = D, y = 0, x' = D, y' = D gives r = D and q' = (2b-2)/b >= 1, so z >= D + 1
      have hz := hcl D 0 D D (Nat.le_refl D) (Nat.zero_le D) (Nat.le_refl D) (Nat.le_refl D)
      unfold yupanaStep yupanaInterim yupanaCarry at hz
      have hr : (D + 0) % b = D := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
      have hq : 1 ≤ (D + D) / b := by
        have hge : b ≤ D + D := by omega
        exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      rw [hr] at hz
      omega
    · -- D = b
      have hDb_eq : D = b := by omega
      have hz := hcl (b - 1) 0 b b (by omega) (Nat.zero_le D) (by omega) (by omega)
      unfold yupanaStep yupanaInterim yupanaCarry at hz
      have hr : (b - 1 + 0) % b = b - 1 := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
      have hq : (b + b) / b = 2 := by
        have h2b : b + b = 2 * b := by omega
        rw [h2b]; exact Nat.mul_div_cancel 2 (by omega)
      rw [hr, hq] at hz
      omega

/-- Universal Binary Impossibility (`b = 2`): for EVERY `D >= 1`, unsigned 2-step local
    binary addition over `{0..D}` FAILS, hitting `z = D + 1 > D` at `(1, 0, D, D)`. -/
theorem yupana_binary_witness (D : Nat) :
    yupanaStep 2 1 0 D D = D + 1 := by
  unfold yupanaStep yupanaInterim yupanaCarry
  have h1 : (1 + 0) % 2 = 1 := rfl
  have h2 : (D + D) / 2 = D := by
    have : D + D = D * 2 := by omega
    rw [this]; exact Nat.mul_div_cancel D (by omega)
  rw [h1, h2]
  omega

theorem yupana_binary_impossibility {D : Nat} (hD : 1 ≤ D) :
    ¬ YupanaClosed 2 D := by
  intro hcl
  have hz := hcl 1 0 D D hD (Nat.zero_le D) (Nat.le_refl D) (Nat.le_refl D)
  rw [yupana_binary_witness D] at hz
  omega

/-- Binary maximal output equals `D + 1` for every `D >= 1`. -/
theorem yupana_binary_max_output {D x y x' y' : Nat}
    (hx' : x' ≤ D) (hy' : y' ≤ D) :
    yupanaStep 2 x y x' y' ≤ D + 1 := by
  unfold yupanaStep yupanaInterim yupanaCarry
  have hr : (x + y) % 2 ≤ 1 := by omega
  have hq : (x' + y') / 2 ≤ D := by omega
  omega

/-- Master Universal Radix-b Carry-Free Closure Dichotomy (all `b >= 2`, all `D >= 1`):
    `YupanaClosed b D <-> b >= 3 /\ D >= b + 1`. -/
theorem yupana_universal_closure_dichotomy {b D : Nat} (hb : 2 ≤ b) (hD : 1 ≤ D) :
    YupanaClosed b D ↔ (3 ≤ b ∧ b + 1 ≤ D) := by
  constructor
  · intro hcl
    have hb3 : 3 ≤ b := by
      by_cases hb2 : b = 2
      · subst hb2; exact absurd hcl (yupana_binary_impossibility hD)
      · omega
    have hDsucc : b + 1 ≤ D := by
      apply Classical.byContradiction
      intro hnot
      exact yupana_fails_of_le_radix hb hD (by omega) hcl
    exact ⟨hb3, hDsucc⟩
  · rintro ⟨hb3, hDsucc⟩
    exact yupana_closed_of_ge_three_and_ge_succ hb3 hDsucc

/-- Positional value of a length-`L` radix-`b` digit word (LSB-first). -/
def radixVal (b : Nat) : (L : Nat) → (Fin L → Nat) → Nat
  | 0, _ => 0
  | L + 1, a => a ⟨0, Nat.zero_lt_succ L⟩ + b * radixVal b L (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Parallel 2-step local addition of two length-`L` words producing a length-`L + 1` word
    with carry-propagation radius `<= 1` (digit `i` depends ONLY on columns `i` and `i - 1`). -/
def yupanaWordAdd (b : Nat) (L : Nat) (a c : Fin L → Nat) (i : Fin (L + 1)) : Nat :=
  let r := if hi : i.val < L then yupanaInterim b (a ⟨i.val, hi⟩) (c ⟨i.val, hi⟩) else 0
  let q := match i with
    | ⟨0, _⟩ => 0
    | ⟨k + 1, hk⟩ => yupanaCarry b (a ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
                                   (c ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
  r + q

/-- Exact Positional Value Preservation of Parallel 2-Step Yupana Word Addition (all `b >= 1`, all `L`). -/
theorem yupana_word_add_exact (b : Nat) (L : Nat) (a c : Fin L → Nat) :
    radixVal b (L + 1) (yupanaWordAdd b L a c) = radixVal b L a + radixVal b L c := by
  induction L with
  | zero =>
    simp [radixVal, yupanaWordAdd]
  | succ k ih =>
    let a0 := a ⟨0, Nat.zero_lt_succ k⟩
    let c0 := c ⟨0, Nat.zero_lt_succ k⟩
    let atail : Fin k → Nat := fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let ctail : Fin k → Nat := fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hsplit :
        radixVal b (k + 1) (fun i => yupanaWordAdd b (k + 1) a c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        yupanaCarry b a0 c0 + radixVal b (k + 1) (yupanaWordAdd b k atail ctail) := by
      cases k with
      | zero =>
        simp [radixVal, yupanaWordAdd, a0, c0]
      | succ k' =>
        have htail_eq :
            (fun i : Fin (k' + 1) =>
              yupanaWordAdd b (k' + 2) a c ⟨i.val + 1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩) =
            (fun i : Fin (k' + 1) =>
              yupanaWordAdd b (k' + 1) atail ctail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
          funext ⟨j, hj⟩
          unfold yupanaWordAdd
          by_cases hjlt : j + 1 < k' + 1
          · have hjlt2 : j + 1 + 1 < k' + 2 := Nat.succ_lt_succ hjlt
            rw [dite_pos_rw hjlt2, dite_pos_rw hjlt]
          · have hjlt2 : ¬ (j + 1 + 1 < k' + 2) := fun h => hjlt (Nat.lt_of_succ_lt_succ h)
            rw [dite_neg_rw hjlt2, dite_neg_rw hjlt]
        have hhead1 :
            yupanaWordAdd b (k' + 2) a c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (k' + 1))⟩ =
            yupanaInterim b (a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k')⟩)
                            (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k')⟩) +
            yupanaCarry b a0 c0 := by
          unfold yupanaWordAdd
          rw [dite_pos_rw (Nat.succ_lt_succ (Nat.zero_lt_succ k'))]
        have hhead2 :
            yupanaWordAdd b (k' + 1) atail ctail ⟨0, Nat.zero_lt_succ (k' + 1)⟩ =
            yupanaInterim b (a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k')⟩)
                            (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k')⟩) := by
          unfold yupanaWordAdd
          rw [dite_pos_rw (Nat.zero_lt_succ k')]
          exact Nat.add_zero _
        conv => lhs; unfold radixVal
        conv => rhs; arg 2; unfold radixVal
        dsimp only
        rw [hhead1, hhead2, htail_eq]
        omega
    change yupanaWordAdd b (k + 1) a c ⟨0, Nat.zero_lt_succ (k + 1)⟩ +
           b * radixVal b (k + 1) (fun i => yupanaWordAdd b (k + 1) a c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
           (a0 + b * radixVal b k atail) + (c0 + b * radixVal b k ctail)
    have hz0 : yupanaWordAdd b (k + 1) a c ⟨0, Nat.zero_lt_succ (k + 1)⟩ = yupanaInterim b a0 c0 := by
      unfold yupanaWordAdd
      rw [dite_pos_rw (Nat.zero_lt_succ k)]
      exact Nat.add_zero _
    rw [hz0, hsplit, ih atail ctail]
    have hdm : b * yupanaCarry b a0 c0 + yupanaInterim b a0 c0 = a0 + c0 :=
      Nat.div_add_mod (a0 + c0) b
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- Exact Locality Radius `<= 1`: modifying input digits outside `{i, i - 1}` leaves output digit `i`
    completely unchanged. -/
theorem yupana_word_add_radius_one (b L : Nat) (a1 c1 a2 c2 : Fin L → Nat) (i : Fin (L + 1))
    (hcur : ∀ hi : i.val < L, a1 ⟨i.val, hi⟩ = a2 ⟨i.val, hi⟩ ∧ c1 ⟨i.val, hi⟩ = c2 ⟨i.val, hi⟩)
    (hprev : ∀ (k : Nat) (hk : k < L), i.val = k + 1 →
      a1 ⟨k, hk⟩ = a2 ⟨k, hk⟩ ∧ c1 ⟨k, hk⟩ = c2 ⟨k, hk⟩) :
    yupanaWordAdd b L a1 c1 i = yupanaWordAdd b L a2 c2 i := by
  unfold yupanaWordAdd
  have hr :
      (if hi : i.val < L then yupanaInterim b (a1 ⟨i.val, hi⟩) (c1 ⟨i.val, hi⟩) else 0) =
      (if hi : i.val < L then yupanaInterim b (a2 ⟨i.val, hi⟩) (c2 ⟨i.val, hi⟩) else 0) := by
    by_cases hi : i.val < L
    · rw [dite_pos_rw hi, dite_pos_rw hi, (hcur hi).1, (hcur hi).2]
    · rw [dite_neg_rw hi, dite_neg_rw hi]
  rw [hr]
  cases i with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ k =>
      have hk : k < L := Nat.lt_of_succ_lt_succ hv
      have hp := hprev k hk rfl
      dsimp only
      rw [hp.1, hp.2]

/-- Illustrative weights `{1, 2, 3, 5}`: subset sum of a 4-bit mask `m < 16`. -/
def guamanPomaVal (m : Nat) : Nat :=
  (if m % 2 = 1 then 1 else 0) +
  (if (m / 2) % 2 = 1 then 2 else 0) +
  (if (m / 4) % 2 = 1 then 3 else 0) +
  (if (m / 8) % 2 = 1 then 5 else 0)

/-- Illustrative `{1, 2, 3, 5}` subset-sum completeness:
    the 16 binary masks hit every integer in `{0..11}` (`1+2+3+5 = 11 = D_min(10)`),
    miss `12`, and have exactly `4` colliding values `{3, 5, 6, 8}`. -/
theorem guaman_poma_1235_completeness :
    (∀ v : Nat, v ≤ 11 → ∃ m : Nat, m < 16 ∧ guamanPomaVal m = v) ∧
    (∀ m : Nat, m < 16 → guamanPomaVal m ≤ 11) ∧
    (guamanPomaVal 15 = 11) ∧
    (guamanPomaVal 4 = 3 ∧ guamanPomaVal 3 = 3) ∧
    (guamanPomaVal 8 = 5 ∧ guamanPomaVal 6 = 5) ∧
    (guamanPomaVal 9 = 6 ∧ guamanPomaVal 7 = 6) ∧
    (guamanPomaVal 12 = 8 ∧ guamanPomaVal 11 = 8) := by
  refine ⟨?_, ?_, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro v hv
    match v with
    | 0 => exact ⟨0, by omega, rfl⟩
    | 1 => exact ⟨1, by omega, rfl⟩
    | 2 => exact ⟨2, by omega, rfl⟩
    | 3 => exact ⟨4, by omega, rfl⟩
    | 4 => exact ⟨5, by omega, rfl⟩
    | 5 => exact ⟨8, by omega, rfl⟩
    | 6 => exact ⟨9, by omega, rfl⟩
    | 7 => exact ⟨10, by omega, rfl⟩
    | 8 => exact ⟨12, by omega, rfl⟩
    | 9 => exact ⟨13, by omega, rfl⟩
    | 10 => exact ⟨14, by omega, rfl⟩
    | 11 => exact ⟨15, by omega, rfl⟩
    | n + 12 => omega
  · intro m hm
    unfold guamanPomaVal
    split <;> split <;> split <;> split <;> omega

/-- Binary CMOS Escape (3:2 Carry-Save Compressor): reducing 3 binary bits `(x, y, z)` to
    `(sum, carry)` in `{0, 1}^2` satisfies `x + y + z = sum + 2 * carry` with zero carry ripple. -/
theorem binary_csa_3to2_exact (x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    let s := (x + y + z) % 2
    let c := (x + y + z) / 2
    s ≤ 1 ∧ c ≤ 1 ∧ x + y + z = s + 2 * c := by
  intro s c
  omega

-- ============================================================================
-- Section 7: Pillar A3 — Bijection Orbit Dimension, Chokwe Sona Plait Theorem,
--            and Universal Bare-Grid gcd(m, n) Torus Unfolding
-- ============================================================================

/-- Bijection predicate on `Fin N` witnessed by an explicit inverse. -/
def IsBij {N : Nat} (pi piInv : Fin N → Fin N) : Prop :=
  (∀ x : Fin N, piInv (pi x) = x) ∧ (∀ x : Fin N, pi (piInv x) = x)

def iterFin {N : Nat} (pi : Fin N → Fin N) : Nat → Fin N → Fin N
  | 0, x => x
  | k + 1, x => pi (iterFin pi k x)

theorem iterFin_add {N : Nat} (pi : Fin N → Fin N) (a b : Nat) (x : Fin N) :
    iterFin pi (a + b) x = iterFin pi a (iterFin pi b x) := by
  induction a with
  | zero => simp [iterFin]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [iterFin, ih]

theorem iterFin_comm_step {N : Nat} (pi : Fin N → Fin N) (k : Nat) (x : Fin N) :
    iterFin pi k (pi x) = pi (iterFin pi k x) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterFin, ih]

theorem iterFin_inv_cancel {N : Nat} {pi piInv : Fin N → Fin N} (h : IsBij pi piInv)
    (k : Nat) (x : Fin N) : iterFin piInv k (iterFin pi k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [iterFin]
    rw [← iterFin_comm_step piInv, h.1, ih]

/-- Finite pigeonhole principle on `Fin N`: every map `Fin (N + 1) -> Fin N` collides. -/
theorem fin_pigeonhole {N : Nat} (g : Fin (N + 1) → Fin N) :
    ∃ i j : Fin (N + 1), i.val < j.val ∧ g i = g j := by
  have hnotinj : ¬ (∀ i j : Fin (N + 1), g i = g j → i = j) := by
    intro hinj
    have hnod : ((allFin (N + 1)).map g).Nodup := nodup_map_of_inj hinj (allFin_nodup (N + 1))
    have hle := nodup_length_le_of_subset hnod (fun y _ => allFin_mem y)
    rw [List.length_map, allFin_length, allFin_length] at hle
    omega
  have hex : ∃ i : Fin (N + 1), ∃ j : Fin (N + 1), g i = g j ∧ i ≠ j := by
    apply Classical.byContradiction
    intro hno
    apply hnotinj
    intro i j hij
    apply Classical.byContradiction
    intro hne
    exact hno ⟨i, j, hij, hne⟩
  rcases hex with ⟨i, j, hij, hne⟩
  have hvalne : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  by_cases hlt : i.val < j.val
  · exact ⟨i, j, hlt, hij⟩
  · exact ⟨j, i, by omega, hij.symm⟩

/-- Every element in a finite bijection `pi : Fin N -> Fin N` has positive period `1 <= p <= N`. -/
theorem bij_orbit_period {N : Nat} {pi piInv : Fin N → Fin N} (h : IsBij pi piInv) (x : Fin N) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ N ∧ iterFin pi p x = x := by
  rcases fin_pigeonhole (fun k : Fin (N + 1) => iterFin pi k.val x) with ⟨i, j, hij, heq⟩
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  have hsplit : j.val = i.val + (j.val - i.val) := by omega
  rw [hsplit, iterFin_add] at heq
  have hcancel := congrArg (iterFin piInv i.val) heq
  rw [iterFin_inv_cancel h, iterFin_inv_cancel h] at hcancel
  exact hcancel.symm

theorem iterFin_period_mul {N : Nat} {pi : Fin N → Fin N} {p : Nat} {x : Fin N}
    (hp : iterFin pi p x = x) (q : Nat) : iterFin pi (q * p) x = x := by
  induction q with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul, iterFin_add, hp, ih]

theorem bij_orbit_reduce_lt {N : Nat} {pi piInv : Fin N → Fin N} (h : IsBij pi piInv)
    (x : Fin N) (k : Nat) : ∃ r : Nat, r < N ∧ iterFin pi k x = iterFin pi r x := by
  rcases bij_orbit_period h x with ⟨p, hp1, hpN, hpx⟩
  refine ⟨k % p, Nat.lt_of_lt_of_le (Nat.mod_lt k (by omega)) hpN, ?_⟩
  have hdm : (k / p) * p + k % p = k := by
    have := Nat.div_add_mod k p; rw [Nat.mul_comm] at this; exact this
  conv => lhs; rw [← hdm, Nat.add_comm, iterFin_add, iterFin_period_mul hpx]

theorem bij_orbit_symm {N : Nat} {pi piInv : Fin N → Fin N} (h : IsBij pi piInv)
    {x y : Fin N} {k : Nat} (hk : iterFin pi k x = y) :
    ∃ k' : Nat, k' < N ∧ iterFin pi k' y = x := by
  rcases bij_orbit_period h x with ⟨p, hp1, hpN, hpx⟩
  let r := k % p
  have hrlt : r < p := Nat.mod_lt k (by omega)
  have hry : iterFin pi r x = y := by
    have hdm : (k / p) * p + r = k := by
      have := Nat.div_add_mod k p; rw [Nat.mul_comm] at this; exact this
    rw [← hk, ← hdm, Nat.add_comm, iterFin_add, iterFin_period_mul hpx]
  by_cases hr0 : r = 0
  · refine ⟨0, by omega, ?_⟩
    rw [← hry, hr0]; rfl
  · refine ⟨p - r, by omega, ?_⟩
    rw [← hry, ← iterFin_add]
    have hsum : p - r + r = p := by omega
    rw [hsum, hpx]

/-- Subspace of `pi`-invariant F_2-valued functions on `Fin N`. -/
def fixSub {N : Nat} (pi : Fin N → Fin N) : Subspace N where
  mem := fun f => ∀ x : Fin N, f (pi x) = f x
  dec := fun f => @decForallFin N (fun x => f (pi x) = f x) (fun _ => inferInstance)
  zero_mem := fun _ => rfl
  add_mem := fun {f g} hf hg x => by show f (pi x) + g (pi x) = f x + g x; rw [hf x, hg x]

theorem fixSub_iter {N : Nat} {pi : Fin N → Fin N} {f : Vec N} (hf : (fixSub pi).mem f)
    (k : Nat) (x : Fin N) : f (iterFin pi k x) = f x := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterFin]; rw [hf, ih]

/-- Canonical minimum-index representative of an orbit of `pi : Fin N -> Fin N`. -/
def isCycleRep {N : Nat} (pi : Fin N → Fin N) (x : Fin N) : Bool :=
  (allFin N).all (fun k => decide (x.val ≤ (iterFin pi k.val x).val))

def cycleReps {N : Nat} (pi : Fin N → Fin N) : List (Fin N) :=
  (allFin N).filter (isCycleRep pi)

/-- Exact number of disjoint orbits (cycles) of `pi : Fin N -> Fin N`. -/
def numCycles {N : Nat} (pi : Fin N → Fin N) : Nat := (cycleReps pi).length

theorem isCycleRep_iff {N : Nat} {pi piInv : Fin N → Fin N} (h : IsBij pi piInv) (x : Fin N) :
    isCycleRep pi x = true ↔ ∀ k : Nat, x.val ≤ (iterFin pi k x).val := by
  unfold isCycleRep
  rw [List.all_eq_true]
  constructor
  · intro hall k
    rcases bij_orbit_reduce_lt h x k with ⟨r, hrN, heq⟩
    rw [heq]
    exact of_decide_eq_true (hall ⟨r, hrN⟩ (allFin_mem ⟨r, hrN⟩))
  · intro hall k _
    exact decide_eq_true (hall k.val)

theorem exists_unique_cycleRep {N : Nat} {pi piInv : Fin N → Fin N} (h : IsBij pi piInv)
    (x : Fin N) :
    ∃ r : Fin N, (∃ k : Nat, iterFin pi k x = r) ∧ isCycleRep pi r = true ∧
      ∀ r' : Fin N, (∃ k : Nat, iterFin pi k x = r') → isCycleRep pi r' = true → r' = r := by
  -- Strong induction on the minimum reachable value `v` in the orbit of `x`
  have hex_min : ∃ v : Nat,
      (∃ r : Fin N, r.val = v ∧ ∃ k : Nat, iterFin pi k x = r) ∧
      ∀ r' : Fin N, (∃ k : Nat, iterFin pi k x = r') → v ≤ r'.val := by
    suffices aux : ∀ b : Nat, (∃ r : Fin N, r.val ≤ b ∧ ∃ k : Nat, iterFin pi k x = r) →
        ∃ v : Nat,
          (∃ r : Fin N, r.val = v ∧ ∃ k : Nat, iterFin pi k x = r) ∧
          ∀ r' : Fin N, (∃ k : Nat, iterFin pi k x = r') → v ≤ r'.val by
      exact aux x.val ⟨x, Nat.le_refl _, 0, rfl⟩
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hex
      letI : DecidablePred (fun r : Fin N => r.val < b ∧ ∃ k : Fin N, iterFin pi k.val x = r) :=
        fun r => @instDecidableAnd _ _ inferInstance
          (@decExistsFin N (fun k => iterFin pi k.val x = r) (fun _ => inferInstance))
      cases decExistsFin (fun r : Fin N => r.val < b ∧ ∃ k : Fin N, iterFin pi k.val x = r) with
      | isTrue hlt =>
        rcases hlt with ⟨r0, hr0lt, k0, hk0⟩
        exact ih r0.val hr0lt ⟨r0, Nat.le_refl _, k0.val, hk0⟩
      | isFalse hnone =>
        rcases hex with ⟨r, hrle, k, hk⟩
        have hr_eq : r.val = b := by
          apply Classical.byContradiction
          intro hne
          rcases bij_orbit_reduce_lt h x k with ⟨k', hk'N, hkeq⟩
          rw [hkeq] at hk
          exact hnone ⟨r, by omega, ⟨k', hk'N⟩, hk⟩
        refine ⟨b, ⟨r, hr_eq, k, hk⟩, ?_⟩
        intro r' ⟨k', hk'⟩
        apply Classical.byContradiction
        intro hnot
        rcases bij_orbit_reduce_lt h x k' with ⟨k'', hk''N, hkeq⟩
        rw [hkeq] at hk'
        exact hnone ⟨r', by omega, ⟨k'', hk''N⟩, hk'⟩
  rcases hex_min with ⟨v, ⟨r, hrv, kr, hkr⟩, hmin⟩
  have hr_rep : isCycleRep pi r = true := by
    rw [isCycleRep_iff h]
    intro k
    rw [hrv]
    exact hmin (iterFin pi k r) ⟨k + kr, by rw [iterFin_add, hkr]⟩
  refine ⟨r, ⟨kr, hkr⟩, hr_rep, ?_⟩
  intro r' ⟨kr', hkr'⟩ hr'_rep
  have hle1 : r.val ≤ r'.val := by rw [hrv]; exact hmin r' ⟨kr', hkr'⟩
  rcases bij_orbit_symm h hkr' with ⟨kb, _, hkb⟩
  have hreach : iterFin pi (kr + kb) r' = r := by rw [iterFin_add, hkb, hkr]
  have hle2 : r'.val ≤ r.val := by
    rw [← hreach]
    exact (isCycleRep_iff h r').mp hr'_rep (kr + kb)
  exact Fin.ext (by omega)

/-- Find the index of an element in a `Nodup` list. -/
private def findIdxIn {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, h => absurd h List.not_mem_nil
  | a :: t, x, h =>
    if hax : a = x then ⟨0, Nat.zero_lt_succ t.length⟩
    else
      have hx : x ∈ t := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ ht => exact ht
      let idx := findIdxIn t x hx
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private theorem get_findIdxIn {α : Type} [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l) :
    l.get (findIdxIn l x hx) = x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a t ih =>
    unfold findIdxIn
    by_cases hax : a = x
    · rw [dite_pos_rw hax]; exact hax
    · rw [dite_neg_rw hax]
      exact ih _

private theorem findIdxIn_eq_of_eq {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x = y) : findIdxIn l x hx = findIdxIn l y hy := by
  subst hxy; rfl

private theorem findIdxIn_get {α : Type} [DecidableEq α] {l : List α} (hnod : l.Nodup)
    (i : Fin l.length) (hmem : l.get i ∈ l) :
    findIdxIn l (l.get i) hmem = i := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rcases List.nodup_cons.mp hnod with ⟨ha, ht⟩
    cases i with
    | mk v hv =>
      cases v with
      | zero =>
        unfold findIdxIn
        dsimp only [List.get]
        rw [dite_pos_rw rfl]
      | succ v' =>
        have hne : a ≠ (a :: t).get ⟨v' + 1, hv⟩ := by
          intro heq
          have hmemt : t.get ⟨v', Nat.lt_of_succ_lt_succ hv⟩ ∈ t := List.get_mem t _
          exact ha (heq ▸ hmemt)
        unfold findIdxIn
        rw [dite_neg_rw hne]
        apply Fin.ext
        have hsub := ih ht ⟨v', Nat.lt_of_succ_lt_succ hv⟩ (List.get_mem t _)
        exact congrArg (fun j : Fin t.length => j.val + 1) hsub

/-- Universal Bijection Orbit-Dimension Theorem: for EVERY bijection `pi : Fin N -> Fin N`,
    `dim_F2(Fix(pi)) = numCycles(pi)`. -/
theorem dim_fixSub_eq_numCycles {N : Nat} {pi piInv : Fin N → Fin N} (h : IsBij pi piInv) :
    dim (fixSub pi) = numCycles pi := by
  let minR : Fin N → Fin N := fun x => Classical.choose (exists_unique_cycleRep h x)
  have hminR_reach : ∀ x, ∃ k, iterFin pi k x = minR x :=
    fun x => (Classical.choose_spec (exists_unique_cycleRep h x)).1
  have hminR_rep : ∀ x, isCycleRep pi (minR x) = true :=
    fun x => (Classical.choose_spec (exists_unique_cycleRep h x)).2.1
  have hminR_uniq : ∀ x r', (∃ k, iterFin pi k x = r') → isCycleRep pi r' = true → r' = minR x :=
    fun x => (Classical.choose_spec (exists_unique_cycleRep h x)).2.2
  have hminR_step : ∀ x, minR (pi x) = minR x := by
    intro x
    apply hminR_uniq x (minR (pi x))
    · rcases hminR_reach (pi x) with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [iterFin_add]
      exact hk
    · exact hminR_rep (pi x)
  have hminR_mem : ∀ x, minR x ∈ cycleReps pi := fun x =>
    List.mem_filter.mpr ⟨allFin_mem (minR x), hminR_rep x⟩
  have hreps_nodup : (cycleReps pi).Nodup := nodup_filter_of_nodup (allFin_nodup N)
  have hdim : dim (fixSub pi) = dim (topSub (numCycles pi)) := by
    let fwd : Vec N → Vec (numCycles pi) := fun f i => f ((cycleReps pi).get i)
    let bwd : Vec (numCycles pi) → Vec N := fun a x => a (findIdxIn (cycleReps pi) (minR x) (hminR_mem x))
    apply dim_eq_of_bij fwd bwd
    · intro _ _; trivial
    · intro a _ x
      show a (findIdxIn (cycleReps pi) (minR (pi x)) (hminR_mem (pi x))) =
           a (findIdxIn (cycleReps pi) (minR x) (hminR_mem x))
      rw [findIdxIn_eq_of_eq (hminR_mem (pi x)) (hminR_mem x) (hminR_step x)]
    · intro f hf
      funext x
      show f ((cycleReps pi).get (findIdxIn (cycleReps pi) (minR x) (hminR_mem x))) = f x
      rw [get_findIdxIn]
      rcases hminR_reach x with ⟨k, hk⟩
      rw [← hk]
      exact fixSub_iter hf k x
    · intro a _
      funext i
      show a (findIdxIn (cycleReps pi) (minR ((cycleReps pi).get i)) (hminR_mem _)) = a i
      have hrep_i : isCycleRep pi ((cycleReps pi).get i) = true :=
        (List.mem_filter.mp (List.get_mem (cycleReps pi) i)).2
      have hmin_eq : minR ((cycleReps pi).get i) = (cycleReps pi).get i :=
        (hminR_uniq ((cycleReps pi).get i) ((cycleReps pi).get i) ⟨0, rfl⟩ hrep_i).symm
      rw [findIdxIn_eq_of_eq (hminR_mem _) (List.get_mem (cycleReps pi) i) hmin_eq,
          findIdxIn_get hreps_nodup i (List.get_mem (cycleReps pi) i)]
  rw [dim_top] at hdim
  exact hdim

/-- Fast `O(N)` single-cycle test for any bijection on `Fin N` (`N >= 1`). -/
def isSingleCycleLoop {N : Nat} (pi : Fin N → Fin N) (target : Fin N) : Nat → Fin N → Bool
  | 0, cur => decide (cur = target)
  | k + 1, cur =>
    if cur = target then false
    else isSingleCycleLoop pi target k (pi cur)

def isSingleCycle {N : Nat} (hN : 0 < N) (pi : Fin N → Fin N) : Bool :=
  isSingleCycleLoop pi ⟨0, hN⟩ (N - 1) (pi ⟨0, hN⟩)

private theorem isSingleCycleLoop_iff {N : Nat} (pi : Fin N → Fin N) (target : Fin N) :
    ∀ (steps : Nat) (cur : Fin N),
      isSingleCycleLoop pi target steps cur = true ↔
      (∀ j : Nat, j < steps → iterFin pi j cur ≠ target) ∧ iterFin pi steps cur = target := by
  intro steps
  induction steps with
  | zero =>
    intro cur
    simp only [isSingleCycleLoop, iterFin, decide_eq_true_eq]
    exact ⟨fun h => ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), h⟩, fun h => h.2⟩
  | succ s ih =>
    intro cur
    simp only [isSingleCycleLoop]
    by_cases hct : cur = target
    · rw [ite_true_rw hct]
      constructor
      · intro h; cases h
      · intro ⟨hno, _⟩; exact absurd hct (hno 0 (Nat.zero_lt_succ s))
    · rw [ite_false_rw hct, ih (pi cur)]
      constructor
      · rintro ⟨hno, hend⟩
        refine ⟨?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact hct
          | succ j' =>
            change pi (iterFin pi j' cur) ≠ target
            rw [← iterFin_comm_step pi j' cur]
            exact hno j' (Nat.lt_of_succ_lt_succ hj)
        · change pi (iterFin pi s cur) = target
          rw [← iterFin_comm_step pi s cur]; exact hend
      · rintro ⟨hno, hend⟩
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [iterFin_comm_step pi j cur]
          exact hno (j + 1) (Nat.succ_lt_succ hj)
        · rw [iterFin_comm_step pi s cur]; exact hend

/-- Universal Single-Cycle Soundness & Completeness:
    a bijection `pi : Fin N -> Fin N` (`N >= 1`) has `numCycles pi = 1` IFF `isSingleCycle hN pi = true`. -/
theorem isSingleCycle_iff_numCycles_eq_one {N : Nat} (hN : 0 < N) {pi piInv : Fin N → Fin N}
    (h : IsBij pi piInv) :
    isSingleCycle hN pi = true ↔ numCycles pi = 1 := by
  unfold isSingleCycle
  rw [isSingleCycleLoop_iff]
  let z0 : Fin N := ⟨0, hN⟩
  have hz0_rep : isCycleRep pi z0 = true := by
    rw [isCycleRep_iff h]; intro _; exact Nat.zero_le _
  have hz0_mem : z0 ∈ cycleReps pi := List.mem_filter.mpr ⟨allFin_mem z0, hz0_rep⟩
  have hstep_iff :
      ((∀ j : Nat, j < N - 1 → iterFin pi j (pi z0) ≠ z0) ∧ iterFin pi (N - 1) (pi z0) = z0) ↔
      ((∀ k : Nat, 1 ≤ k → k < N → iterFin pi k z0 ≠ z0) ∧ iterFin pi N z0 = z0) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k hk1 hkN => ?_, ?_⟩
      · have heq : k = (k - 1) + 1 := by omega
        have hk_eq : iterFin pi k z0 = iterFin pi (k - 1) (pi z0) := by
          rw [congrArg (fun t => iterFin pi t z0) heq]
          exact (iterFin_comm_step pi (k - 1) z0).symm
        rw [hk_eq]
        exact h1 (k - 1) (by omega)
      · have hN_eq : iterFin pi N z0 = iterFin pi (N - 1) (pi z0) := by
          rw [congrArg (fun t => iterFin pi t z0) (show N = (N - 1) + 1 by omega)]
          exact (iterFin_comm_step pi (N - 1) z0).symm
        rw [hN_eq]; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [iterFin_comm_step pi j z0]; exact h1 (j + 1) (by omega) (by omega)
      · rw [iterFin_comm_step pi (N - 1) z0]
        change iterFin pi ((N - 1) + 1) z0 = z0
        rw [congrArg (fun t => iterFin pi t z0) (show (N - 1) + 1 = N by omega)]
        exact h2
  rw [hstep_iff]
  constructor
  · rintro ⟨hno, hend⟩
    have hinj : ∀ i j : Fin N, iterFin pi i.val z0 = iterFin pi j.val z0 → i = j := by
      intro i j hij
      apply Fin.ext
      apply Classical.byContradiction
      intro hne
      by_cases hlt : i.val < j.val
      · have hsplit : j.val = i.val + (j.val - i.val) := by omega
        rw [hsplit, iterFin_add] at hij
        have hc := congrArg (iterFin piInv i.val) hij
        rw [iterFin_inv_cancel h, iterFin_inv_cancel h] at hc
        exact hno (j.val - i.val) (by omega) (by omega) hc.symm
      · have hsplit : i.val = j.val + (i.val - j.val) := by omega
        rw [hsplit, iterFin_add] at hij
        have hc := congrArg (iterFin piInv j.val) hij
        rw [iterFin_inv_cancel h, iterFin_inv_cancel h] at hc
        exact hno (i.val - j.val) (by omega) (by omega) hc
    have hnod : ((allFin N).map (fun k : Fin N => iterFin pi k.val z0)).Nodup :=
      nodup_map_of_inj hinj (allFin_nodup N)
    have hlen : ((allFin N).map (fun k : Fin N => iterFin pi k.val z0)).length = (allFin N).length := by
      rw [List.length_map]
    have hcover : ∀ x : Fin N, ∃ k : Fin N, iterFin pi k.val z0 = x := by
      intro x
      have hx := nodup_subset_eq_mem_of_length_eq hnod (fun y _ => allFin_mem y) hlen x (allFin_mem x)
      rcases List.mem_map.mp hx with ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    have hunique : ∀ r : Fin N, r ∈ cycleReps pi → r = z0 := by
      intro r hr
      have hrep : isCycleRep pi r = true := (List.mem_filter.mp hr).2
      rcases hcover r with ⟨k, hk⟩
      rcases bij_orbit_symm h hk with ⟨kb, _, hkb⟩
      have hle : r.val ≤ z0.val := by rw [← hkb]; exact (isCycleRep_iff h r).mp hrep kb
      have hz0v : z0.val = 0 := rfl
      exact Fin.ext (by omega)
    have hbij : (cycleReps pi).length = ([z0] : List (Fin N)).length := by
      apply nodup_bij_length_eq (nodup_filter_of_nodup (allFin_nodup N))
        (List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩)
        (fun _ => z0) (fun _ => z0)
      · intro _ _; exact List.Mem.head _
      · intro _ _; exact hz0_mem
      · intro r hr; exact (hunique r hr).symm
      · intro y hy; cases hy with | head => rfl | tail _ hn => cases hn
    exact hbij
  · intro h1
    have hrep_eq : ∀ r : Fin N, r ∈ cycleReps pi → r = z0 := by
      intro r hr
      apply Classical.byContradiction
      intro hne
      have hnod2 : ([r, z0] : List (Fin N)).Nodup := by
        simp [List.nodup_cons, hne]
      have hle := nodup_length_le_of_subset hnod2 (fun y hy => by
        cases hy with
        | head => exact hr
        | tail _ ht => cases ht with | head => exact hz0_mem | tail _ hn => cases hn)
      simp only [List.length_cons, List.length_nil] at hle
      change (cycleReps pi).length = 1 at h1
      omega
    rcases bij_orbit_period h z0 with ⟨p, hp1, hpN, hpx⟩
    have hcover : ∀ x : Fin N, ∃ k : Fin p, iterFin pi k.val z0 = x := by
      intro x
      rcases exists_unique_cycleRep h x with ⟨r, ⟨kr, hkr⟩, hr_rep, _⟩
      have hrz : r = z0 := hrep_eq r (List.mem_filter.mpr ⟨allFin_mem r, hr_rep⟩)
      rw [hrz] at hkr
      rcases bij_orbit_symm h hkr with ⟨kb, _, hkb⟩
      refine ⟨⟨kb % p, Nat.mod_lt kb (by omega)⟩, ?_⟩
      have hdm : (kb / p) * p + kb % p = kb := by
        have := Nat.div_add_mod kb p; rw [Nat.mul_comm] at this; exact this
      dsimp only
      conv => rhs; rw [← hkb, ← hdm, Nat.add_comm, iterFin_add, iterFin_period_mul hpx]
    have hNlep : N ≤ p := by
      have hle := nodup_length_le_of_subset (allFin_nodup N) (l2 := (allFin p).map (fun k : Fin p => iterFin pi k.val z0))
        (fun x _ => by rcases hcover x with ⟨k, hk⟩; exact List.mem_map.mpr ⟨k, allFin_mem k, hk⟩)
      rw [allFin_length, List.length_map, allFin_length] at hle
      exact hle
    have hp_eq_N : p = N := by omega
    rw [hp_eq_N] at hpx
    refine ⟨?_, hpx⟩
    intro k hk1 hkN hkx
    have hcovk : ∀ x : Fin N, ∃ j : Fin k, iterFin pi j.val z0 = x := by
      intro x
      rcases hcover x with ⟨j, hj⟩
      refine ⟨⟨j.val % k, Nat.mod_lt j.val (by omega)⟩, ?_⟩
      have hdm : (j.val / k) * k + j.val % k = j.val := by
        have := Nat.div_add_mod j.val k; rw [Nat.mul_comm] at this; exact this
      dsimp only
      conv => rhs; rw [← hj, ← hdm, Nat.add_comm, iterFin_add, iterFin_period_mul hkx]
    have hle := nodup_length_le_of_subset (allFin_nodup N) (l2 := (allFin k).map (fun j : Fin k => iterFin pi j.val z0))
      (fun x _ => by rcases hcovk x with ⟨j, hj⟩; exact List.mem_map.mpr ⟨j, allFin_mem j, hj⟩)
    rw [allFin_length, List.length_map, allFin_length] at hle
    omega

-- ----------------------------------------------------------------------------
-- Section 7B: Chokwe Sona Grid Graph, Corner-Coordinate Plait Bijection, and
--             Universal Short Exact Sequence c_P(T) = k(T) + dim(C cap C*)
-- ----------------------------------------------------------------------------

/-- Internal grid edge: horizontal `(r, c)--(r, c+1)` or vertical `(r, c)--(r+1, c)`. -/
inductive GridEdge where
  | horiz (r c : Nat) : GridEdge
  | vert (r c : Nat) : GridEdge
  deriving DecidableEq, Repr

/-- Transmitting edge subset on an `m x n` dot grid (`true` = straight crossing `X`, `false` = mirror). -/
structure GridCfg (m n : Nat) where
  hTrans : Nat → Nat → Bool
  vTrans : Nat → Nat → Bool

def bareCfg (m n : Nat) : GridCfg m n where
  hTrans := fun _ _ => true
  vTrans := fun _ _ => true

def allPossibleEdges (m n : Nat) : List GridEdge :=
  ((List.range m).flatMap fun r => (List.range (n - 1)).map fun c => GridEdge.horiz r c) ++
  ((List.range (m - 1)).flatMap fun r => (List.range n).map fun c => GridEdge.vert r c)

def cfgAllows {m n : Nat} (cfg : GridCfg m n) : GridEdge → Bool
  | .horiz r c => cfg.hTrans r c
  | .vert r c => cfg.vTrans r c

def activeEdges (m n : Nat) (cfg : GridCfg m n) : List GridEdge :=
  (allPossibleEdges m n).filter (cfgAllows cfg)

private theorem mem_allPossibleEdges_horiz {m n r c : Nat} :
    GridEdge.horiz r c ∈ allPossibleEdges m n ↔ r < m ∧ c + 1 < n := by
  unfold allPossibleEdges
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨r', hr', hc'⟩ | ⟨r', _, hc'⟩)
    · rcases List.mem_map.mp hc' with ⟨c', hc'm, heq⟩
      cases heq
      have h1 := List.mem_range.mp hr'
      have h2 := List.mem_range.mp hc'm
      exact ⟨h1, by omega⟩
    · rcases List.mem_map.mp hc' with ⟨_, _, heq⟩
      cases heq
  · rintro ⟨hr, hc⟩
    left
    exact ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩⟩

private theorem mem_allPossibleEdges_vert {m n r c : Nat} :
    GridEdge.vert r c ∈ allPossibleEdges m n ↔ r + 1 < m ∧ c < n := by
  unfold allPossibleEdges
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨_, _, hc'⟩ | ⟨r', hr', hc'⟩)
    · rcases List.mem_map.mp hc' with ⟨_, _, heq⟩
      cases heq
    · rcases List.mem_map.mp hc' with ⟨c', hc'm, heq⟩
      cases heq
      have h1 := List.mem_range.mp hr'
      have h2 := List.mem_range.mp hc'm
      exact ⟨by omega, h2⟩
  · rintro ⟨hr, hc⟩
    right
    exact ⟨r, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩

private theorem mem_activeEdges_horiz {m n r c : Nat} (cfg : GridCfg m n) :
    GridEdge.horiz r c ∈ activeEdges m n cfg ↔ r < m ∧ c + 1 < n ∧ cfg.hTrans r c = true := by
  unfold activeEdges
  rw [List.mem_filter, mem_allPossibleEdges_horiz]
  simp [cfgAllows, and_assoc]

private theorem mem_activeEdges_vert {m n r c : Nat} (cfg : GridCfg m n) :
    GridEdge.vert r c ∈ activeEdges m n cfg ↔ r + 1 < m ∧ c < n ∧ cfg.vTrans r c = true := by
  unfold activeEdges
  rw [List.mem_filter, mem_allPossibleEdges_vert]
  simp [cfgAllows, and_assoc]

private theorem range_nodup (k : Nat) : (List.range k).Nodup := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩, ?_⟩
    intro x hx y hy heq
    have h1 := List.mem_range.mp hx
    cases hy with
    | head => omega
    | tail _ hn => cases hn

private theorem allPossibleEdges_nodup (m n : Nat) : (allPossibleEdges m n).Nodup := by
  have flat_nodup : ∀ (a b : Nat) (mk : Nat → Nat → GridEdge),
      (∀ r1 c1 r2 c2, mk r1 c1 = mk r2 c2 → r1 = r2 ∧ c1 = c2) →
      ((List.range a).flatMap fun r => (List.range b).map fun c => mk r c).Nodup := by
    intro a b mk hmk
    have aux : ∀ l : List Nat, l.Nodup → (l.flatMap fun r => (List.range b).map fun c => mk r c).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.Pairwise.nil
      | cons r t ih =>
        rcases List.nodup_cons.mp hl with ⟨hr, ht⟩
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨nodup_map_of_inj (fun _ _ h => (hmk _ _ _ _ h).2) (range_nodup b), ih ht, ?_⟩
        intro x hx y hy heq
        rcases List.mem_map.mp hx with ⟨c1, _, rfl⟩
        rcases List.mem_flatMap.mp (heq ▸ hy) with ⟨r2, hr2, hc2⟩
        rcases List.mem_map.mp hc2 with ⟨c2, _, heq2⟩
        have hr_eq := (hmk r2 c2 r c1 heq2).1
        exact hr (hr_eq ▸ hr2)
    exact aux (List.range a) (range_nodup a)
  unfold allPossibleEdges
  rw [List.nodup_append]
  refine ⟨flat_nodup m (n - 1) GridEdge.horiz (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩),
          flat_nodup (m - 1) n GridEdge.vert (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩), ?_⟩
  intro x hx y hy heq
  rcases List.mem_flatMap.mp hx with ⟨_, _, hx'⟩
  rcases List.mem_map.mp hx' with ⟨_, _, rfl⟩
  rcases List.mem_flatMap.mp (heq ▸ hy) with ⟨_, _, hy'⟩
  rcases List.mem_map.mp hy' with ⟨_, _, hcon⟩
  cases hcon

private theorem activeEdges_nodup (m n : Nat) (cfg : GridCfg m n) :
    (activeEdges m n cfg).Nodup :=
  nodup_filter_of_nodup (allPossibleEdges_nodup m n)

private theorem cell_lt_mul {m n r c : Nat} (hr : r < m) (hc : c < n) : r * n + c < m * n := by
  have h1 : (r + 1) * n ≤ m * n := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at h1
  omega

/-- Finite graph `T` associated with a transmitting configuration `cfg` on an `m x n` grid. -/
def gridGraph (m n : Nat) (cfg : GridCfg m n) : FinGraph where
  V := m * n
  E := (activeEdges m n cfg).length
  src := fun e =>
    match he : (activeEdges m n cfg).get e with
    | .horiz r c =>
      have hmem : GridEdge.horiz r c ∈ activeEdges m n cfg := he ▸ List.get_mem _ e
      have hb := (mem_activeEdges_horiz cfg).mp hmem
      ⟨r * n + c, cell_lt_mul hb.1 (by omega)⟩
    | .vert r c =>
      have hmem : GridEdge.vert r c ∈ activeEdges m n cfg := he ▸ List.get_mem _ e
      have hb := (mem_activeEdges_vert cfg).mp hmem
      ⟨r * n + c, cell_lt_mul (by omega) hb.2.1⟩
  dst := fun e =>
    match he : (activeEdges m n cfg).get e with
    | .horiz r c =>
      have hmem : GridEdge.horiz r c ∈ activeEdges m n cfg := he ▸ List.get_mem _ e
      have hb := (mem_activeEdges_horiz cfg).mp hmem
      ⟨r * n + (c + 1), cell_lt_mul hb.1 hb.2.1⟩
    | .vert r c =>
      have hmem : GridEdge.vert r c ∈ activeEdges m n cfg := he ▸ List.get_mem _ e
      have hb := (mem_activeEdges_vert cfg).mp hmem
      ⟨(r + 1) * n + c, cell_lt_mul hb.1 hb.2.1⟩

private theorem gridGraph_src_horiz {m n r c : Nat} {cfg : GridCfg m n}
    {e : Fin (gridGraph m n cfg).E} (he : (activeEdges m n cfg).get e = GridEdge.horiz r c) :
    let hb := (mem_activeEdges_horiz cfg).mp (he ▸ List.get_mem _ e)
    (gridGraph m n cfg).src e = ⟨r * n + c, cell_lt_mul hb.1 (by omega)⟩ := by
  intro hb
  apply Fin.ext
  unfold gridGraph
  dsimp only
  split
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'; rfl
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'

private theorem gridGraph_dst_horiz {m n r c : Nat} {cfg : GridCfg m n}
    {e : Fin (gridGraph m n cfg).E} (he : (activeEdges m n cfg).get e = GridEdge.horiz r c) :
    let hb := (mem_activeEdges_horiz cfg).mp (he ▸ List.get_mem _ e)
    (gridGraph m n cfg).dst e = ⟨r * n + (c + 1), cell_lt_mul hb.1 hb.2.1⟩ := by
  intro hb
  apply Fin.ext
  unfold gridGraph
  dsimp only
  split
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'; rfl
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'

private theorem gridGraph_src_vert {m n r c : Nat} {cfg : GridCfg m n}
    {e : Fin (gridGraph m n cfg).E} (he : (activeEdges m n cfg).get e = GridEdge.vert r c) :
    let hb := (mem_activeEdges_vert cfg).mp (he ▸ List.get_mem _ e)
    (gridGraph m n cfg).src e = ⟨r * n + c, cell_lt_mul (by omega) hb.2.1⟩ := by
  intro hb
  apply Fin.ext
  unfold gridGraph
  dsimp only
  split
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'; rfl

private theorem gridGraph_dst_vert {m n r c : Nat} {cfg : GridCfg m n}
    {e : Fin (gridGraph m n cfg).E} (he : (activeEdges m n cfg).get e = GridEdge.vert r c) :
    let hb := (mem_activeEdges_vert cfg).mp (he ▸ List.get_mem _ e)
    (gridGraph m n cfg).dst e = ⟨(r + 1) * n + c, cell_lt_mul hb.1 hb.2.1⟩ := by
  intro hb
  apply Fin.ext
  unfold gridGraph
  dsimp only
  split
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'; rfl

private theorem div_mod_cell {n r c : Nat} (hc : c < n) :
    (r * n + c) / n = r ∧ (r * n + c) % n = c := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Every subgraph of an `m x n` grid is bipartite via checkerboard coloring `(r + c) mod 2`. -/
theorem gridGraph_isBipartite (m n : Nat) (cfg : GridCfg m n) :
    IsBipartite (gridGraph m n cfg) := by
  refine ⟨fun v => if (v.val / n + v.val % n) % 2 = 0 then 0 else 1, ?_⟩
  intro e
  cases he : (activeEdges m n cfg).get e with
  | horiz r c =>
    have hb := (mem_activeEdges_horiz cfg).mp (he ▸ List.get_mem _ e)
    rw [gridGraph_src_horiz he, gridGraph_dst_horiz he]
    have h1 := div_mod_cell (r := r) (c := c) (n := n) (by omega)
    have h2 := div_mod_cell (r := r) (c := c + 1) (n := n) hb.2.1
    dsimp only
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hp : (r + c) % 2 = 0
    · rw [ite_true_rw hp, ite_false_rw (by omega)]; rfl
    · rw [ite_false_rw hp, ite_true_rw (by omega)]; rfl
  | vert r c =>
    have hb := (mem_activeEdges_vert cfg).mp (he ▸ List.get_mem _ e)
    rw [gridGraph_src_vert he, gridGraph_dst_vert he]
    have h1 := div_mod_cell (r := r) (c := c) (n := n) hb.2.1
    have h2 := div_mod_cell (r := r + 1) (c := c) (n := n) hb.2.1
    dsimp only
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hp : (r + c) % 2 = 0
    · rw [ite_true_rw hp, ite_false_rw (by omega)]; rfl
    · rw [ite_false_rw hp, ite_true_rw (by omega)]; rfl

/-- Every nonempty `m x n` grid (`m >= 1, n >= 1`) has at least 1 connected component (`compDim >= 1`). -/
theorem gridGraph_compDim_pos {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (cfg : GridCfg m n) :
    1 ≤ compDim (gridGraph m n cfg) := by
  have hpos : 0 < m * n := Nat.mul_pos hm hn
  let ones : Vec (gridGraph m n cfg).V := fun _ => 1
  have hones_ker : (kerSub (coboundaryMap (gridGraph m n cfg))).mem ones := by
    funext e
    rw [coboundary_apply]
    rfl
  have hne : ones ≠ vecZero (gridGraph m n cfg).V := by
    intro heq
    have h0 := congrFun heq ⟨0, hpos⟩
    exact F2.one_ne_zero h0
  apply Classical.byContradiction
  intro hnot
  have h0 : compDim (gridGraph m n cfg) = 0 := by omega
  exact hne ((dim_eq_zero_iff _).mp h0 ones hones_ker)

-- Corner-coordinate encoding/decoding on Fin (4 * m * n)
private theorem state_lt {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    ((r * n + c) * 2 + (if dr then 1 else 0)) * 2 + (if dc then 1 else 0) < 4 * m * n := by
  have hcell := cell_lt_mul hr hc
  have h4 : 4 * m * n = (m * n) * 4 := by
    rw [Nat.mul_assoc, Nat.mul_comm 4]
  cases dr <;> cases dc <;> simp <;> omega

def encState (m n r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n) : Fin (4 * m * n) :=
  ⟨((r * n + c) * 2 + (if dr then 1 else 0)) * 2 + (if dc then 1 else 0), state_lt dr dc hr hc⟩

def decR {m n : Nat} (s : Fin (4 * m * n)) : Nat := (s.val / 4) / n
def decC {m n : Nat} (s : Fin (4 * m * n)) : Nat := (s.val / 4) % n
def decDR {m n : Nat} (s : Fin (4 * m * n)) : Bool := (s.val / 2) % 2 == 1
def decDC {m n : Nat} (s : Fin (4 * m * n)) : Bool := s.val % 2 == 1

private theorem dec_lt {m n : Nat} (hn : 1 ≤ n) (s : Fin (4 * m * n)) :
    decR s < m ∧ decC s < n := by
  have h4 : 4 * m * n = (m * n) * 4 := by rw [Nat.mul_assoc, Nat.mul_comm 4]
  have hs : s.val < m * n * 4 := Eq.mp (congrArg (s.val < ·) h4) s.isLt
  have hdiv4 : s.val / 4 < m * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hs
  constructor
  · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hdiv4
  · exact Nat.mod_lt _ (by omega)

private theorem dec_enc {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    decR (encState m n r c dr dc hr hc) = r ∧
    decC (encState m n r c dr dc hr hc) = c ∧
    decDR (encState m n r c dr dc hr hc) = dr ∧
    decDC (encState m n r c dr dc hr hc) = dc := by
  have hdiv4 : (encState m n r c dr dc hr hc).val / 4 = r * n + c := by
    unfold encState; dsimp only; cases dr <;> cases dc <;> simp <;> omega
  have hdm := div_mod_cell (r := r) (c := c) (n := n) hc
  refine ⟨by unfold decR; rw [hdiv4]; exact hdm.1,
          by unfold decC; rw [hdiv4]; exact hdm.2, ?_, ?_⟩
  · unfold decDR encState; dsimp only; cases dr <;> cases dc <;> simp <;> omega
  · unfold decDC encState; dsimp only; cases dr <;> cases dc <;> simp <;> omega

private theorem decR_enc {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    decR (encState m n r c dr dc hr hc) = r := (dec_enc dr dc hr hc).1

private theorem decC_enc {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    decC (encState m n r c dr dc hr hc) = c := (dec_enc dr dc hr hc).2.1

private theorem decDR_enc {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    decDR (encState m n r c dr dc hr hc) = dr := (dec_enc dr dc hr hc).2.2.1

private theorem decDC_enc {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    decDC (encState m n r c dr dc hr hc) = dc := (dec_enc dr dc hr hc).2.2.2

private theorem enc_dec {m n : Nat} (hn : 1 ≤ n) (s : Fin (4 * m * n)) :
    encState m n (decR s) (decC s) (decDR s) (decDC s) (dec_lt hn s).1 (dec_lt hn s).2 = s := by
  apply Fin.ext
  unfold encState decR decC decDR decDC
  dsimp only
  have hcell : (s.val / 4) / n * n + (s.val / 4) % n = s.val / 4 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (s.val / 4) n
  rw [hcell]
  have h1 : (s.val / 2) % 2 = 0 ∨ (s.val / 2) % 2 = 1 := by omega
  have h2 : s.val % 2 = 0 ∨ s.val % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] <;> omega

/-- Exact 8-branch Chokwe Sona checkerboard-oriented plait bijection `plaitStep` on `4mn` states.
    `cw = true` steps clockwise around cell `(r, c)`; `cw = false` steps counterclockwise. -/
def plaitStepRaw (m n : Nat) (cfg : GridCfg m n) (cw : Bool)
    (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n) : Fin (4 * m * n) :=
  if cw then
    match dr, dc with
    | false, true =>
      if h : c + 1 < n ∧ cfg.hTrans r c = true then
        encState m n r (c + 1) true false hr h.1
      else encState m n r c true true hr hc
    | true, true =>
      if h : r + 1 < m ∧ cfg.vTrans r c = true then
        encState m n (r + 1) c false false h.1 hc
      else encState m n r c true false hr hc
    | true, false =>
      if h : 0 < c ∧ cfg.hTrans r (c - 1) = true then
        encState m n r (c - 1) false true hr (by omega)
      else encState m n r c false false hr hc
    | false, false =>
      if h : 0 < r ∧ cfg.vTrans (r - 1) c = true then
        encState m n (r - 1) c true true (by omega) hc
      else encState m n r c false true hr hc
  else
    match dr, dc with
    | false, false =>
      if h : 0 < c ∧ cfg.hTrans r (c - 1) = true then
        encState m n r (c - 1) true true hr (by omega)
      else encState m n r c true false hr hc
    | true, false =>
      if h : r + 1 < m ∧ cfg.vTrans r c = true then
        encState m n (r + 1) c false true h.1 hc
      else encState m n r c true true hr hc
    | true, true =>
      if h : c + 1 < n ∧ cfg.hTrans r c = true then
        encState m n r (c + 1) false false hr h.1
      else encState m n r c false true hr hc
    | false, true =>
      if h : 0 < r ∧ cfg.vTrans (r - 1) c = true then
        encState m n (r - 1) c true false (by omega) hc
      else encState m n r c false false hr hc

def plaitStep (m n : Nat) (hn : 1 ≤ n) (cfg : GridCfg m n) (s : Fin (4 * m * n)) : Fin (4 * m * n) :=
  plaitStepRaw m n cfg ((decR s + decC s) % 2 == 0)
    (decR s) (decC s) (decDR s) (decDC s) (dec_lt hn s).1 (dec_lt hn s).2

def plaitStepInv (m n : Nat) (hn : 1 ≤ n) (cfg : GridCfg m n) (s : Fin (4 * m * n)) : Fin (4 * m * n) :=
  plaitStepRaw m n cfg ((decR s + decC s) % 2 != 0)
    (decR s) (decC s) (decDR s) (decDC s) (dec_lt hn s).1 (dec_lt hn s).2

private theorem plaitStep_enc {m n r c : Nat} (hn : 1 ≤ n) (cfg : GridCfg m n)
    (dr dc : Bool) (hr : r < m) (hc : c < n) :
    plaitStep m n hn cfg (encState m n r c dr dc hr hc) =
    plaitStepRaw m n cfg ((r + c) % 2 == 0) r c dr dc hr hc := by
  unfold plaitStep
  have hd := dec_enc dr dc hr hc
  simp only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]

private theorem plaitStepInv_enc {m n r c : Nat} (hn : 1 ≤ n) (cfg : GridCfg m n)
    (dr dc : Bool) (hr : r < m) (hc : c < n) :
    plaitStepInv m n hn cfg (encState m n r c dr dc hr hc) =
    plaitStepRaw m n cfg ((r + c) % 2 != 0) r c dr dc hr hc := by
  unfold plaitStepInv
  have hd := dec_enc dr dc hr hc
  simp only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]

private theorem encState_congr {m n r1 c1 r2 c2 : Nat} {dr dc : Bool}
    {hr1 : r1 < m} {hc1 : c1 < n} {hr2 : r2 < m} {hc2 : c2 < n}
    (hr : r1 = r2) (hc : c1 = c2) :
    encState m n r1 c1 dr dc hr1 hc1 = encState m n r2 c2 dr dc hr2 hc2 := by
  apply Fin.ext; unfold encState; dsimp only; rw [hr, hc]

/-- Core step-inversion lemma: applying `plaitStepRaw` with `cw` and then with `¬cw` (on same cell)
    or with `cw` (on adjacent cell across an active edge) returns to the exact starting state! -/
private theorem plaitStepRaw_cancel {m n : Nat} (hn : 1 ≤ n) (cfg : GridCfg m n)
    (cw : Bool) (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n) :
    let nxt := plaitStepRaw m n cfg cw r c dr dc hr hc
    let cw2 := if decR nxt = r ∧ decC nxt = c then !cw else cw
    plaitStepRaw m n cfg cw2 (decR nxt) (decC nxt) (decDR nxt) (decDC nxt)
      (dec_lt hn nxt).1 (dec_lt hn nxt).2 = encState m n r c dr dc hr hc := by
  intro nxt cw2
  have hraw_enc : ∀ (cw' : Bool) (r' c' : Nat) (dr' dc' : Bool) (hr' : r' < m) (hc' : c' < n),
      plaitStepRaw m n cfg cw' (decR (encState m n r' c' dr' dc' hr' hc'))
        (decC (encState m n r' c' dr' dc' hr' hc'))
        (decDR (encState m n r' c' dr' dc' hr' hc'))
        (decDC (encState m n r' c' dr' dc' hr' hc'))
        (dec_lt hn _).1 (dec_lt hn _).2 =
      plaitStepRaw m n cfg cw' r' c' dr' dc' hr' hc' := by
    intro cw' r' c' dr' dc' hr' hc'
    simp only [decR_enc, decC_enc, decDR_enc, decDC_enc]
  have hstep_eq : ∀ (r' c' : Nat) (dr' dc' : Bool) (hr' : r' < m) (hc' : c' < n),
      nxt = encState m n r' c' dr' dc' hr' hc' →
      plaitStepRaw m n cfg (if r' = r ∧ c' = c then !cw else cw) r' c' dr' dc' hr' hc' =
        encState m n r c dr dc hr hc →
      plaitStepRaw m n cfg cw2 (decR nxt) (decC nxt) (decDR nxt) (decDC nxt)
        (dec_lt hn nxt).1 (dec_lt hn nxt).2 = encState m n r c dr dc hr hc := by
    intro r' c' dr' dc' hr' hc' hnxt hres
    dsimp only [cw2]
    rw [hnxt]
    rw [hraw_enc]
    simp only [decR_enc, decC_enc]
    exact hres
  cases cw <;> cases dr <;> cases dc
  · -- cw = false, (false, false)
    by_cases h : 0 < c ∧ cfg.hTrans r (c - 1) = true
    · apply hstep_eq r (c - 1) true true hr (by omega)
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [dite_pos_rw (show (c - 1) + 1 < n ∧ cfg.hTrans r (c - 1) = true from ⟨by omega, h.2⟩)]
        exact encState_congr rfl (by omega)
    · apply hstep_eq r c true false hr hc
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_false, ↓reduceIte]
        exact dite_neg_rw h
  · -- cw = false, (false, true)
    by_cases h : 0 < r ∧ cfg.vTrans (r - 1) c = true
    · apply hstep_eq (r - 1) c true false (by omega) hc
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [dite_pos_rw (show (r - 1) + 1 < m ∧ cfg.vTrans (r - 1) c = true from ⟨by omega, h.2⟩)]
        exact encState_congr (by omega) rfl
    · apply hstep_eq r c false false hr hc
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_false, ↓reduceIte]
        exact dite_neg_rw h
  · -- cw = false, (true, false)
    by_cases h : r + 1 < m ∧ cfg.vTrans r c = true
    · apply hstep_eq (r + 1) c false true h.1 hc
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [dite_pos_rw (show 0 < r + 1 ∧ cfg.vTrans (r + 1 - 1) c = true from ⟨by omega, by simpa using h.2⟩)]
        exact encState_congr (by omega) rfl
    · apply hstep_eq r c true true hr hc
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_false, ↓reduceIte]
        exact dite_neg_rw h
  · -- cw = false, (true, true)
    by_cases h : c + 1 < n ∧ cfg.hTrans r c = true
    · apply hstep_eq r (c + 1) false false hr h.1
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [dite_pos_rw (show 0 < c + 1 ∧ cfg.hTrans r (c + 1 - 1) = true from ⟨by omega, by simpa using h.2⟩)]
        exact encState_congr rfl (by omega)
    · apply hstep_eq r c false true hr hc
      · unfold nxt plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_false, ↓reduceIte]
        exact dite_neg_rw h
  · -- cw = true, (false, false)
    by_cases h : 0 < r ∧ cfg.vTrans (r - 1) c = true
    · apply hstep_eq (r - 1) c true true (by omega) hc
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [↓reduceIte]
        rw [dite_pos_rw (show (r - 1) + 1 < m ∧ cfg.vTrans (r - 1) c = true from ⟨by omega, h.2⟩)]
        exact encState_congr (by omega) rfl
    · apply hstep_eq r c false true hr hc
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact dite_neg_rw h
  · -- cw = true, (false, true)
    by_cases h : c + 1 < n ∧ cfg.hTrans r c = true
    · apply hstep_eq r (c + 1) true false hr h.1
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [↓reduceIte]
        rw [dite_pos_rw (show 0 < c + 1 ∧ cfg.hTrans r (c + 1 - 1) = true from ⟨by omega, by simpa using h.2⟩)]
        exact encState_congr rfl (by omega)
    · apply hstep_eq r c true true hr hc
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact dite_neg_rw h
  · -- cw = true, (true, false)
    by_cases h : 0 < c ∧ cfg.hTrans r (c - 1) = true
    · apply hstep_eq r (c - 1) false true hr (by omega)
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [↓reduceIte]
        rw [dite_pos_rw (show (c - 1) + 1 < n ∧ cfg.hTrans r (c - 1) = true from ⟨by omega, h.2⟩)]
        exact encState_congr rfl (by omega)
    · apply hstep_eq r c false false hr hc
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact dite_neg_rw h
  · -- cw = true, (true, true)
    by_cases h : r + 1 < m ∧ cfg.vTrans r c = true
    · apply hstep_eq (r + 1) c false false h.1 hc
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_pos_rw h
      · rw [ite_false_rw (by omega)]; unfold plaitStepRaw; simp only [↓reduceIte]
        rw [dite_pos_rw (show 0 < r + 1 ∧ cfg.vTrans (r + 1 - 1) c = true from ⟨by omega, by simpa using h.2⟩)]
        exact encState_congr (by omega) rfl
    · apply hstep_eq r c true false hr hc
      · unfold nxt plaitStepRaw; simp only [↓reduceIte]; exact dite_neg_rw h
      · rw [ite_true_rw ⟨rfl, rfl⟩]; unfold plaitStepRaw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact dite_neg_rw h

private theorem plaitStepRaw_parity {m n : Nat} (cfg : GridCfg m n)
    (cw : Bool) (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n) :
    let nxt := plaitStepRaw m n cfg cw r c dr dc hr hc
    (decR nxt = r ∧ decC nxt = c) ∨ ((decR nxt + decC nxt) % 2 ≠ (r + c) % 2) := by
  intro nxt
  dsimp only [nxt]
  cases cw <;> cases dr <;> cases dc <;> unfold plaitStepRaw <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rw [decR_enc, decC_enc] <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (by omega)

theorem plaitStep_isBij (m n : Nat) (hn : 1 ≤ n) (cfg : GridCfg m n) :
    IsBij (plaitStep m n hn cfg) (plaitStepInv m n hn cfg) := by
  constructor
  · intro s
    let r := decR s; let c := decC s; let dr := decDR s; let dc := decDC s
    have hr := (dec_lt hn s).1; have hc := (dec_lt hn s).2
    let nxt := plaitStepRaw m n cfg ((r + c) % 2 == 0) r c dr dc hr hc
    have hpar := plaitStepRaw_parity cfg ((r + c) % 2 == 0) r c dr dc hr hc
    have hcw_eq : ((decR nxt + decC nxt) % 2 != 0) =
                  (if decR nxt = r ∧ decC nxt = c then !((r + c) % 2 == 0) else ((r + c) % 2 == 0)) := by
      rcases hpar with ⟨hr', hc'⟩ | hne
      · rw [ite_true_rw ⟨hr', hc'⟩, hr', hc']
        have h1 : (r + c) % 2 = 0 ∨ (r + c) % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> simp [h1]
      · have hnot : ¬ (decR nxt = r ∧ decC nxt = c) := fun ⟨a, b⟩ => hne (by rw [a, b])
        rw [ite_false_rw hnot]
        have hA : (decR nxt + decC nxt) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hB : (r + c) % 2 < 2 := Nat.mod_lt _ (by omega)
        generalize (decR nxt + decC nxt) % 2 = A at hne hA ⊢
        generalize (r + c) % 2 = B at hne hB ⊢
        have hcases : (A = 0 ∧ B = 1) ∨ (A = 1 ∧ B = 0) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hcan := plaitStepRaw_cancel hn cfg ((r + c) % 2 == 0) r c dr dc hr hc
    change plaitStepRaw m n cfg ((decR nxt + decC nxt) % 2 != 0) (decR nxt) (decC nxt)
      (decDR nxt) (decDC nxt) (dec_lt hn nxt).1 (dec_lt hn nxt).2 = s
    rw [hcw_eq, hcan, enc_dec hn s]
  · intro s
    let r := decR s; let c := decC s; let dr := decDR s; let dc := decDC s
    have hr := (dec_lt hn s).1; have hc := (dec_lt hn s).2
    let nxt := plaitStepRaw m n cfg ((r + c) % 2 != 0) r c dr dc hr hc
    have hpar := plaitStepRaw_parity cfg ((r + c) % 2 != 0) r c dr dc hr hc
    have hcw_eq : ((decR nxt + decC nxt) % 2 == 0) =
                  (if decR nxt = r ∧ decC nxt = c then !((r + c) % 2 != 0) else ((r + c) % 2 != 0)) := by
      rcases hpar with ⟨hr', hc'⟩ | hne
      · rw [ite_true_rw ⟨hr', hc'⟩, hr', hc']
        have h1 : (r + c) % 2 = 0 ∨ (r + c) % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> simp [h1]
      · have hnot : ¬ (decR nxt = r ∧ decC nxt = c) := fun ⟨a, b⟩ => hne (by rw [a, b])
        rw [ite_false_rw hnot]
        have hA : (decR nxt + decC nxt) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hB : (r + c) % 2 < 2 := Nat.mod_lt _ (by omega)
        generalize (decR nxt + decC nxt) % 2 = A at hne hA ⊢
        generalize (r + c) % 2 = B at hne hB ⊢
        have hcases : (A = 0 ∧ B = 1) ∨ (A = 1 ∧ B = 0) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hcan := plaitStepRaw_cancel hn cfg ((r + c) % 2 != 0) r c dr dc hr hc
    change plaitStepRaw m n cfg ((decR nxt + decC nxt) % 2 == 0) (decR nxt) (decC nxt)
      (decDR nxt) (decDC nxt) (dec_lt hn nxt).1 (dec_lt hn nxt).2 = s
    rw [hcw_eq, hcan, enc_dec hn s]

/-- Exact Gerdes Chokwe Sona plait loop count `c_P(m, n, cfg)`. -/
def sonaPlaitLoops (m n : Nat) (hn : 1 ≤ n) (cfg : GridCfg m n) : Nat :=
  numCycles (plaitStep m n hn cfg)

/-- The 6 exact wall/edge invariance conditions characterizing `fixSub (plaitStep m n hn cfg)`. -/
def SatisfiesPlaitEqs {m n : Nat} (cfg : GridCfg m n) (f : Vec (4 * m * n)) : Prop :=
  (∀ (c : Nat) (hc : c < n) (hm : 0 < m),
    f (encState m n 0 c false false hm hc) = f (encState m n 0 c false true hm hc)) ∧
  (∀ (c : Nat) (hc : c < n) (hm : 1 ≤ m),
    f (encState m n (m - 1) c true false (by omega) hc) =
    f (encState m n (m - 1) c true true (by omega) hc)) ∧
  (∀ (r : Nat) (hr : r < m) (hn : 0 < n),
    f (encState m n r 0 false false hr hn) = f (encState m n r 0 true false hr hn)) ∧
  (∀ (r : Nat) (hr : r < m) (hn : 1 ≤ n),
    f (encState m n r (n - 1) false true hr (by omega)) =
    f (encState m n r (n - 1) true true hr (by omega))) ∧
  (∀ (r c : Nat) (hr : r < m) (hc : c + 1 < n),
    if cfg.hTrans r c = true then
      f (encState m n r c false true hr (by omega)) = f (encState m n r (c + 1) true false hr hc) ∧
      f (encState m n r c true true hr (by omega)) = f (encState m n r (c + 1) false false hr hc)
    else
      f (encState m n r c false true hr (by omega)) = f (encState m n r c true true hr (by omega)) ∧
      f (encState m n r (c + 1) false false hr hc) = f (encState m n r (c + 1) true false hr hc)) ∧
  (∀ (r c : Nat) (hr : r + 1 < m) (hc : c < n),
    if cfg.vTrans r c = true then
      f (encState m n r c true false (by omega) hc) = f (encState m n (r + 1) c false true hr hc) ∧
      f (encState m n r c true true (by omega) hc) = f (encState m n (r + 1) c false false hr hc)
    else
      f (encState m n r c true false (by omega) hc) = f (encState m n r c true true (by omega) hc) ∧
      f (encState m n (r + 1) c false false hr hc) = f (encState m n (r + 1) c false true hr hc))

theorem fixSub_plaitStep_iff {m n : Nat} (hn : 1 ≤ n) (cfg : GridCfg m n) (f : Vec (4 * m * n)) :
    (fixSub (plaitStep m n hn cfg)).mem f ↔ SatisfiesPlaitEqs cfg f := by
  constructor
  · intro hf
    have hstep : ∀ (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n),
        f (plaitStepRaw m n cfg ((r + c) % 2 == 0) r c dr dc hr hc) = f (encState m n r c dr dc hr hc) := by
      intro r c dr dc hr hc
      rw [← plaitStep_enc hn cfg]
      exact hf _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Top outer wall (r = 0)
      intro c hc hm
      by_cases hp : (0 + c) % 2 = 0
      · have h := hstep 0 c false false hm hc
        have hcw : ((0 + c) % 2 == 0) = true := beq_iff_eq.mpr hp
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h.symm
      · have h := hstep 0 c false true hm hc
        have hcw : ((0 + c) % 2 == 0) = false := beq_false_of_ne hp
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h
    · -- Bottom outer wall (r = m - 1)
      intro c hc hm
      by_cases hp : (m - 1 + c) % 2 = 0
      · have h := hstep (m - 1) c true true (by omega) hc
        have hcw : ((m - 1 + c) % 2 == 0) = true := beq_iff_eq.mpr hp
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h
      · have h := hstep (m - 1) c true false (by omega) hc
        have hcw : ((m - 1 + c) % 2 == 0) = false := beq_false_of_ne hp
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h.symm
    · -- Left outer wall (c = 0)
      intro r hr hn0
      by_cases hp : (r + 0) % 2 = 0
      · have h := hstep r 0 true false hr hn0
        have hcw : ((r + 0) % 2 == 0) = true := beq_iff_eq.mpr hp
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h
      · have h := hstep r 0 false false hr hn0
        have hcw : ((r + 0) % 2 == 0) = false := beq_false_of_ne hp
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h.symm
    · -- Right outer wall (c = n - 1)
      intro r hr hn1
      by_cases hp : (r + (n - 1)) % 2 = 0
      · have h := hstep r (n - 1) false true hr (by omega)
        have hcw : ((r + (n - 1)) % 2 == 0) = true := by simp [hp]
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h.symm
      · have h := hstep r (n - 1) true true hr (by omega)
        have hcw : ((r + (n - 1)) % 2 == 0) = false := by simp [show (r + (n - 1)) % 2 = 1 by omega]
        rw [hcw] at h; unfold plaitStepRaw at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [dite_neg_rw (fun h0 => by have := h0.1; omega)] at h
        exact h
    · -- Internal H-edge (r, c) -- (r, c+1)
      intro r c hr hc
      by_cases ht : cfg.hTrans r c = true
      · rw [ite_true_rw ht]
        by_cases hp : (r + c) % 2 = 0
        · have h1 := hstep r c false true hr (by omega)
          have h2 := hstep r (c + 1) false false hr hc
          have hcw1 : ((r + c) % 2 == 0) = true := by simp [hp]
          have hcw2 : ((r + (c + 1)) % 2 == 0) = false := by simp [show (r + (c + 1)) % 2 = 1 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_pos_rw ⟨hc, ht⟩] at h1
          have h2cond : 0 < c + 1 ∧ cfg.hTrans r (c + 1 - 1) = true := ⟨by omega, by simpa using ht⟩
          rw [dite_pos_rw h2cond] at h2
          exact ⟨h1.symm, by simpa using h2⟩
        · have h1 := hstep r c true true hr (by omega)
          have h2 := hstep r (c + 1) true false hr hc
          have hcw1 : ((r + c) % 2 == 0) = false := by simp [show (r + c) % 2 = 1 by omega]
          have hcw2 : ((r + (c + 1)) % 2 == 0) = true := by simp [show (r + (c + 1)) % 2 = 0 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_pos_rw ⟨hc, ht⟩] at h1
          have h2cond : 0 < c + 1 ∧ cfg.hTrans r (c + 1 - 1) = true := ⟨by omega, by simpa using ht⟩
          rw [dite_pos_rw h2cond] at h2
          exact ⟨by simpa using h2, h1.symm⟩
      · rw [ite_false_rw ht]
        by_cases hp : (r + c) % 2 = 0
        · have h1 := hstep r c false true hr (by omega)
          have h2 := hstep r (c + 1) false false hr hc
          have hcw1 : ((r + c) % 2 == 0) = true := by simp [hp]
          have hcw2 : ((r + (c + 1)) % 2 == 0) = false := by simp [show (r + (c + 1)) % 2 = 1 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_neg_rw (fun h => ht h.2)] at h1
          rw [dite_neg_rw (fun h => ht (by simpa using h.2))] at h2
          exact ⟨h1.symm, h2.symm⟩
        · have h1 := hstep r c true true hr (by omega)
          have h2 := hstep r (c + 1) true false hr hc
          have hcw1 : ((r + c) % 2 == 0) = false := by simp [show (r + c) % 2 = 1 by omega]
          have hcw2 : ((r + (c + 1)) % 2 == 0) = true := by simp [show (r + (c + 1)) % 2 = 0 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_neg_rw (fun h => ht h.2)] at h1
          rw [dite_neg_rw (fun h => ht (by simpa using h.2))] at h2
          exact ⟨h1, h2⟩
    · -- Internal V-edge (r, c) -- (r+1, c)
      intro r c hr hc
      by_cases ht : cfg.vTrans r c = true
      · rw [ite_true_rw ht]
        by_cases hp : (r + c) % 2 = 0
        · have h1 := hstep r c true true (by omega) hc
          have h2 := hstep (r + 1) c false true hr hc
          have hcw1 : ((r + c) % 2 == 0) = true := by simp [hp]
          have hcw2 : ((r + 1 + c) % 2 == 0) = false := by simp [show (r + 1 + c) % 2 = 1 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_pos_rw ⟨hr, ht⟩] at h1
          have h2cond : 0 < r + 1 ∧ cfg.vTrans (r + 1 - 1) c = true := ⟨by omega, by simpa using ht⟩
          rw [dite_pos_rw h2cond] at h2
          exact ⟨by simpa using h2, h1.symm⟩
        · have h1 := hstep r c true false (by omega) hc
          have h2 := hstep (r + 1) c false false hr hc
          have hcw1 : ((r + c) % 2 == 0) = false := by simp [show (r + c) % 2 = 1 by omega]
          have hcw2 : ((r + 1 + c) % 2 == 0) = true := by simp [show (r + 1 + c) % 2 = 0 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_pos_rw ⟨hr, ht⟩] at h1
          have h2cond : 0 < r + 1 ∧ cfg.vTrans (r + 1 - 1) c = true := ⟨by omega, by simpa using ht⟩
          rw [dite_pos_rw h2cond] at h2
          exact ⟨h1.symm, by simpa using h2⟩
      · rw [ite_false_rw ht]
        by_cases hp : (r + c) % 2 = 0
        · have h1 := hstep r c true true (by omega) hc
          have h2 := hstep (r + 1) c false true hr hc
          have hcw1 : ((r + c) % 2 == 0) = true := by simp [hp]
          have hcw2 : ((r + 1 + c) % 2 == 0) = false := by simp [show (r + 1 + c) % 2 = 1 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_neg_rw (fun h => ht h.2)] at h1
          rw [dite_neg_rw (fun h => ht (by simpa using h.2))] at h2
          exact ⟨h1, h2⟩
        · have h1 := hstep r c true false (by omega) hc
          have h2 := hstep (r + 1) c false false hr hc
          have hcw1 : ((r + c) % 2 == 0) = false := by simp [show (r + c) % 2 = 1 by omega]
          have hcw2 : ((r + 1 + c) % 2 == 0) = true := by simp [show (r + 1 + c) % 2 = 0 by omega]
          rw [hcw1] at h1; rw [hcw2] at h2
          unfold plaitStepRaw at h1 h2
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [dite_neg_rw (fun h => ht h.2)] at h1
          rw [dite_neg_rw (fun h => ht (by simpa using h.2))] at h2
          exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨htop, hbot, hleft, hright, hh, hv⟩ s
    have hs := enc_dec hn s
    conv => lhs; rw [← hs, plaitStep_enc]
    conv => rhs; rw [← hs]
    let r := decR s
    let c := decC s
    let dr := decDR s
    let dc := decDC s
    have hr : r < m := (dec_lt hn s).1
    have hc : c < n := (dec_lt hn s).2
    by_cases hp : (r + c) % 2 = 0
    · have hcw : ((r + c) % 2 == 0) = true := by simp [hp]
      change f (plaitStepRaw m n cfg ((r + c) % 2 == 0) r c dr dc hr hc) = f (encState m n r c dr dc hr hc)
      rw [hcw]; unfold plaitStepRaw; simp only [↓reduceIte]
      cases dr <;> cases dc <;> dsimp only
      · -- (false, false): top side
        by_cases h : 0 < r ∧ cfg.vTrans (r - 1) c = true
        · rw [dite_pos_rw h]
          have hve := hv (r - 1) c (by omega) hc
          rw [ite_true_rw h.2] at hve
          have hreq : r - 1 + 1 = r := by omega
          simpa [hreq] using hve.2
        · rw [dite_neg_rw h]
          by_cases hr0 : r = 0
          · have h1 := htop c hc (by omega)
            rw [encState_congr hr0 rfl, encState_congr hr0 rfl]
            exact h1.symm
          · have hve := hv (r - 1) c (by omega) hc
            have hnt : cfg.vTrans (r - 1) c ≠ true := fun ht => h ⟨by omega, ht⟩
            rw [ite_false_rw hnt] at hve
            have hreq : r - 1 + 1 = r := by omega
            simpa [hreq] using hve.2.symm
      · -- (false, true): right side
        by_cases h : c + 1 < n ∧ cfg.hTrans r c = true
        · rw [dite_pos_rw h]
          have hhe := hh r c hr h.1
          rw [ite_true_rw h.2] at hhe
          exact hhe.1.symm
        · rw [dite_neg_rw h]
          by_cases hcn : c + 1 < n
          · have hhe := hh r c hr hcn
            have hnt : cfg.hTrans r c ≠ true := fun ht => h ⟨hcn, ht⟩
            rw [ite_false_rw hnt] at hhe
            exact hhe.1.symm
          · have hce : c = n - 1 := by omega
            rw [encState_congr rfl hce, encState_congr rfl hce]
            exact (hright r hr hn).symm
      · -- (true, false): left side
        by_cases h : 0 < c ∧ cfg.hTrans r (c - 1) = true
        · rw [dite_pos_rw h]
          have hhe := hh r (c - 1) hr (by omega)
          rw [ite_true_rw h.2] at hhe
          have hceq : c - 1 + 1 = c := by omega
          simpa [hceq] using hhe.1
        · rw [dite_neg_rw h]
          by_cases hc0 : c = 0
          · rw [encState_congr rfl hc0, encState_congr rfl hc0]
            exact hleft r hr hn
          · have hhe := hh r (c - 1) hr (by omega)
            have hnt : cfg.hTrans r (c - 1) ≠ true := fun ht => h ⟨by omega, ht⟩
            rw [ite_false_rw hnt] at hhe
            have hceq : c - 1 + 1 = c := by omega
            simpa [hceq] using hhe.2
      · -- (true, true): bottom side
        by_cases h : r + 1 < m ∧ cfg.vTrans r c = true
        · rw [dite_pos_rw h]
          have hve := hv r c h.1 hc
          rw [ite_true_rw h.2] at hve
          exact hve.2.symm
        · rw [dite_neg_rw h]
          by_cases hrm : r + 1 < m
          · have hve := hv r c hrm hc
            have hnt : cfg.vTrans r c ≠ true := fun ht => h ⟨hrm, ht⟩
            rw [ite_false_rw hnt] at hve
            exact hve.1
          · have hre : r = m - 1 := by omega
            rw [encState_congr hre rfl, encState_congr hre rfl]
            exact hbot c hc (by omega)
    · have hcw : ((r + c) % 2 == 0) = false := by simp [show (r + c) % 2 = 1 by omega]
      change f (plaitStepRaw m n cfg ((r + c) % 2 == 0) r c dr dc hr hc) = f (encState m n r c dr dc hr hc)
      rw [hcw]; unfold plaitStepRaw; simp only [Bool.false_eq_true, ↓reduceIte]
      cases dr <;> cases dc <;> dsimp only
      · -- (false, false): left side
        by_cases h : 0 < c ∧ cfg.hTrans r (c - 1) = true
        · rw [dite_pos_rw h]
          have hhe := hh r (c - 1) hr (by omega)
          rw [ite_true_rw h.2] at hhe
          have hceq : c - 1 + 1 = c := by omega
          simpa [hceq] using hhe.2
        · rw [dite_neg_rw h]
          by_cases hc0 : c = 0
          · rw [encState_congr rfl hc0, encState_congr rfl hc0]
            exact (hleft r hr hn).symm
          · have hhe := hh r (c - 1) hr (by omega)
            have hnt : cfg.hTrans r (c - 1) ≠ true := fun ht => h ⟨by omega, ht⟩
            rw [ite_false_rw hnt] at hhe
            have hceq : c - 1 + 1 = c := by omega
            simpa [hceq] using hhe.2.symm
      · -- (false, true): top side
        by_cases h : 0 < r ∧ cfg.vTrans (r - 1) c = true
        · rw [dite_pos_rw h]
          have hve := hv (r - 1) c (by omega) hc
          rw [ite_true_rw h.2] at hve
          have hreq : r - 1 + 1 = r := by omega
          simpa [hreq] using hve.1
        · rw [dite_neg_rw h]
          by_cases hr0 : r = 0
          · rw [encState_congr hr0 rfl, encState_congr hr0 rfl]
            exact htop c hc (by omega)
          · have hve := hv (r - 1) c (by omega) hc
            have hnt : cfg.vTrans (r - 1) c ≠ true := fun ht => h ⟨by omega, ht⟩
            rw [ite_false_rw hnt] at hve
            have hreq : r - 1 + 1 = r := by omega
            simpa [hreq] using hve.2
      · -- (true, false): bottom side
        by_cases h : r + 1 < m ∧ cfg.vTrans r c = true
        · rw [dite_pos_rw h]
          have hve := hv r c h.1 hc
          rw [ite_true_rw h.2] at hve
          exact hve.1.symm
        · rw [dite_neg_rw h]
          by_cases hrm : r + 1 < m
          · have hve := hv r c hrm hc
            have hnt : cfg.vTrans r c ≠ true := fun ht => h ⟨hrm, ht⟩
            rw [ite_false_rw hnt] at hve
            exact hve.1.symm
          · have hre : r = m - 1 := by omega
            rw [encState_congr hre rfl, encState_congr hre rfl]
            exact (hbot c hc (by omega)).symm
      · -- (true, true): right side
        by_cases h : c + 1 < n ∧ cfg.hTrans r c = true
        · rw [dite_pos_rw h]
          have hhe := hh r c hr h.1
          rw [ite_true_rw h.2] at hhe
          exact hhe.2.symm
        · rw [dite_neg_rw h]
          by_cases hcn : c + 1 < n
          · have hhe := hh r c hr hcn
            have hnt : cfg.hTrans r c ≠ true := fun ht => h ⟨hcn, ht⟩
            rw [ite_false_rw hnt] at hhe
            exact hhe.1
          · have hce : c = n - 1 := by omega
            rw [encState_congr rfl hce, encState_congr rfl hce]
            exact hright r hr hn

/-- Linear map `Phi : Vec (4 * m * n) -> Vec |T|` extracting the F_2 crossing-difference at each active edge. -/
def plaitToEdgeFn (m n : Nat) (cfg : GridCfg m n) (f : Vec (4 * m * n)) (e : Fin (gridGraph m n cfg).E) : F2 :=
  match he : (activeEdges m n cfg).get e with
  | .horiz r c =>
    have hb := (mem_activeEdges_horiz cfg).mp (he ▸ List.get_mem _ e)
    f (encState m n r c true true hb.1 (by omega)) +
    f (encState m n r (c + 1) true false hb.1 hb.2.1)
  | .vert r c =>
    have hb := (mem_activeEdges_vert cfg).mp (he ▸ List.get_mem _ e)
    f (encState m n r c true true (by omega) hb.2.1) +
    f (encState m n (r + 1) c false true hb.1 hb.2.1)

private theorem plaitToEdgeFn_horiz {m n r c : Nat} {cfg : GridCfg m n}
    (f : Vec (4 * m * n)) {e : Fin (gridGraph m n cfg).E}
    (he : (activeEdges m n cfg).get e = GridEdge.horiz r c) :
    let hb := (mem_activeEdges_horiz cfg).mp (he ▸ List.get_mem _ e)
    plaitToEdgeFn m n cfg f e =
    f (encState m n r c true true hb.1 (by omega)) +
    f (encState m n r (c + 1) true false hb.1 hb.2.1) := by
  intro hb
  unfold plaitToEdgeFn
  split
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'; rfl
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'

private theorem plaitToEdgeFn_vert {m n r c : Nat} {cfg : GridCfg m n}
    (f : Vec (4 * m * n)) {e : Fin (gridGraph m n cfg).E}
    (he : (activeEdges m n cfg).get e = GridEdge.vert r c) :
    let hb := (mem_activeEdges_vert cfg).mp (he ▸ List.get_mem _ e)
    plaitToEdgeFn m n cfg f e =
    f (encState m n r c true true (by omega) hb.2.1) +
    f (encState m n (r + 1) c false true hb.1 hb.2.1) := by
  intro hb
  unfold plaitToEdgeFn
  split
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'
  · rename_i r' c' heq'; rw [he] at heq'; cases heq'; rfl

def plaitToEdge (m n : Nat) (cfg : GridCfg m n) : LinMap (4 * m * n) (gridGraph m n cfg).E where
  fn := plaitToEdgeFn m n cfg
  map_zero := by
    funext e
    cases he : (activeEdges m n cfg).get e with
    | horiz r c => rw [plaitToEdgeFn_horiz _ he]; rfl
    | vert r c => rw [plaitToEdgeFn_vert _ he]; rfl
  map_add := fun f g => by
    funext e
    change plaitToEdgeFn m n cfg (vecAdd f g) e = plaitToEdgeFn m n cfg f e + plaitToEdgeFn m n cfg g e
    cases he : (activeEdges m n cfg).get e with
    | horiz r c =>
      rw [plaitToEdgeFn_horiz _ he, plaitToEdgeFn_horiz _ he, plaitToEdgeFn_horiz _ he]
      show (f _ + g _) + (f _ + g _) = (f _ + f _) + (g _ + g _)
      rw [F2.add_assoc, ← F2.add_assoc (g _), F2.add_comm (g _), F2.add_assoc, ← F2.add_assoc]
    | vert r c =>
      rw [plaitToEdgeFn_vert _ he, plaitToEdgeFn_vert _ he, plaitToEdgeFn_vert _ he]
      show (f _ + g _) + (f _ + g _) = (f _ + f _) + (g _ + g _)
      rw [F2.add_assoc, ← F2.add_assoc (g _), F2.add_comm (g _), F2.add_assoc, ← F2.add_assoc]

-- Helper: look up an edge value in `c : Vec (gridGraph m n cfg).E` (0 if inactive)
private def evalHEdge {m n : Nat} {cfg : GridCfg m n} (cvec : Vec (gridGraph m n cfg).E)
    (r c : Nat) : F2 :=
  if h : GridEdge.horiz r c ∈ activeEdges m n cfg then
    cvec (findIdxIn (activeEdges m n cfg) (GridEdge.horiz r c) h)
  else 0

private def evalVEdge {m n : Nat} {cfg : GridCfg m n} (cvec : Vec (gridGraph m n cfg).E)
    (r c : Nat) : F2 :=
  if h : GridEdge.vert r c ∈ activeEdges m n cfg then
    cvec (findIdxIn (activeEdges m n cfg) (GridEdge.vert r c) h)
  else 0

private theorem boundary_grid_cell {m n : Nat} (cfg : GridCfg m n)
    (cvec : Vec (gridGraph m n cfg).E) (r c : Nat) (hr : r < m) (hc : c < n) :
    (boundaryMap (gridGraph m n cfg)).fn cvec ⟨r * n + c, cell_lt_mul hr hc⟩ =
    (if 0 < c then evalHEdge cvec r (c - 1) else 0) +
    (if c + 1 < n then evalHEdge cvec r c else 0) +
    (if 0 < r then evalVEdge cvec (r - 1) c else 0) +
    (if r + 1 < m then evalVEdge cvec r c else 0) := by
  let v : Fin (m * n) := ⟨r * n + c, cell_lt_mul hr hc⟩
  -- Each active edge contributes cvec e iff v is one of its endpoints (src != dst on a grid).
  have hterm : ∀ e : Fin (gridGraph m n cfg).E,
      incMat (gridGraph m n cfg) v e * cvec e =
      (if (activeEdges m n cfg).get e = GridEdge.horiz r (c - 1) ∧ 0 < c then cvec e else 0) +
      (if (activeEdges m n cfg).get e = GridEdge.horiz r c ∧ c + 1 < n then cvec e else 0) +
      (if (activeEdges m n cfg).get e = GridEdge.vert (r - 1) c ∧ 0 < r then cvec e else 0) +
      (if (activeEdges m n cfg).get e = GridEdge.vert r c ∧ r + 1 < m then cvec e else 0) := by
    intro e
    unfold incMat
    cases he : (activeEdges m n cfg).get e with
    | horiz r' c' =>
      have hb := (mem_activeEdges_horiz cfg).mp (he ▸ List.get_mem _ e)
      rw [gridGraph_src_horiz he, gridGraph_dst_horiz he]
      have hdm1 := div_mod_cell (r := r') (c := c') (n := n) (by omega)
      have hdm2 := div_mod_cell (r := r') (c := c' + 1) (n := n) hb.2.1
      have hdmv := div_mod_cell (r := r) (c := c) (n := n) hc
      have hsrc : ∀ (hp : r' * n + c' < m * n), ((⟨r' * n + c', hp⟩ : Fin (m * n)) = v) ↔ (r' = r ∧ c' = c) := by
        intro hp; constructor
        · intro heq
          have hv : r' * n + c' = r * n + c := congrArg Fin.val heq
          exact ⟨by rw [← hdm1.1, ← hdmv.1, hv], by rw [← hdm1.2, ← hdmv.2, hv]⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hdst : ∀ (hp : r' * n + (c' + 1) < m * n), ((⟨r' * n + (c' + 1), hp⟩ : Fin (m * n)) = v) ↔ (r' = r ∧ c' + 1 = c) := by
        intro hp; constructor
        · intro heq
          have hv : r' * n + (c' + 1) = r * n + c := congrArg Fin.val heq
          exact ⟨by rw [← hdm2.1, ← hdmv.1, hv], by rw [← hdm2.2, ← hdmv.2, hv]⟩
        · rintro ⟨rfl, hcc⟩; apply Fin.ext; dsimp only [v]; rw [hcc]
      have hv1 : ¬ (GridEdge.horiz r' c' = GridEdge.vert (r - 1) c ∧ 0 < r) := fun h => by cases h.1
      have hv2 : ¬ (GridEdge.horiz r' c' = GridEdge.vert r c ∧ r + 1 < m) := fun h => by cases h.1
      rw [ite_false_rw hv1, ite_false_rw hv2, F2.add_zero, F2.add_zero, F2.right_distrib]
      have hA : ∀ (hp : r' * n + c' < m * n),
          (if (⟨r' * n + c', hp⟩ : Fin (m * n)) = v then (1 : F2) else 0) * cvec e =
          if GridEdge.horiz r' c' = GridEdge.horiz r c ∧ c + 1 < n then cvec e else 0 := by
        intro hp
        by_cases hs : r' = r ∧ c' = c
        · rcases hs with ⟨rfl, rfl⟩
          rw [ite_true_rw ((hsrc hp).mpr ⟨rfl, rfl⟩), ite_true_rw ⟨rfl, hb.2.1⟩, F2.one_mul]
        · rw [ite_false_rw (fun h => hs ((hsrc hp).mp h)),
              ite_false_rw (fun h => hs (by cases h.1; exact ⟨rfl, rfl⟩)), F2.zero_mul]
      have hB : ∀ (hp : r' * n + (c' + 1) < m * n),
          (if (⟨r' * n + (c' + 1), hp⟩ : Fin (m * n)) = v then (1 : F2) else 0) * cvec e =
          if GridEdge.horiz r' c' = GridEdge.horiz r (c - 1) ∧ 0 < c then cvec e else 0 := by
        intro hp
        by_cases hd : r' = r ∧ c' + 1 = c
        · rcases hd with ⟨rfl, hcc⟩
          have hc'e : c' = c - 1 := by omega
          rw [ite_true_rw ((hdst hp).mpr ⟨rfl, hcc⟩), ite_true_rw ⟨by rw [hc'e], by omega⟩, F2.one_mul]
        · rw [ite_false_rw (fun h => hd ((hdst hp).mp h)),
              ite_false_rw (fun h => hd (by cases h.1; exact ⟨rfl, by omega⟩)), F2.zero_mul]
      rw [F2.add_comm]
      exact congr (congrArg (· + ·) (hB _)) (hA _)
    | vert r' c' =>
      have hb := (mem_activeEdges_vert cfg).mp (he ▸ List.get_mem _ e)
      rw [gridGraph_src_vert he, gridGraph_dst_vert he]
      have hdm1 := div_mod_cell (r := r') (c := c') (n := n) hb.2.1
      have hdm2 := div_mod_cell (r := r' + 1) (c := c') (n := n) hb.2.1
      have hdmv := div_mod_cell (r := r) (c := c) (n := n) hc
      have hsrc : ∀ (hp : r' * n + c' < m * n), ((⟨r' * n + c', hp⟩ : Fin (m * n)) = v) ↔ (r' = r ∧ c' = c) := by
        intro hp; constructor
        · intro heq
          have hv : r' * n + c' = r * n + c := congrArg Fin.val heq
          exact ⟨by rw [← hdm1.1, ← hdmv.1, hv], by rw [← hdm1.2, ← hdmv.2, hv]⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hdst : ∀ (hp : (r' + 1) * n + c' < m * n), ((⟨(r' + 1) * n + c', hp⟩ : Fin (m * n)) = v) ↔ (r' + 1 = r ∧ c' = c) := by
        intro hp; constructor
        · intro heq
          have hv : (r' + 1) * n + c' = r * n + c := congrArg Fin.val heq
          exact ⟨by rw [← hdm2.1, ← hdmv.1, hv], by rw [← hdm2.2, ← hdmv.2, hv]⟩
        · rintro ⟨hrr, rfl⟩; apply Fin.ext; dsimp only [v]; rw [hrr]
      have hh1 : ¬ (GridEdge.vert r' c' = GridEdge.horiz r (c - 1) ∧ 0 < c) := fun h => by cases h.1
      have hh2 : ¬ (GridEdge.vert r' c' = GridEdge.horiz r c ∧ c + 1 < n) := fun h => by cases h.1
      rw [ite_false_rw hh1, ite_false_rw hh2, F2.zero_add, F2.zero_add, F2.right_distrib]
      have hA : ∀ (hp : r' * n + c' < m * n),
          (if (⟨r' * n + c', hp⟩ : Fin (m * n)) = v then (1 : F2) else 0) * cvec e =
          if GridEdge.vert r' c' = GridEdge.vert r c ∧ r + 1 < m then cvec e else 0 := by
        intro hp
        by_cases hs : r' = r ∧ c' = c
        · rcases hs with ⟨rfl, rfl⟩
          rw [ite_true_rw ((hsrc hp).mpr ⟨rfl, rfl⟩), ite_true_rw ⟨rfl, hb.1⟩, F2.one_mul]
        · rw [ite_false_rw (fun h => hs ((hsrc hp).mp h)),
              ite_false_rw (fun h => hs (by cases h.1; exact ⟨rfl, rfl⟩)), F2.zero_mul]
      have hB : ∀ (hp : (r' + 1) * n + c' < m * n),
          (if (⟨(r' + 1) * n + c', hp⟩ : Fin (m * n)) = v then (1 : F2) else 0) * cvec e =
          if GridEdge.vert r' c' = GridEdge.vert (r - 1) c ∧ 0 < r then cvec e else 0 := by
        intro hp
        by_cases hd : r' + 1 = r ∧ c' = c
        · rcases hd with ⟨hrr, rfl⟩
          have hr'e : r' = r - 1 := by omega
          rw [ite_true_rw ((hdst hp).mpr ⟨hrr, rfl⟩), ite_true_rw ⟨by rw [hr'e], by omega⟩, F2.one_mul]
        · rw [ite_false_rw (fun h => hd ((hdst hp).mp h)),
              ite_false_rw (fun h => hd (by cases h.1; exact ⟨by omega, rfl⟩)), F2.zero_mul]
      rw [F2.add_comm]
      exact congr (congrArg (· + ·) (hB _)) (hA _)
  -- Helper: sum of (if activeEdges.get e = ge then cvec e else 0) equals lookup in activeEdges
  have hlookup : ∀ (ge : GridEdge),
      f2Sum (fun e : Fin (gridGraph m n cfg).E =>
        if (activeEdges m n cfg).get e = ge then cvec e else 0) =
      if h : ge ∈ activeEdges m n cfg then
        cvec (findIdxIn (activeEdges m n cfg) ge h)
      else 0 := by
    intro ge
    by_cases hmem : ge ∈ activeEdges m n cfg
    · rw [dite_pos_rw hmem]
      let k := findIdxIn (activeEdges m n cfg) ge hmem
      calc
        f2Sum (fun e => if (activeEdges m n cfg).get e = ge then cvec e else 0)
            = f2Sum (fun e => if e = k then cvec e else 0) := by
              apply f2Sum_congr; intro e
              by_cases hek : e = k
              · rw [ite_true_rw (by rw [hek]; exact get_findIdxIn _ _ hmem), ite_true_rw hek]
              · have hne : (activeEdges m n cfg).get e ≠ ge := by
                  intro heq
                  apply hek
                  have h1 := findIdxIn_get (activeEdges_nodup m n cfg) e (List.get_mem _ e)
                  rw [← h1]
                  exact findIdxIn_eq_of_eq (List.get_mem _ e) hmem heq
                rw [ite_false_rw hne, ite_false_rw hek]
        _ = cvec k := f2Sum_ite_eq k cvec
    · rw [dite_neg_rw hmem]
      calc
        f2Sum (fun e => if (activeEdges m n cfg).get e = ge then cvec e else 0)
            = f2Sum (fun _ : Fin (gridGraph m n cfg).E => (0 : F2)) := by
              apply f2Sum_congr; intro e
              exact ite_false_rw (fun heq => hmem (heq ▸ List.get_mem _ e))
        _ = 0 := f2Sum_zero _
  change f2Sum (fun e : Fin (gridGraph m n cfg).E => incMat (gridGraph m n cfg) v e * cvec e) = _
  rw [f2Sum_congr hterm, f2Sum_add, f2Sum_add, f2Sum_add]
  have hfold : ∀ (P : Prop) [Decidable P] (ge : GridEdge),
      f2Sum (fun e : Fin (gridGraph m n cfg).E =>
        if (activeEdges m n cfg).get e = ge ∧ P then cvec e else 0) =
      if P then (if h : ge ∈ activeEdges m n cfg then
        cvec (findIdxIn (activeEdges m n cfg) ge h) else 0) else 0 := by
    intro P _ ge
    by_cases hp : P
    · rw [ite_true_rw hp, ← hlookup ge]
      apply f2Sum_congr; intro e
      by_cases heq : (activeEdges m n cfg).get e = ge
      · rw [ite_true_rw ⟨heq, hp⟩, ite_true_rw heq]
      · rw [ite_false_rw (fun h => heq h.1), ite_false_rw heq]
    · rw [ite_false_rw hp]
      calc
        f2Sum (fun e => if (activeEdges m n cfg).get e = ge ∧ P then cvec e else 0)
            = f2Sum (fun _ => (0 : F2)) := f2Sum_congr (fun e => ite_false_rw (fun h => hp h.2))
        _ = 0 := f2Sum_zero _
  rw [hfold (0 < c) (GridEdge.horiz r (c - 1)),
      hfold (c + 1 < n) (GridEdge.horiz r c),
      hfold (0 < r) (GridEdge.vert (r - 1) c),
      hfold (r + 1 < m) (GridEdge.vert r c)]
  rfl

-- Vertical prefix sum helper over Nat for 2D grid potential integration
private def prefixSumF2 (g : Nat → F2) : Nat → F2
  | 0 => 0
  | k + 1 => prefixSumF2 g k + g k

private theorem prefixSumF2_zero (k : Nat) : prefixSumF2 (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [prefixSumF2, ih, F2.zero_add]

private theorem prefixSumF2_add (g1 g2 : Nat → F2) (k : Nat) :
    prefixSumF2 (fun i => g1 i + g2 i) k = prefixSumF2 g1 k + prefixSumF2 g2 k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [prefixSumF2, ih]
    rw [F2.add_assoc, ← F2.add_assoc (prefixSumF2 g2 j), F2.add_comm (prefixSumF2 g2 j),
        F2.add_assoc, ← F2.add_assoc]

private theorem prefixSumF2_telescope (h : Nat → F2) (k : Nat) :
    prefixSumF2 (fun i => h i + h (i + 1)) k = h 0 + h k := by
  induction k with
  | zero => exact (F2.add_self (h 0)).symm
  | succ j ih =>
    simp only [prefixSumF2, ih]
    rw [F2.add_assoc, ← F2.add_assoc (h j), F2.add_self, F2.zero_add]

private theorem prefixSumF2_congr {g1 g2 : Nat → F2} {k : Nat} (h : ∀ i, i < k → g1 i = g2 i) :
    prefixSumF2 g1 k = prefixSumF2 g2 k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [prefixSumF2]
    rw [ih (fun i hi => h i (by omega)), h j (Nat.lt_succ_self j)]

/-- Universal Chokwe Sona Short Exact Sequence:
    `0 -> ker(d_T^T) -> Fix(plaitStep m n cfg) -> Bicycle(T) -> 0`,
    proving `c_P(m, n, cfg) = k(T) + dim(C(T) cap C*(T))` for ALL `m >= 1, n >= 1` and ALL `cfg`! -/
theorem sona_plait_short_exact_and_loop_law {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (cfg : GridCfg m n) :
    sonaPlaitLoops m n hn cfg = compDim (gridGraph m n cfg) + bicycleDim (gridGraph m n cfg) := by
  have hrn := subspace_rank_nullity (fixSub (plaitStep m n hn cfg)) (plaitToEdge m n cfg)
  rw [dim_fixSub_eq_numCycles (plaitStep_isBij m n hn cfg)] at hrn
  -- 1. Kernel dimension: dim (subKer (fixSub plaitStep) plaitToEdge) = compDim
  have hker_dim : dim (subKer (fixSub (plaitStep m n hn cfg)) (plaitToEdge m n cfg)) =
                  compDim (gridGraph m n cfg) := by
    let lift : Vec (gridGraph m n cfg).V → Vec (4 * m * n) := fun x s =>
      x ⟨decR s * n + decC s, cell_lt_mul (dec_lt hn s).1 (dec_lt hn s).2⟩
    let proj : Vec (4 * m * n) → Vec (gridGraph m n cfg).V := fun f v =>
      have hr : v.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr v.isLt
      have hc : v.val % n < n := Nat.mod_lt v.val hn
      f (encState m n (v.val / n) (v.val % n) false false hr hc)
    apply dim_eq_of_bij proj lift
    · -- f in subKer => proj f in ker(coboundary)
      intro f ⟨hfix, hzero⟩
      have heqs := (fixSub_plaitStep_iff hn cfg f).mp hfix
      -- First prove f is constant on all 4 corners of every cell (r, c)
      have hconst_all : ∀ (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n),
          f (encState m n r c dr dc hr hc) = f (encState m n r c false false hr hc) := by
        intro r c dr dc hr hc
        have htop_e : f (encState m n r c false false hr hc) = f (encState m n r c false true hr hc) := by
          by_cases hr0 : r = 0
          · rw [encState_congr hr0 rfl, encState_congr hr0 rfl]; exact heqs.1 c hc (by omega)
          · have hve := heqs.2.2.2.2.2 (r - 1) c (by omega) hc
            have hreq : r - 1 + 1 = r := by omega
            by_cases ht : cfg.vTrans (r - 1) c = true
            · rw [ite_true_rw ht] at hve
              have hmem : GridEdge.vert (r - 1) c ∈ activeEdges m n cfg :=
                (mem_activeEdges_vert cfg).mpr ⟨by omega, hc, ht⟩
              let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.vert (r - 1) c) hmem
              have he0 : plaitToEdgeFn m n cfg f e = 0 := congrFun hzero e
              have hget : (activeEdges m n cfg).get e = GridEdge.vert (r - 1) c := get_findIdxIn _ _ hmem
              rw [plaitToEdgeFn_vert f hget] at he0
              have h1 := (F2.add_eq_zero_iff _ _).mp he0
              have h3 := hve.2.symm.trans h1
              simpa [hreq] using h3
            · rw [ite_false_rw ht] at hve
              simpa [hreq] using hve.2
        have hleft_e : f (encState m n r c false false hr hc) = f (encState m n r c true false hr hc) := by
          by_cases hc0 : c = 0
          · rw [encState_congr rfl hc0, encState_congr rfl hc0]; exact heqs.2.2.1 r hr hn
          · have hhe := heqs.2.2.2.2.1 r (c - 1) hr (by omega)
            have hceq : c - 1 + 1 = c := by omega
            by_cases ht : cfg.hTrans r (c - 1) = true
            · rw [ite_true_rw ht] at hhe
              have hmem : GridEdge.horiz r (c - 1) ∈ activeEdges m n cfg :=
                (mem_activeEdges_horiz cfg).mpr ⟨hr, by omega, ht⟩
              let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.horiz r (c - 1)) hmem
              have he0 : plaitToEdgeFn m n cfg f e = 0 := congrFun hzero e
              have hget : (activeEdges m n cfg).get e = GridEdge.horiz r (c - 1) := get_findIdxIn _ _ hmem
              rw [plaitToEdgeFn_horiz f hget] at he0
              have h1 := (F2.add_eq_zero_iff _ _).mp he0
              have h3 := hhe.2.symm.trans h1
              simpa [hceq] using h3
            · rw [ite_false_rw ht] at hhe
              simpa [hceq] using hhe.2
        have hright_e : f (encState m n r c false true hr hc) = f (encState m n r c true true hr hc) := by
          by_cases hcn : c + 1 < n
          · have hhe := heqs.2.2.2.2.1 r c hr hcn
            by_cases ht : cfg.hTrans r c = true
            · rw [ite_true_rw ht] at hhe
              have hmem : GridEdge.horiz r c ∈ activeEdges m n cfg :=
                (mem_activeEdges_horiz cfg).mpr ⟨hr, hcn, ht⟩
              let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.horiz r c) hmem
              have he0 : plaitToEdgeFn m n cfg f e = 0 := congrFun hzero e
              have hget : (activeEdges m n cfg).get e = GridEdge.horiz r c := get_findIdxIn _ _ hmem
              rw [plaitToEdgeFn_horiz f hget] at he0
              have h1 := (F2.add_eq_zero_iff _ _).mp he0
              exact hhe.1.trans h1.symm
            · rw [ite_false_rw ht] at hhe; exact hhe.1
          · have hce : c = n - 1 := by omega
            rw [encState_congr rfl hce, encState_congr rfl hce]
            exact heqs.2.2.2.1 r hr hn
        cases dr <;> cases dc
        · rfl
        · exact htop_e.symm
        · exact hleft_e.symm
        · exact (htop_e.trans hright_e).symm
      funext e
      rw [coboundary_apply]
      have he0 : plaitToEdgeFn m n cfg f e = 0 := congrFun hzero e
      cases hge : (activeEdges m n cfg).get e with
      | horiz r c =>
        have hb := (mem_activeEdges_horiz cfg).mp (hge ▸ List.get_mem _ e)
        rw [gridGraph_src_horiz hge, gridGraph_dst_horiz hge]
        rw [plaitToEdgeFn_horiz f hge] at he0
        have hdm1 := div_mod_cell (r := r) (c := c) (n := n) (by omega)
        have hdm2 := div_mod_cell (r := r) (c := c + 1) (n := n) hb.2.1
        dsimp only [proj]
        have heq1 : ∀ (hr1 : (r * n + c) / n < m) (hc1 : (r * n + c) % n < n),
            f (encState m n ((r * n + c) / n) ((r * n + c) % n) false false hr1 hc1) =
            f (encState m n r c true true hb.1 (by omega)) := by
          intro hr1 hc1
          rw [encState_congr hdm1.1 hdm1.2]
          exact (hconst_all r c true true hb.1 (by omega)).symm
        have heq2 : ∀ (hr2 : (r * n + (c + 1)) / n < m) (hc2 : (r * n + (c + 1)) % n < n),
            f (encState m n ((r * n + (c + 1)) / n) ((r * n + (c + 1)) % n) false false hr2 hc2) =
            f (encState m n r (c + 1) true false hb.1 hb.2.1) := by
          intro hr2 hc2
          rw [encState_congr hdm2.1 hdm2.2]
          exact (hconst_all r (c + 1) true false hb.1 hb.2.1).symm
        rw [heq1, heq2]; exact he0
      | vert r c =>
        have hb := (mem_activeEdges_vert cfg).mp (hge ▸ List.get_mem _ e)
        rw [gridGraph_src_vert hge, gridGraph_dst_vert hge]
        rw [plaitToEdgeFn_vert f hge] at he0
        have hdm1 := div_mod_cell (r := r) (c := c) (n := n) hb.2.1
        have hdm2 := div_mod_cell (r := r + 1) (c := c) (n := n) hb.2.1
        dsimp only [proj]
        have heq1 : ∀ (hr1 : (r * n + c) / n < m) (hc1 : (r * n + c) % n < n),
            f (encState m n ((r * n + c) / n) ((r * n + c) % n) false false hr1 hc1) =
            f (encState m n r c true true (by omega) hb.2.1) := by
          intro hr1 hc1
          rw [encState_congr hdm1.1 hdm1.2]
          exact (hconst_all r c true true (by omega) hb.2.1).symm
        have heq2 : ∀ (hr2 : ((r + 1) * n + c) / n < m) (hc2 : ((r + 1) * n + c) % n < n),
            f (encState m n (((r + 1) * n + c) / n) (((r + 1) * n + c) % n) false false hr2 hc2) =
            f (encState m n (r + 1) c false true hb.1 hb.2.1) := by
          intro hr2 hc2
          rw [encState_congr hdm2.1 hdm2.2]
          exact (hconst_all (r + 1) c false true hb.1 hb.2.1).symm
        rw [heq1, heq2]; exact he0
    · -- x in ker(coboundary) => lift x in subKer
      intro x hx
      have hheq : ∀ (r c : Nat) (hr : r < m) (hc : c + 1 < n), cfg.hTrans r c = true →
          x ⟨r * n + c, cell_lt_mul hr (by omega)⟩ = x ⟨r * n + (c + 1), cell_lt_mul hr hc⟩ := by
        intro r c hr hc ht
        have hmem : GridEdge.horiz r c ∈ activeEdges m n cfg :=
          (mem_activeEdges_horiz cfg).mpr ⟨hr, hc, ht⟩
        let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.horiz r c) hmem
        have h0 : (coboundaryMap (gridGraph m n cfg)).fn x e = 0 := congrFun hx e
        rw [coboundary_apply] at h0
        have hget : (activeEdges m n cfg).get e = GridEdge.horiz r c := get_findIdxIn _ _ hmem
        rw [gridGraph_src_horiz hget, gridGraph_dst_horiz hget] at h0
        exact (F2.add_eq_zero_iff _ _).mp h0
      have hveq : ∀ (r c : Nat) (hr : r + 1 < m) (hc : c < n), cfg.vTrans r c = true →
          x ⟨r * n + c, cell_lt_mul (by omega) hc⟩ = x ⟨(r + 1) * n + c, cell_lt_mul hr hc⟩ := by
        intro r c hr hc ht
        have hmem : GridEdge.vert r c ∈ activeEdges m n cfg :=
          (mem_activeEdges_vert cfg).mpr ⟨hr, hc, ht⟩
        let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.vert r c) hmem
        have h0 : (coboundaryMap (gridGraph m n cfg)).fn x e = 0 := congrFun hx e
        rw [coboundary_apply] at h0
        have hget : (activeEdges m n cfg).get e = GridEdge.vert r c := get_findIdxIn _ _ hmem
        rw [gridGraph_src_vert hget, gridGraph_dst_vert hget] at h0
        exact (F2.add_eq_zero_iff _ _).mp h0
      have hlift_enc : ∀ (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n),
          lift x (encState m n r c dr dc hr hc) = x ⟨r * n + c, cell_lt_mul hr hc⟩ := by
        intro r c dr dc hr hc
        unfold lift
        have hd := dec_enc dr dc hr hc
        simp only [hd.1, hd.2.1]
      refine ⟨(fixSub_plaitStep_iff hn cfg (lift x)).mpr ?_, ?_⟩
      · refine ⟨fun c hc hm => by rw [hlift_enc, hlift_enc],
                fun c hc hm => by rw [hlift_enc, hlift_enc],
                fun r hr hn0 => by rw [hlift_enc, hlift_enc],
                fun r hr hn1 => by rw [hlift_enc, hlift_enc], ?_, ?_⟩
        · intro r c hr hc
          by_cases ht : cfg.hTrans r c = true
          · rw [ite_true_rw ht, hlift_enc, hlift_enc, hlift_enc, hlift_enc]
            exact ⟨hheq r c hr hc ht, hheq r c hr hc ht⟩
          · rw [ite_false_rw ht, hlift_enc, hlift_enc, hlift_enc, hlift_enc]
            exact ⟨rfl, rfl⟩
        · intro r c hr hc
          by_cases ht : cfg.vTrans r c = true
          · rw [ite_true_rw ht, hlift_enc, hlift_enc, hlift_enc, hlift_enc]
            exact ⟨hveq r c hr hc ht, hveq r c hr hc ht⟩
          · rw [ite_false_rw ht, hlift_enc, hlift_enc, hlift_enc, hlift_enc]
            exact ⟨rfl, rfl⟩
      · funext e
        change plaitToEdgeFn m n cfg (lift x) e = 0
        cases hge : (activeEdges m n cfg).get e with
        | horiz r c =>
          have hb := (mem_activeEdges_horiz cfg).mp (hge ▸ List.get_mem _ e)
          rw [plaitToEdgeFn_horiz _ hge, hlift_enc, hlift_enc, hheq r c hb.1 hb.2.1 hb.2.2, F2.add_self]
        | vert r c =>
          have hb := (mem_activeEdges_vert cfg).mp (hge ▸ List.get_mem _ e)
          rw [plaitToEdgeFn_vert _ hge, hlift_enc, hlift_enc, hveq r c hb.1 hb.2.1 hb.2.2, F2.add_self]
    · -- lift (proj f) = f for f in subKer
      intro f ⟨hfix, hzero⟩
      have heqs := (fixSub_plaitStep_iff hn cfg f).mp hfix
      have hconst : ∀ (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n),
          f (encState m n r c dr dc hr hc) = f (encState m n r c false false hr hc) := by
        intro r c dr dc hr hc
        have htop_e : f (encState m n r c false false hr hc) = f (encState m n r c false true hr hc) := by
          by_cases hr0 : r = 0
          · rw [encState_congr hr0 rfl, encState_congr hr0 rfl]; exact heqs.1 c hc (by omega)
          · have hve := heqs.2.2.2.2.2 (r - 1) c (by omega) hc
            have hreq : r - 1 + 1 = r := by omega
            by_cases ht : cfg.vTrans (r - 1) c = true
            · rw [ite_true_rw ht] at hve
              have hmem : GridEdge.vert (r - 1) c ∈ activeEdges m n cfg :=
                (mem_activeEdges_vert cfg).mpr ⟨by omega, hc, ht⟩
              let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.vert (r - 1) c) hmem
              have he0 : plaitToEdgeFn m n cfg f e = 0 := congrFun hzero e
              have hget : (activeEdges m n cfg).get e = GridEdge.vert (r - 1) c := get_findIdxIn _ _ hmem
              rw [plaitToEdgeFn_vert f hget] at he0
              have h1 := (F2.add_eq_zero_iff _ _).mp he0
              simpa [hreq] using hve.2.symm.trans h1
            · rw [ite_false_rw ht] at hve; simpa [hreq] using hve.2
        have hleft_e : f (encState m n r c false false hr hc) = f (encState m n r c true false hr hc) := by
          by_cases hc0 : c = 0
          · rw [encState_congr rfl hc0, encState_congr rfl hc0]; exact heqs.2.2.1 r hr hn
          · have hhe := heqs.2.2.2.2.1 r (c - 1) hr (by omega)
            have hceq : c - 1 + 1 = c := by omega
            by_cases ht : cfg.hTrans r (c - 1) = true
            · rw [ite_true_rw ht] at hhe
              have hmem : GridEdge.horiz r (c - 1) ∈ activeEdges m n cfg :=
                (mem_activeEdges_horiz cfg).mpr ⟨hr, by omega, ht⟩
              let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.horiz r (c - 1)) hmem
              have he0 : plaitToEdgeFn m n cfg f e = 0 := congrFun hzero e
              have hget : (activeEdges m n cfg).get e = GridEdge.horiz r (c - 1) := get_findIdxIn _ _ hmem
              rw [plaitToEdgeFn_horiz f hget] at he0
              have h1 := (F2.add_eq_zero_iff _ _).mp he0
              simpa [hceq] using hhe.2.symm.trans h1
            · rw [ite_false_rw ht] at hhe; simpa [hceq] using hhe.2
        have hright_e : f (encState m n r c false true hr hc) = f (encState m n r c true true hr hc) := by
          by_cases hcn : c + 1 < n
          · have hhe := heqs.2.2.2.2.1 r c hr hcn
            by_cases ht : cfg.hTrans r c = true
            · rw [ite_true_rw ht] at hhe
              have hmem : GridEdge.horiz r c ∈ activeEdges m n cfg :=
                (mem_activeEdges_horiz cfg).mpr ⟨hr, hcn, ht⟩
              let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.horiz r c) hmem
              have he0 : plaitToEdgeFn m n cfg f e = 0 := congrFun hzero e
              have hget : (activeEdges m n cfg).get e = GridEdge.horiz r c := get_findIdxIn _ _ hmem
              rw [plaitToEdgeFn_horiz f hget] at he0
              have h1 := (F2.add_eq_zero_iff _ _).mp he0
              exact hhe.1.trans h1.symm
            · rw [ite_false_rw ht] at hhe; exact hhe.1
          · have hce : c = n - 1 := by omega
            rw [encState_congr rfl hce, encState_congr rfl hce]
            exact heqs.2.2.2.1 r hr hn
        cases dr <;> cases dc
        · rfl
        · exact htop_e.symm
        · exact hleft_e.symm
        · exact (htop_e.trans hright_e).symm
      funext s
      unfold lift proj
      have hdm := div_mod_cell (r := decR s) (c := decC s) (n := n) (dec_lt hn s).2
      dsimp only
      rw [encState_congr hdm.1 hdm.2]
      conv => rhs; rw [← enc_dec hn s]
      exact (hconst (decR s) (decC s) (decDR s) (decDC s) (dec_lt hn s).1 (dec_lt hn s).2).symm
    · -- proj (lift x) = x
      intro x _
      funext v
      unfold proj lift
      dsimp only
      congr 1; apply Fin.ext; dsimp only
      rw [decR_enc, decC_enc, Nat.mul_comm]; exact Nat.div_add_mod v.val n
  -- 2. Image equals bicycleSpace(T) via 2D prefix-sum potential integration f(r,c,dr,dc) = p(r,c) + q(r+dr,c+dc)!
  have him_dim : dim (subIm (fixSub (plaitStep m n hn cfg)) (plaitToEdge m n cfg)) =
                 bicycleDim (gridGraph m n cfg) := by
    apply dim_eq_of_bij id id
    · -- Forward: f in Fix(plaitStep) => plaitToEdge f in Cycle(T) cap Cut(T)
      rintro cvec ⟨f, hfix, rfl⟩
      have heqs := (fixSub_plaitStep_iff hn cfg f).mp hfix
      -- Define vertical jump dV(r, c) for 0 <= r < m, 0 <= c <= n and horizontal jump dH(r, c) for 0 <= r <= m, 0 <= c < n
      let dV : Nat → Nat → F2 := fun r c =>
        if hr : r < m then
          if hc : 0 < c ∧ c ≤ n then
            f (encState m n r (c - 1) false true hr (by omega)) +
            f (encState m n r (c - 1) true true hr (by omega))
          else 0
        else 0
      let dH : Nat → Nat → F2 := fun r c =>
        if hc : c < n then
          if hr : r < m then
            f (encState m n r c false false hr hc) +
            f (encState m n r c false true hr hc)
          else 0
        else 0
      -- Compatibility of dV on the left side of cell (r, c)
      have hdV_left : ∀ (r c : Nat) (hr : r < m) (hc : c < n),
          f (encState m n r c false false hr hc) + f (encState m n r c true false hr hc) = dV r c := by
        intro r c hr hc
        unfold dV; rw [dite_pos_rw hr]
        by_cases hc0 : c = 0
        · subst hc0; rw [dite_neg_rw (by omega), heqs.2.2.1 r hr hc, F2.add_self]
        · rw [dite_pos_rw (show 0 < c ∧ c ≤ n by omega)]
          have hhe := heqs.2.2.2.2.1 r (c - 1) hr (by omega)
          have hceq : c - 1 + 1 = c := by omega
          by_cases ht : cfg.hTrans r (c - 1) = true
          · rw [ite_true_rw ht] at hhe
            have h1 : f (encState m n r (c - 1) false true hr (by omega)) =
                      f (encState m n r c true false hr hc) := by simpa [hceq] using hhe.1
            have h2 : f (encState m n r (c - 1) true true hr (by omega)) =
                      f (encState m n r c false false hr hc) := by simpa [hceq] using hhe.2
            rw [h1, h2, F2.add_comm]
          · rw [ite_false_rw ht] at hhe
            have h2 : f (encState m n r c false false hr hc) =
                      f (encState m n r c true false hr hc) := by simpa [hceq] using hhe.2
            rw [hhe.1, h2, F2.add_self, F2.add_self]
      have hdV_right : ∀ (r c : Nat) (hr : r < m) (hc : c < n),
          f (encState m n r c false true hr hc) + f (encState m n r c true true hr hc) = dV r (c + 1) := by
        intro r c hr hc
        unfold dV; rw [dite_pos_rw hr, dite_pos_rw (show 0 < c + 1 ∧ c + 1 ≤ n by omega)]
        simp
      have hdH_bot : ∀ (r c : Nat) (hr : r < m) (hc : c < n),
          f (encState m n r c true false hr hc) + f (encState m n r c true true hr hc) = dH (r + 1) c := by
        intro r c hr hc
        unfold dH; rw [dite_pos_rw hc]
        by_cases hrm : r + 1 < m
        · rw [dite_pos_rw hrm]
          have hve := heqs.2.2.2.2.2 r c hrm hc
          by_cases ht : cfg.vTrans r c = true
          · rw [ite_true_rw ht] at hve
            rw [hve.1, hve.2, F2.add_comm]
          · rw [ite_false_rw ht] at hve
            rw [hve.1, hve.2, F2.add_self, F2.add_self]
        · rw [dite_neg_rw hrm]
          have hre : r = m - 1 := by omega
          have hb := heqs.2.2.2.1 -- Wait: hbot is heqs.2.1!
          have hbot := heqs.2.1 c hc hm
          have h1 : f (encState m n r c true false hr hc) = f (encState m n r c true true hr hc) := by
            simpa [hre] using hbot
          rw [h1, F2.add_self]
      have hdH_top0 : ∀ (c : Nat) (hc : c < n), dH 0 c = 0 := by
        intro c hc
        have hm0 : 0 < m := by omega
        unfold dH; rw [dite_pos_rw hc, dite_pos_rw hm0, heqs.1 c hc hm0, F2.add_self]
      -- Zero curl on every unit square (r, c): dV r c + dV r (c+1) = dH r c + dH (r+1) c!
      have hcurl : ∀ (r c : Nat) (hr : r < m) (hc : c < n),
          dV r c + dV r (c + 1) = dH r c + dH (r + 1) c := by
        intro r c hr hc
        rw [← hdV_left r c hr hc, ← hdV_right r c hr hc, ← hdH_bot r c hr hc]
        have htop : dH r c = f (encState m n r c false false hr hc) +
                             f (encState m n r c false true hr hc) := by
          unfold dH; rw [dite_pos_rw hc, dite_pos_rw hr]
        rw [htop]
        generalize f (encState m n r c false false hr hc) = a
        generalize f (encState m n r c true false hr hc) = b
        generalize f (encState m n r c false true hr hc) = c1
        generalize f (encState m n r c true true hr hc) = d1
        cases a <;> cases b <;> cases c1 <;> cases d1 <;> rfl
      -- Integrate corner potential q(r, c) = prefixSumF2 (fun i => dV i c) r
      let q : Nat → Nat → F2 := fun r c => prefixSumF2 (fun i => dV i c) r
      have hq_diffV : ∀ (r c : Nat), q r c + q (r + 1) c = dV r c := by
        intro r c
        change q r c + (q r c + dV r c) = dV r c
        rw [← F2.add_assoc, F2.add_self, F2.zero_add]
      have hq_diffH : ∀ (r c : Nat), r ≤ m → c < n → q r c + q r (c + 1) = dH r c := by
        intro r c hr hc
        unfold q
        rw [← prefixSumF2_add]
        have hcon : prefixSumF2 (fun i => dV i c + dV i (c + 1)) r =
                    prefixSumF2 (fun i => dH i c + dH (i + 1) c) r :=
          prefixSumF2_congr (fun i hi => hcurl i c (by omega) hc)
        rw [hcon, prefixSumF2_telescope, hdH_top0 c hc, F2.zero_add]
      -- Vertex potential p(v) = f(r, c, 0, 0) + q(r, c)
      let p : Vec (gridGraph m n cfg).V := fun v =>
        have hr : v.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr v.isLt
        have hc : v.val % n < n := Nat.mod_lt v.val hn
        f (encState m n (v.val / n) (v.val % n) false false hr hc) + q (v.val / n) (v.val % n)
      -- Verify f(r, c, dr, dc) = p(r, c) + q(r + dr, c + dc) on ALL 4 corners of every cell!
      have hfpq : ∀ (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n),
          f (encState m n r c dr dc hr hc) =
          p ⟨r * n + c, cell_lt_mul hr hc⟩ +
          q (r + if dr then 1 else 0) (c + if dc then 1 else 0) := by
        intro r c dr dc hr hc
        have hdm := div_mod_cell (r := r) (c := c) (n := n) hc
        have hp_eq : p ⟨r * n + c, cell_lt_mul hr hc⟩ =
            f (encState m n r c false false hr hc) + q r c := by
          unfold p; dsimp only; simp only [hdm.1, hdm.2]
        rw [hp_eq]
        have htop : f (encState m n r c false false hr hc) + f (encState m n r c false true hr hc) =
                    q r c + q r (c + 1) := by
          rw [hq_diffH r c (by omega) hc]; unfold dH; rw [dite_pos_rw hc, dite_pos_rw hr]
        have hleft : f (encState m n r c false false hr hc) + f (encState m n r c true false hr hc) =
                     q r c + q (r + 1) c := by
          rw [hq_diffV r c, hdV_left r c hr hc]
        have hright : f (encState m n r c false true hr hc) + f (encState m n r c true true hr hc) =
                      q r (c + 1) + q (r + 1) (c + 1) := by
          rw [hq_diffV r (c + 1), hdV_right r c hr hc]
        cases dr <;> cases dc <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        · rw [F2.add_assoc, F2.add_self, F2.add_zero]
        · rw [F2.add_assoc, ← htop, ← F2.add_assoc, F2.add_self, F2.zero_add]
        · rw [F2.add_assoc, ← hleft, ← F2.add_assoc, F2.add_self, F2.zero_add]
        · -- (1, 1): f00 + q00 + q11 = f00 + (q00 + q01) + (q01 + q11) = f00 + (f00+f01) + (f01+f11) = f11!
          have hstep : q r c + q (r + 1) (c + 1) = (q r c + q r (c + 1)) + (q r (c + 1) + q (r + 1) (c + 1)) := by
            rw [F2.add_assoc, ← F2.add_assoc (q r (c + 1)), F2.add_self, F2.zero_add]
          rw [F2.add_assoc, hstep, ← htop, ← hright]
          generalize f (encState m n r c false false hr hc) = a
          generalize f (encState m n r c false true hr hc) = b
          generalize f (encState m n r c true true hr hc) = c1
          cases a <;> cases b <;> cases c1 <;> rfl
      -- Conclude plaitToEdge f = coboundary p (so in cutSpace!) AND is in cycleSpace!
      have hcut_eq : (coboundaryMap (gridGraph m n cfg)).fn p = (plaitToEdge m n cfg).fn f := by
        funext e
        rw [coboundary_apply]
        change p ((gridGraph m n cfg).src e) + p ((gridGraph m n cfg).dst e) = plaitToEdgeFn m n cfg f e
        cases hge : (activeEdges m n cfg).get e with
        | horiz r c =>
          have hb := (mem_activeEdges_horiz cfg).mp (hge ▸ List.get_mem _ e)
          rw [gridGraph_src_horiz hge, gridGraph_dst_horiz hge, plaitToEdgeFn_horiz f hge]
          rw [hfpq r c true true hb.1 (by omega), hfpq r (c + 1) true false hb.1 hb.2.1]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          generalize p ⟨r * n + c, cell_lt_mul hb.1 (by omega)⟩ = p1
          generalize p ⟨r * n + (c + 1), cell_lt_mul hb.1 hb.2.1⟩ = p2
          generalize q (r + 1) (c + 1) = q1
          cases p1 <;> cases p2 <;> cases q1 <;> rfl
        | vert r c =>
          have hb := (mem_activeEdges_vert cfg).mp (hge ▸ List.get_mem _ e)
          rw [gridGraph_src_vert hge, gridGraph_dst_vert hge, plaitToEdgeFn_vert f hge]
          rw [hfpq r c true true (by omega) hb.2.1, hfpq (r + 1) c false true hb.1 hb.2.1]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          generalize p ⟨r * n + c, cell_lt_mul (by omega) hb.2.1⟩ = p1
          generalize p ⟨(r + 1) * n + c, cell_lt_mul hb.1 hb.2.1⟩ = p2
          generalize q (r + 1) (c + 1) = q1
          cases p1 <;> cases p2 <;> cases q1 <;> rfl
      refine ⟨?_, ⟨p, hcut_eq⟩⟩
      -- Show plaitToEdge f in cycleSpace(T): around every cell (r, c), boundary = 0 by 4-corner cancellation!
      funext v
      have hr : v.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr v.isLt
      have hc : v.val % n < n := Nat.mod_lt v.val hn
      have hv_eq : v = ⟨(v.val / n) * n + (v.val % n), cell_lt_mul hr hc⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact (Nat.div_add_mod v.val n).symm
      rw [hv_eq, boundary_grid_cell cfg _ (v.val / n) (v.val % n) hr hc]
      let rr := v.val / n
      let cc := v.val % n
      change (if 0 < cc then evalHEdge ((plaitToEdge m n cfg).fn f) rr (cc - 1) else 0) +
             (if cc + 1 < n then evalHEdge ((plaitToEdge m n cfg).fn f) rr cc else 0) +
             (if 0 < rr then evalVEdge ((plaitToEdge m n cfg).fn f) (rr - 1) cc else 0) +
             (if rr + 1 < m then evalVEdge ((plaitToEdge m n cfg).fn f) rr cc else 0) = 0
      -- Show each of the 4 incident terms equals the corresponding dV / dH jump!
      have hevalH : ∀ (r' c' : Nat) (hr' : r' < m) (hc' : c' + 1 < n),
          evalHEdge ((plaitToEdge m n cfg).fn f) r' c' = dV r' (c' + 1) := by
        intro r' c' hr' hc'
        unfold evalHEdge
        by_cases ht : cfg.hTrans r' c' = true
        · have hmem : GridEdge.horiz r' c' ∈ activeEdges m n cfg :=
            (mem_activeEdges_horiz cfg).mpr ⟨hr', hc', ht⟩
          rw [dite_pos_rw hmem]
          let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.horiz r' c') hmem
          have hget : (activeEdges m n cfg).get e = GridEdge.horiz r' c' := get_findIdxIn _ _ hmem
          change plaitToEdgeFn m n cfg f e = dV r' (c' + 1)
          rw [plaitToEdgeFn_horiz f hget]
          have hhe := heqs.2.2.2.2.1 r' c' hr' hc'
          rw [ite_true_rw ht] at hhe
          rw [← hhe.1, F2.add_comm, hdV_right r' c' hr' (by omega)]
        · have hnm : GridEdge.horiz r' c' ∉ activeEdges m n cfg :=
            fun h => ht ((mem_activeEdges_horiz cfg).mp h).2.2
          rw [dite_neg_rw hnm, ← hdV_right r' c' hr' (by omega)]
          have hhe := heqs.2.2.2.2.1 r' c' hr' hc'
          rw [ite_false_rw ht] at hhe
          rw [hhe.1, F2.add_self]
      have hevalV : ∀ (r' c' : Nat) (hr' : r' + 1 < m) (hc' : c' < n),
          evalVEdge ((plaitToEdge m n cfg).fn f) r' c' = dH (r' + 1) c' := by
        intro r' c' hr' hc'
        unfold evalVEdge
        by_cases ht : cfg.vTrans r' c' = true
        · have hmem : GridEdge.vert r' c' ∈ activeEdges m n cfg :=
            (mem_activeEdges_vert cfg).mpr ⟨hr', hc', ht⟩
          rw [dite_pos_rw hmem]
          let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.vert r' c') hmem
          have hget : (activeEdges m n cfg).get e = GridEdge.vert r' c' := get_findIdxIn _ _ hmem
          change plaitToEdgeFn m n cfg f e = dH (r' + 1) c'
          rw [plaitToEdgeFn_vert f hget]
          have hve := heqs.2.2.2.2.2 r' c' hr' hc'
          rw [ite_true_rw ht] at hve
          rw [← hve.1, F2.add_comm, hdH_bot r' c' (by omega) hc']
        · have hnm : GridEdge.vert r' c' ∉ activeEdges m n cfg :=
            fun h => ht ((mem_activeEdges_vert cfg).mp h).2.2
          rw [dite_neg_rw hnm, ← hdH_bot r' c' (by omega) hc']
          have hve := heqs.2.2.2.2.2 r' c' hr' hc'
          rw [ite_false_rw ht] at hve
          rw [hve.1, F2.add_self]
      have ht1 : (if 0 < cc then evalHEdge ((plaitToEdge m n cfg).fn f) rr (cc - 1) else 0) = dV rr cc := by
        by_cases h0 : 0 < cc
        · rw [ite_true_rw h0, hevalH rr (cc - 1) hr (by omega)]
          have hcc : cc - 1 + 1 = cc := by omega
          rw [hcc]
        · rw [ite_false_rw h0]; unfold dV; rw [dite_pos_rw hr, dite_neg_rw (by omega)]
      have ht2 : (if cc + 1 < n then evalHEdge ((plaitToEdge m n cfg).fn f) rr cc else 0) = dV rr (cc + 1) := by
        by_cases hlt : cc + 1 < n
        · rw [ite_true_rw hlt, hevalH rr cc hr hlt]
        · rw [ite_false_rw hlt, ← hdV_right rr cc hr hc]
          have hce : cc = n - 1 := by omega
          have hrw := heqs.2.2.2.1 rr hr hn
          have h1 : f (encState m n rr cc false true hr hc) = f (encState m n rr cc true true hr hc) := by
            rw [encState_congr rfl hce, encState_congr rfl hce]; exact hrw
          rw [h1, F2.add_self]
      have ht3 : (if 0 < rr then evalVEdge ((plaitToEdge m n cfg).fn f) (rr - 1) cc else 0) = dH rr cc := by
        by_cases h0 : 0 < rr
        · rw [ite_true_rw h0, hevalV (rr - 1) cc (by omega) hc]
          have hrr : rr - 1 + 1 = rr := by omega
          rw [hrr]
        · rw [ite_false_rw h0]
          have hr0 : rr = 0 := Nat.eq_zero_of_not_pos h0
          rw [hr0, hdH_top0 cc hc]
      have ht4 : (if rr + 1 < m then evalVEdge ((plaitToEdge m n cfg).fn f) rr cc else 0) = dH (rr + 1) cc := by
        by_cases hlt : rr + 1 < m
        · rw [ite_true_rw hlt, hevalV rr cc hlt hc]
        · rw [ite_false_rw hlt]; unfold dH; rw [dite_pos_rw hc, dite_neg_rw hlt]
      rw [ht1, ht2, ht3, ht4, hcurl rr cc hr hc]
      change (dH rr cc + dH (rr + 1) cc) + dH rr cc + dH (rr + 1) cc = 0
      generalize dH rr cc = a; generalize dH (rr + 1) cc = b
      cases a <;> cases b <;> rfl
    · -- Backward (Surjectivity): cvec in Cycle(T) cap Cut(T) => construct f(r,c,dr,dc) = p(r,c) + q(r+dr,c+dc)!
      rintro cvec ⟨hcyc, p, hp⟩
      -- Integrate dual corner potential q(r, c) = sum_{i < r} evalH(i, c-1) for 1 <= c < n, else 0
      let dV : Nat → Nat → F2 := fun r c =>
        if 0 < c ∧ c < n then evalHEdge cvec r (c - 1) else 0
      let dH : Nat → Nat → F2 := fun r c =>
        if 0 < r ∧ r < m then evalVEdge cvec (r - 1) c else 0
      -- Cycle condition at every cell (r, c) says dV r c + dV r (c+1) = dH r c + dH (r+1) c!
      have hcurl : ∀ (r c : Nat) (hr : r < m) (hc : c < n),
          dV r c + dV r (c + 1) = dH r c + dH (r + 1) c := by
        intro r c hr hc
        have hb0 : (boundaryMap (gridGraph m n cfg)).fn cvec ⟨r * n + c, cell_lt_mul hr hc⟩ = 0 :=
          congrFun hcyc ⟨r * n + c, cell_lt_mul hr hc⟩
        rw [boundary_grid_cell cfg cvec r c hr hc] at hb0
        have h1 : (if 0 < c then evalHEdge cvec r (c - 1) else 0) = dV r c := by
          unfold dV
          by_cases h0 : 0 < c
          · rw [ite_true_rw h0, ite_true_rw ⟨h0, hc⟩]
          · rw [ite_false_rw h0, ite_false_rw (fun h => h0 h.1)]
        have h2 : (if c + 1 < n then evalHEdge cvec r c else 0) = dV r (c + 1) := by
          unfold dV
          by_cases hlt : c + 1 < n
          · rw [ite_true_rw hlt, ite_true_rw ⟨by omega, hlt⟩]; simp
          · rw [ite_false_rw hlt, ite_false_rw (fun h => hlt h.2)]
        have h3 : (if 0 < r then evalVEdge cvec (r - 1) c else 0) = dH r c := by
          unfold dH
          by_cases h0 : 0 < r
          · rw [ite_true_rw h0, ite_true_rw ⟨h0, hr⟩]
          · rw [ite_false_rw h0, ite_false_rw (fun h => h0 h.1)]
        have h4 : (if r + 1 < m then evalVEdge cvec r c else 0) = dH (r + 1) c := by
          unfold dH
          by_cases hlt : r + 1 < m
          · rw [ite_true_rw hlt, ite_true_rw ⟨by omega, hlt⟩]; simp
          · rw [ite_false_rw hlt, ite_false_rw (fun h => hlt h.2)]
        rw [h1, h2, h3, h4] at hb0
        generalize dV r c = a at hb0 ⊢
        generalize dV r (c + 1) = b at hb0 ⊢
        generalize dH r c = c1 at hb0 ⊢
        generalize dH (r + 1) c = d1 at hb0 ⊢
        cases a <;> cases b <;> cases c1 <;> cases d1 <;> first | rfl | cases hb0
      let q : Nat → Nat → F2 := fun r c => prefixSumF2 (fun i => dV i c) r
      have hq_diffV : ∀ (r c : Nat), q r c + q (r + 1) c = dV r c := by
        intro r c; change q r c + (q r c + dV r c) = dV r c
        rw [← F2.add_assoc, F2.add_self, F2.zero_add]
      have hq_diffH : ∀ (r c : Nat), r ≤ m → c < n → q r c + q r (c + 1) = dH r c := by
        intro r c hr hc
        unfold q
        rw [← prefixSumF2_add]
        have hcon : prefixSumF2 (fun i => dV i c + dV i (c + 1)) r =
                    prefixSumF2 (fun i => dH i c + dH (i + 1) c) r :=
          prefixSumF2_congr (fun i hi => hcurl i c (by omega) hc)
        rw [hcon, prefixSumF2_telescope]
        have hdH0 : dH 0 c = 0 := by unfold dH; rw [ite_false_rw (by omega)]
        rw [hdH0, F2.zero_add]
      have hq_col0 : ∀ r, q r 0 = 0 := fun r => by
        unfold q
        calc
          prefixSumF2 (fun i => dV i 0) r = prefixSumF2 (fun _ => 0) r :=
            prefixSumF2_congr (fun i _ => by unfold dV; rw [ite_false_rw (by omega)])
          _ = 0 := prefixSumF2_zero r
      have hq_coln : ∀ r, q r n = 0 := fun r => by
        unfold q
        calc
          prefixSumF2 (fun i => dV i n) r = prefixSumF2 (fun _ => 0) r :=
            prefixSumF2_congr (fun i _ => by unfold dV; rw [ite_false_rw (by omega)])
          _ = 0 := prefixSumF2_zero r
      have hq_rowm : ∀ c, c ≤ n → q m c = 0 := by
        intro c hc
        induction c with
        | zero => exact hq_col0 m
        | succ k ih =>
          have hdiff := hq_diffH m k (Nat.le_refl m) (by omega)
          have hdHm : dH m k = 0 := by unfold dH; rw [ite_false_rw (by omega)]
          rw [ih (by omega), F2.zero_add, hdHm] at hdiff
          exact hdiff
      let f : Vec (4 * m * n) := fun s =>
        p ⟨decR s * n + decC s, cell_lt_mul (dec_lt hn s).1 (dec_lt hn s).2⟩ +
        q (decR s + if decDR s then 1 else 0) (decC s + if decDC s then 1 else 0)
      have hf_enc : ∀ (r c : Nat) (dr dc : Bool) (hr : r < m) (hc : c < n),
          f (encState m n r c dr dc hr hc) =
          p ⟨r * n + c, cell_lt_mul hr hc⟩ +
          q (r + if dr then 1 else 0) (c + if dc then 1 else 0) := by
        intro r c dr dc hr hc
        unfold f
        have hd := dec_enc dr dc hr hc
        simp only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
      -- Edge value matches coboundary p!
      have hp_horiz : ∀ (r c : Nat) (hr : r < m) (hc : c + 1 < n), cfg.hTrans r c = true →
          p ⟨r * n + c, cell_lt_mul hr (by omega)⟩ + p ⟨r * n + (c + 1), cell_lt_mul hr hc⟩ =
          evalHEdge cvec r c := by
        intro r c hr hc ht
        have hmem : GridEdge.horiz r c ∈ activeEdges m n cfg :=
          (mem_activeEdges_horiz cfg).mpr ⟨hr, hc, ht⟩
        unfold evalHEdge; rw [dite_pos_rw hmem]
        let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.horiz r c) hmem
        have he := congrFun hp e
        rw [coboundary_apply] at he
        have hget : (activeEdges m n cfg).get e = GridEdge.horiz r c := get_findIdxIn _ _ hmem
        rw [gridGraph_src_horiz hget, gridGraph_dst_horiz hget] at he
        exact he
      have hp_vert : ∀ (r c : Nat) (hr : r + 1 < m) (hc : c < n), cfg.vTrans r c = true →
          p ⟨r * n + c, cell_lt_mul (by omega) hc⟩ + p ⟨(r + 1) * n + c, cell_lt_mul hr hc⟩ =
          evalVEdge cvec r c := by
        intro r c hr hc ht
        have hmem : GridEdge.vert r c ∈ activeEdges m n cfg :=
          (mem_activeEdges_vert cfg).mpr ⟨hr, hc, ht⟩
        unfold evalVEdge; rw [dite_pos_rw hmem]
        let e : Fin (gridGraph m n cfg).E := findIdxIn (activeEdges m n cfg) (GridEdge.vert r c) hmem
        have he := congrFun hp e
        rw [coboundary_apply] at he
        have hget : (activeEdges m n cfg).get e = GridEdge.vert r c := get_findIdxIn _ _ hmem
        rw [gridGraph_src_vert hget, gridGraph_dst_vert hget] at he
        exact he
      refine ⟨f, (fixSub_plaitStep_iff hn cfg f).mpr ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc hm0; rw [hf_enc, hf_enc]; rfl
        · intro c hc hm1; rw [hf_enc, hf_enc]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have hmeq : m - 1 + 1 = m := by omega
          rw [hmeq, hq_rowm c (by omega), hq_rowm (c + 1) (by omega)]
        · intro r hr hn0; rw [hf_enc, hf_enc]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, hq_col0]
        · intro r hr hn1; rw [hf_enc, hf_enc]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have hneq : n - 1 + 1 = n := by omega
          rw [hneq, hq_coln r, hq_coln (r + 1)]
        · intro r c hr hc
          by_cases ht : cfg.hTrans r c = true
          · rw [ite_true_rw ht, hf_enc, hf_enc, hf_enc, hf_enc]
            simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have hpd := hp_horiz r c hr hc ht
            have hqd : q r (c + 1) + q (r + 1) (c + 1) = evalHEdge cvec r c := by
              rw [hq_diffV r (c + 1)]; unfold dV; rw [ite_true_rw ⟨by omega, hc⟩]; simp
            have hpeq : p ⟨r * n + c, cell_lt_mul hr (by omega)⟩ + p ⟨r * n + (c + 1), cell_lt_mul hr hc⟩ =
                        q r (c + 1) + q (r + 1) (c + 1) := hpd.trans hqd.symm
            generalize p ⟨r * n + c, cell_lt_mul hr (by omega)⟩ = p1 at hpeq ⊢
            generalize p ⟨r * n + (c + 1), cell_lt_mul hr hc⟩ = p2 at hpeq ⊢
            generalize q r (c + 1) = q1 at hpeq ⊢
            generalize q (r + 1) (c + 1) = q2 at hpeq ⊢
            cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> first | exact ⟨rfl, rfl⟩ | cases hpeq
          · rw [ite_false_rw ht, hf_enc, hf_enc, hf_enc, hf_enc]
            simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have hq0 : q r (c + 1) + q (r + 1) (c + 1) = 0 := by
              rw [hq_diffV r (c + 1)]; unfold dV; rw [ite_true_rw ⟨by omega, hc⟩]
              simp only [Nat.add_sub_cancel]; unfold evalHEdge
              rw [dite_neg_rw (fun h => ht ((mem_activeEdges_horiz cfg).mp h).2.2)]
            have hqeq := (F2.add_eq_zero_iff _ _).mp hq0
            rw [hqeq]; exact ⟨rfl, rfl⟩
        · intro r c hr hc
          by_cases ht : cfg.vTrans r c = true
          · rw [ite_true_rw ht, hf_enc, hf_enc, hf_enc, hf_enc]
            simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have hpd := hp_vert r c hr hc ht
            have hqd : q (r + 1) c + q (r + 1) (c + 1) = evalVEdge cvec r c := by
              rw [hq_diffH (r + 1) c (by omega) hc]; unfold dH; rw [ite_true_rw ⟨by omega, hr⟩]; simp
            have hpeq : p ⟨r * n + c, cell_lt_mul (by omega) hc⟩ + p ⟨(r + 1) * n + c, cell_lt_mul hr hc⟩ =
                        q (r + 1) c + q (r + 1) (c + 1) := hpd.trans hqd.symm
            generalize p ⟨r * n + c, cell_lt_mul (by omega) hc⟩ = p1 at hpeq ⊢
            generalize p ⟨(r + 1) * n + c, cell_lt_mul hr hc⟩ = p2 at hpeq ⊢
            generalize q (r + 1) c = q1 at hpeq ⊢
            generalize q (r + 1) (c + 1) = q2 at hpeq ⊢
            cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> first | exact ⟨rfl, rfl⟩ | cases hpeq
          · rw [ite_false_rw ht, hf_enc, hf_enc, hf_enc, hf_enc]
            simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have hq0 : q (r + 1) c + q (r + 1) (c + 1) = 0 := by
              rw [hq_diffH (r + 1) c (by omega) hc]; unfold dH; rw [ite_true_rw ⟨by omega, hr⟩]
              simp only [Nat.add_sub_cancel]; unfold evalVEdge
              rw [dite_neg_rw (fun h => ht ((mem_activeEdges_vert cfg).mp h).2.2)]
            have hqeq := (F2.add_eq_zero_iff _ _).mp hq0
            rw [hqeq]; exact ⟨rfl, rfl⟩
      · -- plaitToEdge f = cvec
        funext e
        have he := congrFun hp e
        rw [coboundary_apply] at he
        change plaitToEdgeFn m n cfg f e = cvec e
        cases hge : (activeEdges m n cfg).get e with
        | horiz r c =>
          have hb := (mem_activeEdges_horiz cfg).mp (hge ▸ List.get_mem _ e)
          rw [gridGraph_src_horiz hge, gridGraph_dst_horiz hge] at he
          rw [plaitToEdgeFn_horiz f hge, hf_enc, hf_enc]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          rw [← he]
          generalize p ⟨r * n + c, cell_lt_mul hb.1 (by omega)⟩ = p1
          generalize p ⟨r * n + (c + 1), cell_lt_mul hb.1 hb.2.1⟩ = p2
          generalize q (r + 1) (c + 1) = q1
          cases p1 <;> cases p2 <;> cases q1 <;> rfl
        | vert r c =>
          have hb := (mem_activeEdges_vert cfg).mp (hge ▸ List.get_mem _ e)
          rw [gridGraph_src_vert hge, gridGraph_dst_vert hge] at he
          rw [plaitToEdgeFn_vert f hge, hf_enc, hf_enc]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          rw [← he]
          generalize p ⟨r * n + c, cell_lt_mul (by omega) hb.2.1⟩ = p1
          generalize p ⟨(r + 1) * n + c, cell_lt_mul hb.1 hb.2.1⟩ = p2
          generalize q (r + 1) (c + 1) = q1
          cases p1 <;> cases p2 <;> cases q1 <;> rfl
    · intro _ _; rfl
    · intro _ _; rfl
  unfold sonaPlaitLoops
  rw [hrn, him_dim, hker_dim, Nat.add_comm]

/-- MASTER CHOKWE SONA F_2-SYMPLECTIC BICYCLE RANK THEOREM (Universal for all `m, n >= 1` and all `cfg`):
    1. `c_P(T) = k(T) + dim(C(T) cap C*(T)) = (k(T) + nu(T)) - rank_F2(C_T C_T^T)`
    2. `c_P(T) = 1 <-> k(T) = 1 /\ rank_F2(C_T C_T^T) = nu(T)` (connected + symplectically non-degenerate)
    3. Every monolinear Sona trace (`c_P(T) = 1`) FORCES EVEN cyclomatic number `nu(T)`!
    4. Every spanning tree (`k(T) = 1 /\ nu(T) = 0`) is unconditionally monolinear (`c_P(T) = 1`). -/
theorem sona_plait_bicycle_rank_theorem {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (cfg : GridCfg m n) {nu : Nat} (C : CycleBasis (gridGraph m n cfg) nu) :
    (sonaPlaitLoops m n hn cfg + matRank (cycleGram C) =
      compDim (gridGraph m n cfg) + cyclomaticNum (gridGraph m n cfg)) ∧
    (sonaPlaitLoops m n hn cfg = 1 ↔
      compDim (gridGraph m n cfg) = 1 ∧
      (∃ H : Mat nu nu, matMul (cycleGram C) H = matId nu ∧
                        matMul H (cycleGram C) = matId nu)) ∧
    (sonaPlaitLoops m n hn cfg = 1 → ∃ r : Nat, cyclomaticNum (gridGraph m n cfg) = 2 * r) ∧
    (compDim (gridGraph m n cfg) = 1 → cyclomaticNum (gridGraph m n cfg) = 0 →
      sonaPlaitLoops m n hn cfg = 1) := by
  have hlaw := sona_plait_short_exact_and_loop_law hm hn cfg
  have hbip := gridGraph_isBipartite m n cfg
  have hkpos := gridGraph_compDim_pos hm hn cfg
  have hwall := bipartite_bicycle_parity_wall hbip C
  have hbic := bicycle_dim_eq_nullity_sub_gram_rank C
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hlaw]; exact hwall.2.2.1 hkpos
  · intro h1; rw [hlaw] at h1; exact hwall.2.2.2 hkpos h1
  · intro hk1 hnu0
    have hb0 : bicycleDim (gridGraph m n cfg) = 0 := by omega
    omega

/-- Edge-Count Parity Pruning Corollary: any monolinear Sona pattern on an `m x n` grid must satisfy
    `m * n - 1 <= |T|` and `(|T| + 1 - m * n) % 2 = 0`! -/
theorem sona_monolinear_edge_count_constraint {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (cfg : GridCfg m n) (h1 : sonaPlaitLoops m n hn cfg = 1) :
    m * n ≤ (gridGraph m n cfg).E + 1 ∧ ((gridGraph m n cfg).E + 1 - m * n) % 2 = 0 := by
  rcases graph_exists_cycleBasis (gridGraph m n cfg) with ⟨C⟩
  have hthm := sona_plait_bicycle_rank_theorem hm hn cfg C
  have heul := euler_cyclomatic_identity (gridGraph m n cfg)
  have hk1 : compDim (gridGraph m n cfg) = 1 := (hthm.2.1.mp h1).1
  rcases hthm.2.2.1 h1 with ⟨r, hr⟩
  change cyclomaticNum (gridGraph m n cfg) + m * n = (gridGraph m n cfg).E + compDim (gridGraph m n cfg) at heul
  omega

-- ----------------------------------------------------------------------------
-- Section 7C: Universal Bare-Grid Plait Count = gcd(m, n) & dim B = gcd(m, n) - 1
-- ----------------------------------------------------------------------------

/-- Every bare `m x n` grid (`m >= 1, n >= 1`) is connected (`compDim = 1`). -/
theorem bare_grid_connected {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    compDim (gridGraph m n (bareCfg m n)) = 1 := by
  have hdim : compDim (gridGraph m n (bareCfg m n)) = dim (topSub 1) := by
    let fwd : Vec (gridGraph m n (bareCfg m n)).V → Vec 1 :=
      fun x _ => x ⟨0, Nat.mul_pos hm hn⟩
    let bwd : Vec 1 → Vec (gridGraph m n (bareCfg m n)).V :=
      fun a _ => a ⟨0, by omega⟩
    apply dim_eq_of_bij fwd bwd
    · intro _ _; trivial
    · intro a _
      funext e; rw [coboundary_apply]; exact F2.add_self _
    · intro x hx
      -- Step along columns then rows using active H-edges and V-edges
      have hheq : ∀ (r c : Nat) (hr : r < m) (hc : c + 1 < n),
          x ⟨r * n + c, cell_lt_mul hr (by omega)⟩ = x ⟨r * n + (c + 1), cell_lt_mul hr hc⟩ := by
        intro r c hr hc
        have hmem : GridEdge.horiz r c ∈ activeEdges m n (bareCfg m n) :=
          (mem_activeEdges_horiz (bareCfg m n)).mpr ⟨hr, hc, rfl⟩
        let e : Fin (gridGraph m n (bareCfg m n)).E :=
          findIdxIn (activeEdges m n (bareCfg m n)) (GridEdge.horiz r c) hmem
        have h0 : (coboundaryMap (gridGraph m n (bareCfg m n))).fn x e = 0 := congrFun hx e
        rw [coboundary_apply] at h0
        have hget : (activeEdges m n (bareCfg m n)).get e = GridEdge.horiz r c := get_findIdxIn _ _ hmem
        rw [gridGraph_src_horiz hget, gridGraph_dst_horiz hget] at h0
        exact (F2.add_eq_zero_iff _ _).mp h0
      have hveq : ∀ (r c : Nat) (hr : r + 1 < m) (hc : c < n),
          x ⟨r * n + c, cell_lt_mul (by omega) hc⟩ = x ⟨(r + 1) * n + c, cell_lt_mul hr hc⟩ := by
        intro r c hr hc
        have hmem : GridEdge.vert r c ∈ activeEdges m n (bareCfg m n) :=
          (mem_activeEdges_vert (bareCfg m n)).mpr ⟨hr, hc, rfl⟩
        let e : Fin (gridGraph m n (bareCfg m n)).E :=
          findIdxIn (activeEdges m n (bareCfg m n)) (GridEdge.vert r c) hmem
        have h0 : (coboundaryMap (gridGraph m n (bareCfg m n))).fn x e = 0 := congrFun hx e
        rw [coboundary_apply] at h0
        have hget : (activeEdges m n (bareCfg m n)).get e = GridEdge.vert r c := get_findIdxIn _ _ hmem
        rw [gridGraph_src_vert hget, gridGraph_dst_vert hget] at h0
        exact (F2.add_eq_zero_iff _ _).mp h0
      have hrow0 : ∀ (r : Nat) (hr : r < m),
          x ⟨r * n + 0, cell_lt_mul hr hn⟩ = x ⟨0, Nat.mul_pos hm hn⟩ := by
        intro r
        induction r with
        | zero =>
          intro _
          congr 1; apply Fin.ext; dsimp only; omega
        | succ k ih =>
          intro hk
          exact (hveq k 0 hk hn).symm.trans (ih (by omega))
      have hall : ∀ (r c : Nat) (hr : r < m) (hc : c < n),
          x ⟨r * n + c, cell_lt_mul hr hc⟩ = x ⟨0, Nat.mul_pos hm hn⟩ := by
        intro r c hr
        induction c with
        | zero => intro _; exact hrow0 r hr
        | succ k ih =>
          intro hk
          exact (hheq r k hr hk).symm.trans (ih (by omega))
      funext v
      have hr : v.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr v.isLt
      have hc : v.val % n < n := Nat.mod_lt v.val hn
      have hv_eq : v = ⟨(v.val / n) * n + (v.val % n), cell_lt_mul hr hc⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact (Nat.div_add_mod v.val n).symm
      conv => rhs; rw [hv_eq]
      exact (hall (v.val / n) (v.val % n) hr hc).symm
    · intro a _
      funext ⟨j, hj⟩
      cases j with | zero => rfl | succ _ => omega
  rw [dim_top] at hdim
  exact hdim

-- Explicit equivariant torus unfolding between S_{m,n} = {(u,v) in Z/4m x Z/4n | (u+4n-v)%4 = 3} and GridState m n
private def torusToGrid (m n u v : Nat) (hu : u < 4 * m) (hv : v < 4 * n) : Fin (4 * m * n) :=
  let r := if u < 2 * m then u / 2 else (4 * m - 1 - u) / 2
  let c := if v < 2 * n then v / 2 else (4 * n - 1 - v) / 2
  let dr := if u % 2 = 0 then decide (2 * m ≤ u) else decide (u < 2 * m)
  let dc := if u % 2 = 0 then decide (v < 2 * n) else decide (2 * n ≤ v)
  encState m n r c dr dc (by dsimp only [r]; split <;> omega) (by dsimp only [c]; split <;> omega)

private def gridToTorusU (m _n r c : Nat) (dr dc : Bool) : Nat :=
  if (r + c) % 2 = 0 then
    match dr, dc with
    | false, true => 2 * r
    | true, true => 2 * r + 1
    | true, false => 4 * m - 2 * r - 2
    | false, false => 4 * m - 2 * r - 1
  else
    match dr, dc with
    | false, false => 2 * r
    | true, false => 2 * r + 1
    | true, true => 4 * m - 2 * r - 2
    | false, true => 4 * m - 2 * r - 1

private def gridToTorusV (_m n r c : Nat) (dr dc : Bool) : Nat :=
  if (r + c) % 2 = 0 then
    match dr, dc with
    | false, true => 2 * c + 1
    | true, true => 4 * n - 2 * c - 2
    | true, false => 4 * n - 2 * c - 1
    | false, false => 2 * c
  else
    match dr, dc with
    | false, false => 4 * n - 2 * c - 1
    | true, false => 2 * c
    | true, true => 2 * c + 1
    | false, true => 4 * n - 2 * c - 2

private theorem gridToTorus_bounds {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    gridToTorusU m n r c dr dc < 4 * m ∧
    gridToTorusV m n r c dr dc < 4 * n ∧
    (gridToTorusU m n r c dr dc + 4 * n - gridToTorusV m n r c dr dc) % 4 = 3 := by
  unfold gridToTorusU gridToTorusV
  by_cases hp : (r + c) % 2 = 0
  · rw [ite_true_rw hp, ite_true_rw hp]
    cases dr <;> cases dc <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩
  · rw [ite_false_rw hp, ite_false_rw hp]
    cases dr <;> cases dc <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩

private theorem torusToGrid_congr {m n u1 u2 v1 v2 : Nat}
    {hu1 : u1 < 4 * m} {hu2 : u2 < 4 * m} {hv1 : v1 < 4 * n} {hv2 : v2 < 4 * n}
    (hu : u1 = u2) (hv : v1 = v2) :
    torusToGrid m n u1 v1 hu1 hv1 = torusToGrid m n u2 v2 hu2 hv2 := by
  subst hu; subst hv; rfl

private theorem encState_eq_of {m n r1 r2 c1 c2 : Nat} {dr1 dr2 dc1 dc2 : Bool}
    {hr1 : r1 < m} {hr2 : r2 < m} {hc1 : c1 < n} {hc2 : c2 < n}
    (hr : r1 = r2) (hc : c1 = c2) (hdr : dr1 = dr2) (hdc : dc1 = dc2) :
    encState m n r1 c1 dr1 dc1 hr1 hc1 = encState m n r2 c2 dr2 dc2 hr2 hc2 := by
  subst hr; subst hc; subst hdr; subst hdc; rfl

private theorem torus_grid_inv {m n r c : Nat} (dr dc : Bool) (hr : r < m) (hc : c < n) :
    let hb := gridToTorus_bounds (m := m) (n := n) dr dc hr hc
    torusToGrid m n (gridToTorusU m n r c dr dc) (gridToTorusV m n r c dr dc) hb.1 hb.2.1 =
    encState m n r c dr dc hr hc := by
  intro hb
  unfold torusToGrid
  apply encState_eq_of <;> (
    try unfold gridToTorusU
    try unfold gridToTorusV
    by_cases hp : (r + c) % 2 = 0 <;> (
      simp only [hp, ↓reduceIte]
      cases dr <;> cases dc <;> (
        dsimp only
        repeat (first
          | (rw [ite_true_rw]; rotate_left 1; omega)
          | (rw [ite_false_rw]; rotate_left 1; omega)
          | (rw [decide_eq_true]; rotate_left 1; omega)
          | (rw [decide_eq_false]; rotate_left 1; omega))
        try (first | rfl | omega))))

private theorem grid_torus_inv {m n u v : Nat} (_hn : 1 ≤ n)
    (hu : u < 4 * m) (hv : v < 4 * n) (hrem : (u + 4 * n - v) % 4 = 3) :
    let s := torusToGrid m n u v hu hv
    gridToTorusU m n (decR s) (decC s) (decDR s) (decDC s) = u ∧
    gridToTorusV m n (decR s) (decC s) (decDR s) (decDC s) = v := by
  intro s
  dsimp only [s]
  unfold torusToGrid
  rw [decR_enc, decC_enc, decDR_enc, decDC_enc]
  unfold gridToTorusU gridToTorusV
  by_cases hu2 : u < 2 * m <;> by_cases hv2 : v < 2 * n <;> by_cases hup : u % 2 = 0
  all_goals
    simp only [hu2, hv2, hup, ↓reduceIte, decide_true, decide_false]
    try rw [decide_eq_true (show 2 * m ≤ u by omega)]
    try rw [decide_eq_false (show ¬ (2 * m ≤ u) by omega)]
    try rw [decide_eq_true (show 2 * n ≤ v by omega)]
    try rw [decide_eq_false (show ¬ (2 * n ≤ v) by omega)]
    try dsimp only
    first
      | (rw [ite_true_rw (by omega), ite_true_rw (by omega)]; exact ⟨by omega, by omega⟩)
      | (rw [ite_false_rw (by omega), ite_false_rw (by omega)]; exact ⟨by omega, by omega⟩)

private theorem torus_equivariant {m n u v : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hu : u < 4 * m) (hv : v < 4 * n) (hrem : (u + 4 * n - v) % 4 = 3) :
    plaitStep m n hn (bareCfg m n) (torusToGrid m n u v hu hv) =
    torusToGrid m n ((u + 1) % (4 * m)) ((v + 1) % (4 * n))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) := by
  unfold torusToGrid
  rw [plaitStep_enc hn (bareCfg m n)]
  unfold plaitStepRaw bareCfg
  dsimp only
  by_cases hu2 : u < 2 * m <;> by_cases hv2 : v < 2 * n <;> by_cases hup : u % 2 = 0
  all_goals
    simp only [hu2, hv2, hup, ↓reduceIte, decide_true, decide_false]
    try rw [decide_eq_true (show 2 * m ≤ u by omega)]
    try rw [decide_eq_false (show ¬ (2 * m ≤ u) by omega)]
    try rw [decide_eq_true (show 2 * n ≤ v by omega)]
    try rw [decide_eq_false (show ¬ (2 * n ≤ v) by omega)]
    try dsimp only
    first
      | (have hcw : ((if u < 2 * m then u / 2 else (4 * m - 1 - u) / 2) +
                     (if v < 2 * n then v / 2 else (4 * n - 1 - v) / 2)) % 2 = 0 := by
           simp only [hu2, hv2, ↓reduceIte]; omega
         have hcwB : (((if u < 2 * m then u / 2 else (4 * m - 1 - u) / 2) +
                      (if v < 2 * n then v / 2 else (4 * n - 1 - v) / 2)) % 2 == 0) = true := by
           simp [hcw]
         simp only [hu2, hv2, ↓reduceIte] at hcwB
         rw [hcwB]; simp only [↓reduceIte])
      | (have hcw : ((if u < 2 * m then u / 2 else (4 * m - 1 - u) / 2) +
                     (if v < 2 * n then v / 2 else (4 * n - 1 - v) / 2)) % 2 = 1 := by
           simp only [hu2, hv2, ↓reduceIte]; omega
         have hcwB : (((if u < 2 * m then u / 2 else (4 * m - 1 - u) / 2) +
                      (if v < 2 * n then v / 2 else (4 * n - 1 - v) / 2)) % 2 == 0) = false := by
           simp [hcw]
         simp only [hu2, hv2, ↓reduceIte] at hcwB
         rw [hcwB]; simp only [Bool.false_eq_true, ↓reduceIte])
    split <;> (
      try simp only [and_true] at *
      apply encState_eq_of <;> (
        try (first | rw [Nat.mod_eq_of_lt (show u + 1 < 4 * m by omega)]
                   | rw [show u + 1 = 4 * m by omega, Nat.mod_self])
        try (first | rw [Nat.mod_eq_of_lt (show v + 1 < 4 * n by omega)]
                   | rw [show v + 1 = 4 * n by omega, Nat.mod_self])
        repeat (first
          | (rw [ite_true_rw]; rotate_left 1; omega)
          | (rw [ite_false_rw]; rotate_left 1; omega)
          | (rw [decide_eq_true]; rotate_left 1; omega)
          | (rw [decide_eq_false]; rotate_left 1; omega))
        try (first | rfl | omega)))

-- Coprime multiplication surjectivity on `Fin M` via finite pigeonhole!
private theorem coprime_mul_surjective {M a : Nat} (hM : 1 ≤ M) (hcop : Nat.gcd a M = 1)
    (target : Nat) (ht : target < M) : ∃ q : Nat, (a * q) % M = target := by
  let f : Fin M → Fin M := fun x => ⟨(a * x.val) % M, Nat.mod_lt _ hM⟩
  have hinj : ∀ x y : Fin M, f x = f y → x = y := by
    intro x y hxy
    have hmod : (a * x.val) % M = (a * y.val) % M := congrArg Fin.val hxy
    apply Fin.ext
    by_cases hle : x.val ≤ y.val
    · have hdvd : M ∣ a * (y.val - x.val) := by
        have hsub : a * y.val - a * x.val = a * (y.val - x.val) := (Nat.mul_sub_left_distrib a y.val x.val).symm
        have hdiv : M ∣ a * y.val - a * x.val := by
          have h1 := Nat.div_add_mod (a * x.val) M
          have h2 := Nat.div_add_mod (a * y.val) M
          refine ⟨(a * y.val) / M - (a * x.val) / M, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        rwa [hsub] at hdiv
      have hdvd2 : M ∣ y.val - x.val := by
        have hc : Nat.Coprime M a := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
        exact hc.dvd_of_dvd_mul_left hdvd
      have hlt : y.val - x.val < M := by omega
      have h0 : y.val - x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
    · have hdvd : M ∣ a * (x.val - y.val) := by
        have hsub : a * x.val - a * y.val = a * (x.val - y.val) := (Nat.mul_sub_left_distrib a x.val y.val).symm
        have hdiv : M ∣ a * x.val - a * y.val := by
          have h1 := Nat.div_add_mod (a * x.val) M
          have h2 := Nat.div_add_mod (a * y.val) M
          refine ⟨(a * x.val) / M - (a * y.val) / M, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        rwa [hsub] at hdiv
      have hdvd2 : M ∣ x.val - y.val := by
        have hc : Nat.Coprime M a := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
        exact hc.dvd_of_dvd_mul_left hdvd
      have hlt : x.val - y.val < M := by omega
      have h0 : x.val - y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
  have hnod : ((allFin M).map f).Nodup := nodup_map_of_inj hinj (allFin_nodup M)
  have hlen : ((allFin M).map f).length = (allFin M).length := by rw [List.length_map]
  have hmem := nodup_subset_eq_mem_of_length_eq hnod (fun y _ => allFin_mem y) hlen
    ⟨target, ht⟩ (allFin_mem ⟨target, ht⟩)
  rcases List.mem_map.mp hmem with ⟨q, _, hq⟩
  exact ⟨q.val, congrArg Fin.val hq⟩

/-- Classical bare-grid plait count, formalized for all m,n >= 1 (see Gerdes and Schlatter references in README):
    the bare `m x n` Chokwe Sona plait has EXACTLY `gcd(m, n)` closed loops! -/
theorem bare_grid_plait_eq_gcd {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sonaPlaitLoops m n hn (bareCfg m n) = Nat.gcd m n := by
  let d := Nat.gcd m n
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left n hm
  have hdm : d ∣ m := Nat.gcd_dvd_left m n
  have hdn : d ∣ n := Nat.gcd_dvd_right m n
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm hdm
  have hd_le_n : d ≤ n := Nat.le_of_dvd hn hdn
  have h4d_dvd_4m : 4 * d ∣ 4 * m := Nat.mul_dvd_mul_left 4 hdm
  have h4d_dvd_4n : 4 * d ∣ 4 * n := Nat.mul_dvd_mul_left 4 hdn
  -- Prove dim(Fix(plaitStep bare)) = d by explicit bijection with Vec d!
  have hdim : dim (fixSub (plaitStep m n hn (bareCfg m n))) = dim (topSub d) := by
    let fwd : Vec (4 * m * n) → Vec d := fun f k =>
      f (torusToGrid m n (4 * k.val + 3) 0 (by omega) (by omega))
    let bwd : Vec d → Vec (4 * m * n) := fun g s =>
      let u := gridToTorusU m n (decR s) (decC s) (decDR s) (decDC s)
      let v := gridToTorusV m n (decR s) (decC s) (decDR s) (decDC s)
      let idx := ((u + 4 * n - v) % (4 * d)) / 4
      have hidx : idx < d := by
        have hlt := Nat.mod_lt (u + 4 * n - v) (show 0 < 4 * d by omega)
        omega
      g ⟨idx, hidx⟩
    apply dim_eq_of_bij fwd bwd
    · intro _ _; trivial
    · -- bwd g is invariant under plaitStep!
      intro g _ s
      have hs := enc_dec hn s
      let r := decR s; let c := decC s; let dr := decDR s; let dc := decDC s
      have hr : r < m := (dec_lt hn s).1
      have hc : c < n := (dec_lt hn s).2
      let u := gridToTorusU m n r c dr dc
      let v := gridToTorusV m n r c dr dc
      have hb := gridToTorus_bounds (m := m) (n := n) dr dc hr hc
      have hts : torusToGrid m n u v hb.1 hb.2.1 = s := by
        rw [torus_grid_inv dr dc hr hc]; exact hs
      have hstep : plaitStep m n hn (bareCfg m n) s =
          torusToGrid m n ((u + 1) % (4 * m)) ((v + 1) % (4 * n))
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) := by
        conv => lhs; rw [← hts]
        exact torus_equivariant hm hn hb.1 hb.2.1 hb.2.2
      have hrem1 : (((u + 1) % (4 * m)) + 4 * n - ((v + 1) % (4 * n))) % 4 = 3 := by
        have h4m4 : 4 ∣ 4 * m := ⟨m, rfl⟩
        have h4n4 : 4 ∣ 4 * n := ⟨n, rfl⟩
        have hu1 : ((u + 1) % (4 * m)) % 4 = (u + 1) % 4 := Nat.mod_mod_of_dvd (u + 1) h4m4
        have hv1 : ((v + 1) % (4 * n)) % 4 = (v + 1) % 4 := Nat.mod_mod_of_dvd (v + 1) h4n4
        have hle1 : (v + 1) % (4 * n) < 4 * n := Nat.mod_lt _ (by omega)
        have hbr := hb.2.2
        omega
      have hinv1 := grid_torus_inv hn (Nat.mod_lt (u + 1) (by omega))
        (Nat.mod_lt (v + 1) (by omega)) hrem1
      unfold bwd
      rw [hstep]
      dsimp only
      congr 1; apply Fin.ext; dsimp only
      rw [hinv1.1, hinv1.2]
      -- Show ((u+1)%(4m) + 4n - (v+1)%(4n)) % (4d) = (u + 4n - v) % (4d)!
      have hmod_eq : ((u + 1) % (4 * m) + 4 * n - (v + 1) % (4 * n)) % (4 * d) =
                     (u + 4 * n - v) % (4 * d) := by
        -- Use exact congruence modulo 4*d via Nat.div_add_mod
        rcases h4d_dvd_4m with ⟨km, hkm⟩
        rcases h4d_dvd_4n with ⟨kn, hkn⟩
        have hdu := Nat.div_add_mod (u + 1) (4 * m)
        have hdv := Nat.div_add_mod (v + 1) (4 * n)
        have hsub1 : (u + 1) % (4 * m) + 4 * n - (v + 1) % (4 * n) +
                     (4 * m) * ((u + 1) / (4 * m)) =
                     (u + 4 * n - v) + (4 * n) * ((v + 1) / (4 * n)) := by
          have hvlt : v < 4 * n := hb.2.1
          have hvlt2 : (v + 1) % (4 * n) < 4 * n := Nat.mod_lt _ (by omega)
          omega
        have hmodL : ((u + 1) % (4 * m) + 4 * n - (v + 1) % (4 * n) +
                      (4 * m) * ((u + 1) / (4 * m))) % (4 * d) =
                     ((u + 1) % (4 * m) + 4 * n - (v + 1) % (4 * n)) % (4 * d) := by
          rw [hkm, Nat.mul_assoc (4 * d) km, Nat.add_mul_mod_self_left]
        have hmodR : ((u + 4 * n - v) + (4 * n) * ((v + 1) / (4 * n))) % (4 * d) =
                     (u + 4 * n - v) % (4 * d) := by
          rw [hkn, Nat.mul_assoc (4 * d) kn, Nat.add_mul_mod_self_left]
        rw [← hmodL, hsub1, hmodR]
      change (((u + 1) % (4 * m) + 4 * n - (v + 1) % (4 * n)) % (4 * d)) / 4 =
             ((u + 4 * n - v) % (4 * d)) / 4
      rw [hmod_eq]
    · -- bwd (fwd f) = f for f in Fix(plaitStep)
      intro f hf
      funext s
      have hs := enc_dec hn s
      let r := decR s; let c := decC s; let dr := decDR s; let dc := decDC s
      have hr : r < m := (dec_lt hn s).1
      have hc : c < n := (dec_lt hn s).2
      let u := gridToTorusU m n r c dr dc
      let v := gridToTorusV m n r c dr dc
      have hb := gridToTorus_bounds (m := m) (n := n) dr dc hr hc
      have hts : torusToGrid m n u v hb.1 hb.2.1 = s := by
        rw [torus_grid_inv dr dc hr hc]; exact hs
      let k := ((u + 4 * n - v) % (4 * d)) / 4
      have hk_lt : k < d := by
        have hlt := Nat.mod_lt (u + 4 * n - v) (show 0 < 4 * d by omega)
        omega
      -- Show there exists t : Nat such that (4*k + 3 + t) % (4*m) = u AND t % (4*n) = v!
      have hreach : ∃ t : Nat, (4 * k + 3 + t) % (4 * m) = u ∧ t % (4 * n) = v := by
        let m' := m / d
        let n' := n / d
        have hm'_eq : d * m' = m := Nat.mul_div_cancel' hdm
        have hn'_eq : d * n' = n := Nat.mul_div_cancel' hdn
        have hm'_pos : 1 ≤ m' := by
          apply Classical.byContradiction; intro h0
          have hm0 : m' = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          rw [hm0, Nat.mul_zero] at hm'_eq; omega
        have hcop : Nat.gcd n' m' = 1 := by
          have h1 : d * Nat.gcd n' m' = Nat.gcd (d * n') (d * m') := (Nat.gcd_mul_left d n' m').symm
          rw [hn'_eq, hm'_eq] at h1
          rw [Nat.gcd_comm n m] at h1
          have h2 : d * Nat.gcd n' m' = d * 1 := by rw [h1, Nat.mul_one]
          exact Nat.eq_of_mul_eq_mul_left hd_pos h2
        -- Notice (u + 4*n - v) % (4*d) = 4*k + 3
        have hrem4 : ((u + 4 * n - v) % (4 * d)) % 4 = 3 := by
          rw [Nat.mod_mod_of_dvd _ (⟨d, rfl⟩ : 4 ∣ 4 * d)]
          exact hb.2.2
        have hmod4d : (u + 4 * n - v) % (4 * d) = 4 * k + 3 := by
          have hdm4 := Nat.div_add_mod ((u + 4 * n - v) % (4 * d)) 4
          omega
        -- Therefore 4*d divides (u + 4*n - v) - (4*k + 3) = u + 4*n - (4*k + 3 + v)
        have hdiff_ge : 4 * k + 3 ≤ u + 4 * n - v := by
          rw [← hmod4d]; exact Nat.mod_le _ _
        have h4d_div_diff : 4 * d ∣ (u + 4 * n - v) - (4 * k + 3) := by
          refine ⟨(u + 4 * n - v) / (4 * d), ?_⟩
          have hdm4d := Nat.div_add_mod (u + 4 * n - v) (4 * d)
          omega
        rcases h4d_div_diff with ⟨diffQ, hdiffQ⟩
        rcases coprime_mul_surjective hm'_pos hcop (diffQ % m') (Nat.mod_lt diffQ hm'_pos) with ⟨q1, hq1⟩
        let q := q1 + m' - 1
        refine ⟨v + 4 * n * q, ?_, ?_⟩
        · -- Show (4*k + 3 + (v + 4*n*q)) % (4*m) = u via mod cancellation of + 4*n!
          have h4m_eq : 4 * m = (4 * d) * m' := by rw [Nat.mul_assoc, hm'_eq]
          have h4n_eq : 4 * n = (4 * d) * n' := by rw [Nat.mul_assoc, hn'_eq]
          have hq_succ : q + 1 = q1 + m' := by omega
          have hq_mod1 : (n' * (q + 1)) % m' = diffQ % m' := by
            rw [hq_succ, Nat.mul_add, Nat.add_mul_mod_self_right, hq1]
          have hq_mod : (4 * d * (n' * (q + 1))) % (4 * m) = (4 * d * diffQ) % (4 * m) := by
            rw [h4m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hq_mod1]
          have hlhs_add : 4 * k + 3 + (v + 4 * n * q) + 4 * n =
                          4 * k + 3 + v + 4 * d * (n' * (q + 1)) := by
            have hstep : 4 * n * q + 4 * n = 4 * n * (q + 1) := by rw [Nat.mul_succ]
            rw [h4n_eq] at hstep ⊢
            have hstep2 : 4 * d * n' * (q + 1) = 4 * d * (n' * (q + 1)) := Nat.mul_assoc _ _ _
            omega
          have hrhs_eq : 4 * k + 3 + v + 4 * d * diffQ = u + 4 * n := by
            have hvlt : v < 4 * n := hb.2.1
            omega
          have hadd_mod_eq :
              (4 * k + 3 + (v + 4 * n * q) + 4 * n) % (4 * m) = (u + 4 * n) % (4 * m) := by
            rw [hlhs_add, Nat.add_mod, hq_mod, ← Nat.add_mod, hrhs_eq]
          -- Cancel + (4 * n) modulo (4 * m)
          have hcancel_mod : ∀ A B C M : Nat, 0 < M → (A + C) % M = (B + C) % M → A % M = B % M := by
            intro A B C M hM hAB
            rw [Nat.add_mod A C M, Nat.add_mod B C M] at hAB
            have ha := Nat.mod_lt A hM
            have hb' := Nat.mod_lt B hM
            have hc' := Nat.mod_lt C hM
            have hsplit : ∀ x y : Nat, x < M → y < M →
                (x + y) % M = if x + y < M then x + y else x + y - M := by
              intro x y hx hy
              by_cases hlt : x + y < M
              · rw [ite_true_rw hlt, Nat.mod_eq_of_lt hlt]
              · rw [ite_false_rw hlt]
                have h1 : x + y = (x + y - M) + M := by omega
                conv => lhs; rw [h1, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
            rw [hsplit _ _ ha hc', hsplit _ _ hb' hc'] at hAB
            split at hAB <;> split at hAB <;> omega
          have hfin := hcancel_mod (4 * k + 3 + (v + 4 * n * q)) u (4 * n) (4 * m) (by omega) hadd_mod_eq
          rw [hfin, Nat.mod_eq_of_lt hb.1]
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.2.1]
      -- Iterate torus_equivariant t times!
      have hiter_torus : ∀ t : Nat,
          iterFin (plaitStep m n hn (bareCfg m n)) t
            (torusToGrid m n (4 * k + 3) 0 (by omega) (by omega)) =
          torusToGrid m n ((4 * k + 3 + t) % (4 * m)) (t % (4 * n))
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) := by
        intro t
        induction t with
        | zero =>
          simp only [iterFin, Nat.add_zero, Nat.zero_mod]
          have hmod : (4 * k + 3) % (4 * m) = 4 * k + 3 := Nat.mod_eq_of_lt (by omega)
          exact torusToGrid_congr hmod.symm rfl
        | succ j ih =>
          simp only [iterFin, ih]
          have hrem_j : ((4 * k + 3 + j) % (4 * m) + 4 * n - j % (4 * n)) % 4 = 3 := by
            have hu1 := Nat.mod_mod_of_dvd (4 * k + 3 + j) (⟨m, rfl⟩ : 4 ∣ 4 * m)
            have hv1 := Nat.mod_mod_of_dvd j (⟨n, rfl⟩ : 4 ∣ 4 * n)
            have hvlt : j % (4 * n) < 4 * n := Nat.mod_lt j (by omega)
            omega
          rw [torus_equivariant hm hn _ _ hrem_j]
          have hu_s : ((4 * k + 3 + j) % (4 * m) + 1) % (4 * m) = (4 * k + 3 + (j + 1)) % (4 * m) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hv_s : (j % (4 * n) + 1) % (4 * n) = (j + 1) % (4 * n) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact torusToGrid_congr hu_s hv_s
      rcases hreach with ⟨t, ht1, ht2⟩
      have hfs := fixSub_iter hf t (torusToGrid m n (4 * k + 3) 0 (by omega) (by omega))
      rw [hiter_torus t] at hfs
      have hts2 : torusToGrid m n ((4 * k + 3 + t) % (4 * m)) (t % (4 * n))
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) = s :=
        (torusToGrid_congr ht1 ht2).trans hts
      rw [hts2] at hfs
      exact hfs.symm
    · -- fwd (bwd g) = g
      intro g _
      funext k
      unfold fwd bwd
      have hinv := grid_torus_inv hn (m := m) (u := 4 * k.val + 3) (v := 0)
        (by omega) (by omega) (by omega)
      dsimp only
      congr 1; apply Fin.ext; dsimp only
      rw [hinv.1, hinv.2]
      have hval : ((4 * k.val + 3 + 4 * n - 0) % (4 * d)) / 4 = k.val := by
        have h1 : 4 * k.val + 3 + 4 * n - 0 = 4 * k.val + 3 + 4 * n := by omega
        rw [h1]
        rcases h4d_dvd_4n with ⟨kn, hkn⟩
        rw [hkn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      exact hval
  rw [dim_fixSub_eq_numCycles (plaitStep_isBij m n hn (bareCfg m n)), dim_top] at hdim
  exact hdim

/-- Universal Bare-Grid Bicycle Dimension Theorem (ALL `m >= 1, n >= 1`):
    `dim_F2(C(G_{m x n}) cap C*(G_{m x n})) = gcd(m, n) - 1`. -/
theorem bare_grid_bicycle_dim_eq_gcd_sub_one {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    bicycleDim (gridGraph m n (bareCfg m n)) = Nat.gcd m n - 1 := by
  have hlaw := sona_plait_short_exact_and_loop_law hm hn (bareCfg m n)
  rw [bare_grid_plait_eq_gcd hm hn, bare_grid_connected hm hn] at hlaw
  omega

/-- Bare Grid Monolinearity Biconditional: bare `m x n` grid is monolinear IFF `gcd(m, n) = 1`. -/
theorem bare_grid_monolinear_iff_coprime {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sonaPlaitLoops m n hn (bareCfg m n) = 1 ↔ Nat.gcd m n = 1 := by
  rw [bare_grid_plait_eq_gcd hm hn]

-- ============================================================================
-- Section 8: Pillar A4 — Exact Kernel-Verified Sona Witnesses & Grid Censuses
-- ============================================================================

/-- Explicit `2 x 2` alternating F_2 Gram matrix of the bare `2 x 3` grid (`nu = 2`, rank `2`). -/
def G23 : Mat 2 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

private theorem mat_eq_of_all {k : Nat} {A B : Mat k k}
    (h : (allFin k).all (fun i => (allFin k).all (fun j => decide (A i j = B i j))) = true) :
    A = B := by
  funext i j
  have h1 := List.all_eq_true.mp h i (allFin_mem i)
  have h2 := List.all_eq_true.mp h1 j (allFin_mem j)
  exact of_decide_eq_true h2

theorem grid_2x3_bare_gram_witness :
    IsAlternating G23 ∧ matMul G23 G23 = matId 2 ∧ matRank G23 = 2 ∧
    sonaPlaitLoops 2 3 (by omega) (bareCfg 2 3) = 1 ∧
    bicycleDim (gridGraph 2 3 (bareCfg 2 3)) = 0 ∧
    cyclomaticNum (gridGraph 2 3 (bareCfg 2 3)) = 2 := by
  have halt : IsAlternating G23 := by
    constructor
    · intro i
      have h : (allFin 2).all (fun k => decide (G23 k k = 0)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp h i (allFin_mem i))
    · intro i j
      have h : (allFin 2).all (fun a => (allFin 2).all (fun b => decide (G23 a b = G23 b a))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (allFin_mem i)) j (allFin_mem j))
  have hinv : matMul G23 G23 = matId 2 := mat_eq_of_all (by decide)
  have hrk : matRank G23 = 2 := (f2_mat_invertible_iff_full_rank G23).mp ⟨G23, hinv, hinv⟩
  have hcp := bare_grid_plait_eq_gcd (m := 2) (n := 3) (by omega) (by omega)
  have hbic := bare_grid_bicycle_dim_eq_gcd_sub_one (m := 2) (n := 3) (by omega) (by omega)
  have heul := euler_cyclomatic_identity (gridGraph 2 3 (bareCfg 2 3))
  have hk := bare_grid_connected (m := 2) (n := 3) (by omega) (by omega)
  have hE : (gridGraph 2 3 (bareCfg 2 3)).E = 7 := rfl
  have hV : (gridGraph 2 3 (bareCfg 2 3)).V = 6 := rfl
  exact ⟨halt, hinv, hrk, hcp, hbic, by omega⟩

/-- Explicit `6 x 6` alternating unit-square Gram matrix of the full `3 x 4` grid (`P_2 x P_3`). -/
def G34 : Mat 6 6 := fun i j =>
  match i.val, j.val with
  | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 1, 4 | 2, 1 | 2, 5
  | 3, 0 | 3, 4 | 4, 1 | 4, 3 | 4, 5 | 5, 2 | 5, 4 => 1
  | _, _ => 0

/-- Exact F_2 inverse of `G34`, certifying `det_F2(G34) = 1` and `rank_F2(G34) = 6`. -/
def G34Inv : Mat 6 6 := fun i j =>
  match i.val, j.val with
  | 0, 1 | 0, 5 | 1, 0 | 1, 2 | 1, 4 | 2, 1 | 2, 3
  | 3, 2 | 3, 4 | 4, 1 | 4, 3 | 4, 5 | 5, 0 | 5, 4 => 1
  | _, _ => 0

private theorem mat6_eq_of_all {A B : Mat 6 6}
    (h : (allFin 6).all (fun i => (allFin 6).all (fun j => decide (A i j = B i j))) = true) :
    A = B := by
  funext i j
  have h1 := List.all_eq_true.mp h i (allFin_mem i)
  have h2 := List.all_eq_true.mp h1 j (allFin_mem j)
  exact of_decide_eq_true h2

theorem grid_3x4_full_nu6_rank6_witness :
    IsAlternating G34 ∧
    matMul G34 G34Inv = matId 6 ∧
    matMul G34Inv G34 = matId 6 ∧
    matRank G34 = 6 ∧
    sonaPlaitLoops 3 4 (by omega) (bareCfg 3 4) = 1 ∧
    bicycleDim (gridGraph 3 4 (bareCfg 3 4)) = 0 ∧
    cyclomaticNum (gridGraph 3 4 (bareCfg 3 4)) = 6 := by
  have halt : IsAlternating G34 := by
    constructor
    · intro i
      have h : (allFin 6).all (fun k => decide (G34 k k = 0)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp h i (allFin_mem i))
    · intro i j
      have h : (allFin 6).all (fun a => (allFin 6).all (fun b => decide (G34 a b = G34 b a))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (allFin_mem i)) j (allFin_mem j))
  have hGH : matMul G34 G34Inv = matId 6 := mat6_eq_of_all (by decide)
  have hHG : matMul G34Inv G34 = matId 6 := mat6_eq_of_all (by decide)
  have hrk : matRank G34 = 6 := (f2_mat_invertible_iff_full_rank G34).mp ⟨G34Inv, hGH, hHG⟩
  have hcp := bare_grid_plait_eq_gcd (m := 3) (n := 4) (by omega) (by omega)
  have hbic := bare_grid_bicycle_dim_eq_gcd_sub_one (m := 3) (n := 4) (by omega) (by omega)
  have heul := euler_cyclomatic_identity (gridGraph 3 4 (bareCfg 3 4))
  have hk := bare_grid_connected (m := 3) (n := 4) (by omega) (by omega)
  have hE : (gridGraph 3 4 (bareCfg 3 4)).E = 17 := rfl
  have hV : (gridGraph 3 4 (bareCfg 3 4)).V = 12 := rfl
  exact ⟨halt, hGH, hHG, hrk, hcp, hbic, by omega⟩

/-- Concrete bare-grid bicycle-dimension witnesses (direct corollaries of the universal theorem). -/
theorem bare_grid_bicycle_dim_witnesses :
    bicycleDim (gridGraph 2 2 (bareCfg 2 2)) = 1 ∧
    bicycleDim (gridGraph 2 3 (bareCfg 2 3)) = 0 ∧
    bicycleDim (gridGraph 2 4 (bareCfg 2 4)) = 1 ∧
    bicycleDim (gridGraph 3 3 (bareCfg 3 3)) = 2 ∧
    bicycleDim (gridGraph 3 4 (bareCfg 3 4)) = 0 ∧
    bicycleDim (gridGraph 4 6 (bareCfg 4 6)) = 1 ∧
    bicycleDim (gridGraph 6 6 (bareCfg 6 6)) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bare_grid_bicycle_dim_eq_gcd_sub_one (m := 2) (n := 2) (by omega) (by omega)
  · exact bare_grid_bicycle_dim_eq_gcd_sub_one (m := 2) (n := 3) (by omega) (by omega)
  · exact bare_grid_bicycle_dim_eq_gcd_sub_one (m := 2) (n := 4) (by omega) (by omega)
  · exact bare_grid_bicycle_dim_eq_gcd_sub_one (m := 3) (n := 3) (by omega) (by omega)
  · exact bare_grid_bicycle_dim_eq_gcd_sub_one (m := 3) (n := 4) (by omega) (by omega)
  · exact bare_grid_bicycle_dim_eq_gcd_sub_one (m := 4) (n := 6) (by omega) (by omega)
  · exact bare_grid_bicycle_dim_eq_gcd_sub_one (m := 6) (n := 6) (by omega) (by omega)

-- ----------------------------------------------------------------------------
-- Exact Mask-Indexed Exhaustive Censuses: 2x2 (4), 2x3 (15+1=16),
-- 2x4 (56+8=64), and 3x3 (192+48=240)!
-- ----------------------------------------------------------------------------

/-- Bitmask encoding of transmitting edge subset on an `m x n` grid:
    bits `0 .. m*(n-1)-1` are H-edges, bits `m*(n-1) .. m*(n-1)+(m-1)*n-1` are V-edges.
    Uses pure kernel-primitive `Nat.div`/`Nat.pow`/`Nat.mod` (zero `Nat.bitwise` well-founded recursion). -/
def maskToCfg (m n mask : Nat) : GridCfg m n where
  hTrans := fun r c => (mask / 2 ^ (r * (n - 1) + c)) % 2 == 1
  vTrans := fun r c => (mask / 2 ^ (m * (n - 1) + r * n + c)) % 2 == 1

def popcountBits (mask : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => popcountBits mask k + if (mask / 2 ^ k) % 2 == 1 then 1 else 0

private theorem popcountBits_le (mask k : Nat) : popcountBits mask k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ j ih => unfold popcountBits; split <;> omega

private theorem popcountBits_add_pow_mul (a b k : Nat) (hb : b < 2 ^ k) :
    ∀ s : Nat, popcountBits (a * 2 ^ k + b) (k + s) = popcountBits a s + popcountBits b k := by
  have hlow : ∀ t : Nat, t ≤ k → popcountBits (a * 2 ^ k + b) t = popcountBits b t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ j ih =>
      intro hjk
      unfold popcountBits
      rw [ih (by omega)]
      have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; omega
      have h2dvd : 2 ∣ 2 ^ (k - j) := by
        have : k - j = (k - j - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact ⟨2 ^ (k - j - 1), by omega⟩
      have hdiv : (a * 2 ^ k + b) / 2 ^ j = b / 2 ^ j + a * 2 ^ (k - j) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ j), Nat.mul_assoc,
            Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
      have hmod : (a * 2 ^ k + b) / 2 ^ j % 2 = b / 2 ^ j % 2 := by
        rw [hdiv]
        rcases h2dvd with ⟨q, hq⟩
        rw [hq, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [hmod]
  intro s
  induction s with
  | zero =>
    rw [Nat.add_zero, popcountBits, Nat.zero_add]
    exact hlow k (Nat.le_refl k)
  | succ j ih =>
    rw [← Nat.add_assoc]
    change popcountBits (a * 2 ^ k + b) (k + j) + (if ((a * 2 ^ k + b) / 2 ^ (k + j)) % 2 == 1 then 1 else 0) =
           (popcountBits a j + (if (a / 2 ^ j) % 2 == 1 then 1 else 0)) + popcountBits b k
    rw [ih]
    have hdiv_step : (a * 2 ^ k + b) / 2 ^ (k + j) = a / 2 ^ j := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have h1 : (a * 2 ^ k + b) / 2 ^ k = a := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt hb, Nat.zero_add]
      rw [h1]
    rw [hdiv_step]
    omega

/-- Raw-Nat single-step plait function matching `(plaitStep m n hn (maskToCfg m n mask) s).val`. -/
def fastPlaitStepVal (m n mask s : Nat) : Nat :=
  let dc := s % 2 == 1
  let dr := (s / 2) % 2 == 1
  let cell := s / 4
  let r := cell / n
  let c := cell % n
  let enc (r' c' : Nat) (dr' dc' : Bool) : Nat :=
    ((r' * n + c') * 2 + (if dr' then 1 else 0)) * 2 + (if dc' then 1 else 0)
  let hT (r' c' : Nat) : Bool := (mask / 2 ^ (r' * (n - 1) + c')) % 2 == 1
  let vT (r' c' : Nat) : Bool := (mask / 2 ^ (m * (n - 1) + r' * n + c')) % 2 == 1
  if (r + c) % 2 == 0 then
    match dr, dc with
    | false, true => if c + 1 < n && hT r c then enc r (c + 1) true false else enc r c true true
    | true, true => if r + 1 < m && vT r c then enc (r + 1) c false false else enc r c true false
    | true, false => if 0 < c && hT r (c - 1) then enc r (c - 1) false true else enc r c false false
    | false, false => if 0 < r && vT (r - 1) c then enc (r - 1) c true true else enc r c false true
  else
    match dr, dc with
    | false, false => if 0 < c && hT r (c - 1) then enc r (c - 1) true true else enc r c true false
    | true, false => if r + 1 < m && vT r c then enc (r + 1) c false true else enc r c true true
    | true, true => if c + 1 < n && hT r c then enc r (c + 1) false false else enc r c false true
    | false, true => if 0 < r && vT (r - 1) c then enc (r - 1) c true false else enc r c false false

def fastSingleCycleLoop (m n mask : Nat) : Nat → Nat → Bool
  | 0, cur => cur == 0
  | k + 1, cur =>
    if cur == 0 then false
    else fastSingleCycleLoop m n mask k (fastPlaitStepVal m n mask cur)

def fastIsMonolinear (m n mask : Nat) : Bool :=
  fastSingleCycleLoop m n mask (4 * m * n - 1) (fastPlaitStepVal m n mask 0)

private theorem if_and_eq_dite_val {N : Nat} (P : Prop) [Decidable P] (b : Bool)
    (f : P ∧ b = true → Fin N) (g : ¬ (P ∧ b = true) → Fin N) (a c : Nat)
    (ha : ∀ h, (f h).val = a) (hc : ∀ h, (g h).val = c) :
    (if (decide P && b) = true then a else c) = (if h : P ∧ b = true then f h else g h).val := by
  by_cases h : P ∧ b = true
  · rw [dite_pos_rw h, decide_eq_true h.1, h.2]; exact (ha h).symm
  · rw [dite_neg_rw h]
    have hf : (decide P && b) = false := by
      cases h1 : decide P
      · rfl
      · cases h2 : b
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, h2⟩ h
    rw [hf]; exact (hc h).symm

private theorem fastPlaitStepVal_eq (m n : Nat) (hn : 1 ≤ n) (mask : Nat) (s : Fin (4 * m * n)) :
    fastPlaitStepVal m n mask s.val = (plaitStep m n hn (maskToCfg m n mask) s).val := by
  unfold fastPlaitStepVal plaitStep plaitStepRaw maskToCfg decR decC decDR decDC
  dsimp only
  split <;>
    (cases ((s.val / 2) % 2 == 1) <;> cases (s.val % 2 == 1) <;> dsimp only <;>
      apply if_and_eq_dite_val <;> (intro _; rfl))

private theorem fastSingleCycleLoop_eq (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (mask : Nat) :
    ∀ (steps : Nat) (cur : Fin (4 * m * n)),
      fastSingleCycleLoop m n mask steps cur.val =
      isSingleCycleLoop (plaitStep m n hn (maskToCfg m n mask))
        ⟨0, Nat.mul_pos (Nat.mul_pos (by omega) hm) hn⟩ steps cur := by
  have hpos : 0 < 4 * m * n := Nat.mul_pos (Nat.mul_pos (by omega) hm) hn
  intro steps
  induction steps with
  | zero =>
    intro cur
    simp only [fastSingleCycleLoop, isSingleCycleLoop]
    by_cases h0 : cur.val = 0
    · have hcur : cur = ⟨0, hpos⟩ := Fin.ext h0
      simp [hcur]
    · have hcur : cur ≠ ⟨0, hpos⟩ := fun h => h0 (congrArg Fin.val h)
      simp [h0, hcur]
  | succ k ih =>
    intro cur
    simp only [fastSingleCycleLoop, isSingleCycleLoop]
    by_cases h0 : cur.val = 0
    · have hcur : cur = ⟨0, hpos⟩ := Fin.ext h0
      simp [hcur]
    · have hcur : cur ≠ ⟨0, hpos⟩ := fun h => h0 (congrArg Fin.val h)
      simp only [beq_iff_eq, h0, hcur, ↓reduceIte]
      rw [fastPlaitStepVal_eq m n hn mask cur]
      exact ih _

/-- Exact Bridge: `fastIsMonolinear m n mask = true <-> sonaPlaitLoops m n hn (maskToCfg m n mask) = 1`. -/
theorem fastIsMonolinear_iff_sonaPlaitLoops_eq_one {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (mask : Nat) :
    fastIsMonolinear m n mask = true ↔ sonaPlaitLoops m n hn (maskToCfg m n mask) = 1 := by
  have hpos : 0 < 4 * m * n := Nat.mul_pos (Nat.mul_pos (by omega) hm) hn
  unfold fastIsMonolinear sonaPlaitLoops
  rw [← isSingleCycle_iff_numCycles_eq_one hpos (plaitStep_isBij m n hn (maskToCfg m n mask))]
  unfold isSingleCycle
  have hstep0 : fastPlaitStepVal m n mask 0 =
      (plaitStep m n hn (maskToCfg m n mask) ⟨0, hpos⟩).val :=
    fastPlaitStepVal_eq m n hn mask ⟨0, hpos⟩
  rw [hstep0, fastSingleCycleLoop_eq m n hm hn mask]

/-- Pruned balanced binary-tree exact edge-weight census (recursion depth `<= totalE`,
    visiting ONLY the `C(totalE, targetE)` exact-weight leaves!). -/
def countMonolinearTree (m n targetE : Nat) : Nat → Nat → Nat → Nat
  | 0, hi, hiPop =>
    if hiPop == targetE && fastIsMonolinear m n hi then 1 else 0
  | k + 1, hi, hiPop =>
    if targetE < hiPop || hiPop + (k + 1) < targetE then 0
    else
      countMonolinearTree m n targetE k (2 * hi) hiPop +
      countMonolinearTree m n targetE k (2 * hi + 1) (hiPop + 1)

/-- Exact edge-count census helper over masks `0 .. 2^E - 1`. -/
def countMonolinearWithEdges (m n totalE targetE : Nat) : Nat :=
  countMonolinearTree m n targetE totalE 0 0

/-- Exact count of ALL monolinear masks `0 .. 2^E - 1` of an `m x n` grid. -/
def exactMonolinearCount (m n totalE : Nat) (hn : 1 ≤ n) : Nat :=
  ((List.range (2 ^ totalE)).filter (fun mask => decide (sonaPlaitLoops m n hn (maskToCfg m n mask) = 1))).length

private theorem range_add_split (A B : Nat) :
    List.range (A + B) = List.range A ++ (List.range B).map (fun t => A + t) := by
  induction B with
  | zero => simp
  | succ B' ihB =>
    rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, ihB]
    simp [List.append_assoc]

private theorem countMonolinearWithEdges_eq_filter (m n totalE targetE : Nat) :
    countMonolinearWithEdges m n totalE targetE =
    ((List.range (2 ^ totalE)).filter (fun mask =>
      popcountBits mask totalE == targetE && fastIsMonolinear m n mask)).length := by
  let p : Nat → Bool := fun mask => popcountBits mask totalE == targetE && fastIsMonolinear m n mask
  have htree : ∀ (k hi hiPop : Nat), k ≤ totalE → popcountBits hi (totalE - k) = hiPop →
      countMonolinearTree m n targetE k hi hiPop =
      (((List.range (2 ^ k)).map (fun i => hi * 2 ^ k + i)).filter p).length := by
    intro k
    induction k with
    | zero =>
      intro hi hiPop _ hpop
      unfold countMonolinearTree
      have hr : List.range (2 ^ 0) = [0] := rfl
      rw [Nat.sub_zero] at hpop
      rw [hr]
      simp only [List.map_cons, List.map_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.filter]
      dsimp only [p]
      rw [hpop]
      cases (hiPop == targetE && fastIsMonolinear m n hi) <;> rfl
    | succ j ih =>
      intro hi hiPop hle hpop
      unfold countMonolinearTree
      by_cases hprune : (targetE < hiPop || hiPop + (j + 1) < targetE) = true
      · rw [ite_true_rw hprune]
        have hfalse : ∀ x ∈ (List.range (2 ^ (j + 1))).map (fun i => hi * 2 ^ (j + 1) + i),
            p x = false := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨i, hi_mem, rfl⟩
          have hi_lt : i < 2 ^ (j + 1) := List.mem_range.mp hi_mem
          have htot : totalE = (j + 1) + (totalE - (j + 1)) := by omega
          have hpx : popcountBits (hi * 2 ^ (j + 1) + i) totalE = hiPop + popcountBits i (j + 1) := by
            conv => lhs; rw [htot]
            rw [popcountBits_add_pow_mul hi i (j + 1) hi_lt (totalE - (j + 1)), hpop]
          have hle_i : popcountBits i (j + 1) ≤ j + 1 := popcountBits_le i (j + 1)
          have hne : popcountBits (hi * 2 ^ (j + 1) + i) totalE ≠ targetE := by
            rw [hpx]
            cases h1 : decide (targetE < hiPop)
            · simp only [h1, Bool.false_or] at hprune
              have h2 : hiPop + (j + 1) < targetE := of_decide_eq_true hprune
              omega
            · have h2 : targetE < hiPop := of_decide_eq_true h1
              omega
          dsimp only [p]
          rw [beq_false_of_ne hne, Bool.false_and]
        have hempty : ∀ l : List Nat, (∀ x ∈ l, p x = false) → (l.filter p).length = 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a t ihl =>
            intro hall
            simp only [List.filter, hall a (List.Mem.head _)]
            exact ihl (fun y hy => hall y (List.Mem.tail _ hy))
        exact (hempty _ hfalse).symm
      · rw [ite_false_rw hprune]
        have hsub : totalE - j = 1 + (totalE - (j + 1)) := by omega
        have hpop0 : popcountBits (2 * hi) (totalE - j) = hiPop := by
          rw [hsub]
          have h0 : 2 * hi = hi * 2 ^ 1 + 0 := by omega
          rw [h0, popcountBits_add_pow_mul hi 0 1 (by omega) (totalE - (j + 1)), hpop]
          rfl
        have hpop1 : popcountBits (2 * hi + 1) (totalE - j) = hiPop + 1 := by
          rw [hsub]
          have h1 : 2 * hi + 1 = hi * 2 ^ 1 + 1 := by omega
          rw [h1, popcountBits_add_pow_mul hi 1 1 (by omega) (totalE - (j + 1)), hpop]
          rfl
        rw [ih (2 * hi) hiPop (by omega) hpop0, ih (2 * hi + 1) (hiPop + 1) (by omega) hpop1]
        have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        rw [hpow, range_add_split (2 ^ j) (2 ^ j), List.map_append, List.filter_append, List.length_append, List.map_map]
        congr 1
        · congr 2; apply List.map_congr_left; intro i _
          rw [Nat.mul_add, Nat.two_mul, Nat.add_mul]
        · congr 2; apply List.map_congr_left; intro i _
          dsimp only [Function.comp]
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]; omega
  unfold countMonolinearWithEdges
  have h0 : popcountBits 0 (totalE - totalE) = 0 := by rw [Nat.sub_self]; rfl
  rw [htree totalE 0 0 (Nat.le_refl totalE) h0]
  have hmap_id : (List.range (2 ^ totalE)).map (fun i => 0 * 2 ^ totalE + i) = List.range (2 ^ totalE) := by
    simp
  rw [hmap_id]

-- Helper: exact popcountBits equals (gridGraph m n (maskToCfg m n mask)).E for concrete grids!
private theorem activeEdges_len_eq_popcount (m n : Nat) (mask : Nat) :
    (gridGraph m n (maskToCfg m n mask)).E = popcountBits mask (m * (n - 1) + (m - 1) * n) := by
  unfold gridGraph activeEdges allPossibleEdges
  dsimp only
  have hpop_range : ∀ k : Nat,
      popcountBits mask k = ((List.range k).filter (fun i => (mask / 2 ^ i) % 2 == 1)).length := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      unfold popcountBits
      rw [ih]
      cases hbit : ((mask / 2 ^ j) % 2 == 1)
      · simp [hbit]
      · simp [hbit]
  rw [hpop_range]
  let bitIdx : GridEdge → Nat
    | .horiz r c => r * (n - 1) + c
    | .vert r c => m * (n - 1) + r * n + c
  have hcfg : ∀ ge : GridEdge, cfgAllows (maskToCfg m n mask) ge = ((mask / 2 ^ bitIdx ge) % 2 == 1) := by
    intro ge; cases ge <;> rfl
  have hflat : ∀ (a b off : Nat),
      ((List.range a).flatMap fun r => (List.range b).map fun c => off + r * b + c) =
      (List.range (a * b)).map (fun t => off + t) := by
    intro a b off
    induction a with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [range_add_split (k * b) b, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro c _
      dsimp only [Function.comp]
      omega
  have hmap_eq :
      ((List.range m).flatMap (fun r => (List.range (n - 1)).map fun c => GridEdge.horiz r c) ++
       (List.range (m - 1)).flatMap (fun r => (List.range n).map fun c => GridEdge.vert r c)).map bitIdx =
      List.range (m * (n - 1) + (m - 1) * n) := by
    rw [List.map_append, List.map_flatMap, List.map_flatMap]
    have h1 : ((List.range m).flatMap fun r =>
                ((List.range (n - 1)).map fun c => GridEdge.horiz r c).map bitIdx) =
              List.range (m * (n - 1)) := by
      have ha : ((List.range m).flatMap fun r =>
                  ((List.range (n - 1)).map fun c => GridEdge.horiz r c).map bitIdx) =
                ((List.range m).flatMap fun r => (List.range (n - 1)).map fun c => 0 + r * (n - 1) + c) := by
        congr 1; funext r; rw [List.map_map]; apply List.map_congr_left; intro c _
        simp [Function.comp, bitIdx]
      rw [ha, hflat m (n - 1) 0]
      simp
    have h2 : ((List.range (m - 1)).flatMap fun r =>
                ((List.range n).map fun c => GridEdge.vert r c).map bitIdx) =
              (List.range ((m - 1) * n)).map (fun t => m * (n - 1) + t) := by
      have hb : ((List.range (m - 1)).flatMap fun r =>
                  ((List.range n).map fun c => GridEdge.vert r c).map bitIdx) =
                ((List.range (m - 1)).flatMap fun r => (List.range n).map fun c => m * (n - 1) + r * n + c) := by
        congr 1; funext r; rw [List.map_map]; apply List.map_congr_left; intro c _
        simp [Function.comp, bitIdx]
      rw [hb, hflat (m - 1) n (m * (n - 1))]
    rw [h1, h2]
    exact (range_add_split (m * (n - 1)) ((m - 1) * n)).symm
  have hfilter_map : ∀ (l : List GridEdge),
      (l.filter (cfgAllows (maskToCfg m n mask))).length =
      ((l.map bitIdx).filter (fun i => (mask / 2 ^ i) % 2 == 1)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter, List.map_cons, hcfg a]
      cases ((mask / 2 ^ bitIdx a) % 2 == 1) <;> simp [ih]
  rw [hfilter_map, hmap_eq]

private theorem partition_monolinear_two_levels {m n totalE e1 e2 : Nat}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : e1 ≠ e2)
    (honly : ∀ mask : Nat, mask < 2 ^ totalE →
      sonaPlaitLoops m n hn (maskToCfg m n mask) = 1 →
      popcountBits mask totalE = e1 ∨ popcountBits mask totalE = e2) :
    exactMonolinearCount m n totalE hn =
      countMonolinearWithEdges m n totalE e1 + countMonolinearWithEdges m n totalE e2 := by
  unfold exactMonolinearCount
  rw [countMonolinearWithEdges_eq_filter m n totalE e1,
      countMonolinearWithEdges_eq_filter m n totalE e2]
  have hsplit : ∀ l : List Nat, (∀ x ∈ l, x < 2 ^ totalE) →
      (l.filter (fun mask => decide (sonaPlaitLoops m n hn (maskToCfg m n mask) = 1))).length =
      (l.filter (fun mask => popcountBits mask totalE == e1 && fastIsMonolinear m n mask)).length +
      (l.filter (fun mask => popcountBits mask totalE == e2 && fastIsMonolinear m n mask)).length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x t ih =>
      intro hlt
      have hx : x < 2 ^ totalE := hlt x (List.Mem.head _)
      have ht : ∀ y ∈ t, y < 2 ^ totalE := fun y hy => hlt y (List.Mem.tail _ hy)
      simp only [List.filter]
      by_cases hmono : sonaPlaitLoops m n hn (maskToCfg m n x) = 1
      · have hfast : fastIsMonolinear m n x = true :=
          (fastIsMonolinear_iff_sonaPlaitLoops_eq_one hm hn x).mpr hmono
        rw [decide_eq_true hmono, hfast]
        rcases honly x hx hmono with h1 | h2
        · have hb1 : (popcountBits x totalE == e1) = true := beq_iff_eq.mpr h1
          have hb2 : (popcountBits x totalE == e2) = false := beq_false_of_ne (by omega)
          simp only [hb1, hb2, Bool.true_and, Bool.false_and, List.length_cons, ih ht]; omega
        · have hb1 : (popcountBits x totalE == e1) = false := beq_false_of_ne (by omega)
          have hb2 : (popcountBits x totalE == e2) = true := beq_iff_eq.mpr h2
          simp only [hb1, hb2, Bool.true_and, Bool.false_and, List.length_cons, ih ht]; omega
      · have hfast : fastIsMonolinear m n x = false := by
          cases hf : fastIsMonolinear m n x
          · rfl
          · exact absurd ((fastIsMonolinear_iff_sonaPlaitLoops_eq_one hm hn x).mp hf) hmono
        rw [decide_eq_false hmono, hfast]
        simp only [Bool.and_false, ih ht]
  exact hsplit (List.range (2 ^ totalE)) (fun x hx => List.mem_range.mp hx)

/-- Exact Exhaustive `2 x 2` Sona Census (`16` configs): `4` spanning trees, `0` non-tree, `4` total. -/
theorem sona_census_2x2_exact :
    countMonolinearWithEdges 2 2 4 3 = 4 ∧
    countMonolinearWithEdges 2 2 4 4 = 0 ∧
    exactMonolinearCount 2 2 4 (by omega) = 4 := by
  have h3 : countMonolinearWithEdges 2 2 4 3 = 4 := by decide
  have h4 : countMonolinearWithEdges 2 2 4 4 = 0 := by decide
  have htot : exactMonolinearCount 2 2 4 (by omega) = 4 := by
    rw [partition_monolinear_two_levels (m := 2) (n := 2) (totalE := 4) (e1 := 3) (e2 := 4)
        (by omega) (by omega) (by omega)]
    · rw [h3, h4]
    · intro mask _ hmono
      have hc := sona_monolinear_edge_count_constraint (m := 2) (n := 2) (by omega) (by omega)
        (maskToCfg 2 2 mask) hmono
      rw [activeEdges_len_eq_popcount 2 2 mask, show 2 * (2 - 1) + (2 - 1) * 2 = 4 from rfl] at hc
      have hle := popcountBits_le mask 4
      omega
  exact ⟨h3, h4, htot⟩

/-- Exact Exhaustive `2 x 3` Sona Census (`128` configs): `15` spanning trees + `1` non-tree
    (`mask = 127`, `nu = 2`) = `16` total monolinear! -/
theorem sona_census_2x3_exact :
    countMonolinearWithEdges 2 3 7 5 = 15 ∧
    countMonolinearWithEdges 2 3 7 7 = 1 ∧
    sonaPlaitLoops 2 3 (by omega) (maskToCfg 2 3 127) = 1 ∧
    exactMonolinearCount 2 3 7 (by omega) = 16 := by
  have h5 : countMonolinearWithEdges 2 3 7 5 = 15 := by decide
  have h7 : countMonolinearWithEdges 2 3 7 7 = 1 := by decide
  have hw : sonaPlaitLoops 2 3 (by omega) (maskToCfg 2 3 127) = 1 :=
    (fastIsMonolinear_iff_sonaPlaitLoops_eq_one (m := 2) (n := 3) (by omega) (by omega) 127).mp (by decide)
  have htot : exactMonolinearCount 2 3 7 (by omega) = 16 := by
    rw [partition_monolinear_two_levels (m := 2) (n := 3) (totalE := 7) (e1 := 5) (e2 := 7)
        (by omega) (by omega) (by omega)]
    · rw [h5, h7]
    · intro mask _ hmono
      have hc := sona_monolinear_edge_count_constraint (m := 2) (n := 3) (by omega) (by omega)
        (maskToCfg 2 3 mask) hmono
      rw [activeEdges_len_eq_popcount 2 3 mask, show 2 * (3 - 1) + (2 - 1) * 3 = 7 from rfl] at hc
      have hle := popcountBits_le mask 7
      omega
  exact ⟨h5, h7, hw, htot⟩

/-- Exact Exhaustive `2 x 4` Sona Census (`1,024` configs): `56` spanning trees + `8` non-trees
    (`nu = 2`: masks `511, 767, 895, 959, 991, 1015, 1019, 1022`) = `64` total monolinear! -/
theorem sona_census_2x4_exact :
    countMonolinearWithEdges 2 4 10 7 = 56 ∧
    countMonolinearWithEdges 2 4 10 9 = 8 ∧
    exactMonolinearCount 2 4 10 (by omega) = 64 ∧
    ([511, 767, 895, 959, 991, 1015, 1019, 1022].all (fun m => fastIsMonolinear 2 4 m)) = true := by
  have h7 : countMonolinearWithEdges 2 4 10 7 = 56 := by decide
  have h9 : countMonolinearWithEdges 2 4 10 9 = 8 := by decide
  have hw8 : ([511, 767, 895, 959, 991, 1015, 1019, 1022].all (fun m => fastIsMonolinear 2 4 m)) = true := by
    decide
  have htot : exactMonolinearCount 2 4 10 (by omega) = 64 := by
    rw [partition_monolinear_two_levels (m := 2) (n := 4) (totalE := 10) (e1 := 7) (e2 := 9)
        (by omega) (by omega) (by omega)]
    · rw [h7, h9]
    · intro mask _ hmono
      have hc := sona_monolinear_edge_count_constraint (m := 2) (n := 4) (by omega) (by omega)
        (maskToCfg 2 4 mask) hmono
      rw [activeEdges_len_eq_popcount 2 4 mask, show 2 * (4 - 1) + (2 - 1) * 4 = 10 from rfl] at hc
      have hle := popcountBits_le mask 10
      omega
  exact ⟨h7, h9, htot, hw8⟩

/-- Exact Exhaustive `3 x 3` Sona Census (`4,096` configs): `192` spanning trees + `48` non-trees
    (`nu = 2`, `0` at odd `nu = 1, 3`, `0` at bare `nu = 4` since `gcd(3, 3) = 3`) = `240` total monolinear! -/
theorem sona_census_3x3_exact :
    countMonolinearWithEdges 3 3 12 8 = 192 ∧
    countMonolinearWithEdges 3 3 12 10 = 48 ∧
    exactMonolinearCount 3 3 12 (by omega) = 240 := by
  have h8 : countMonolinearWithEdges 3 3 12 8 = 192 := by decide
  have h10 : countMonolinearWithEdges 3 3 12 10 = 48 := by decide
  -- For mask < 4096, popcountBits mask 12 = 12 forces mask = 4095, which is bareCfg 3 3 (c_P = gcd 3 3 = 3 != 1)!
  have hpop12_eq : ∀ mask : Nat, mask < 2 ^ 12 → popcountBits mask 12 = 12 → mask = 4095 := by
    have aux : ∀ (k m : Nat), m < 2 ^ k → popcountBits m k = k → m = 2 ^ k - 1 := by
      intro k
      induction k with
      | zero => intro m hm _; omega
      | succ j ih =>
        intro m hm hp
        unfold popcountBits at hp
        have hle := popcountBits_le m j
        have hbit : ((m / 2 ^ j) % 2 == 1) = true := by
          cases h : ((m / 2 ^ j) % 2 == 1)
          · rw [h] at hp; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp; omega
          · rfl
        have hpj : popcountBits m j = j := by
          rw [hbit] at hp; simp only [↓reduceIte] at hp; omega
        have hge : 2 ^ j ≤ m := by
          have hdiv : (m / 2 ^ j) % 2 = 1 := beq_iff_eq.mp hbit
          have hpos_div : 1 ≤ m / 2 ^ j := by
            cases hq : m / 2 ^ j with
            | zero => rw [hq] at hdiv; cases hdiv
            | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          have hmul := (Nat.le_div_iff_mul_le (Nat.pow_pos (show 0 < 2 by omega))).mp hpos_div
          simpa [Nat.one_mul] using hmul
        have hlow_lt : m - 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at hm; omega
        have hpop_sub : popcountBits (m - 2 ^ j) j = popcountBits m j := by
          have hsub_bit : ∀ t : Nat, t < j →
              ((m - 2 ^ j) / 2 ^ t) % 2 = (m / 2 ^ t) % 2 := by
            intro t ht
            have hpow_div : 2 ^ j = 2 ^ t * 2 ^ (j - t) := by
              rw [← Nat.pow_add]; congr 1; omega
            have h2dvd : 2 ∣ 2 ^ (j - t) := by
              have : j - t = (j - t - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; exact ⟨2 ^ (j - t - 1), by omega⟩
            have hm_eq : m = (m - 2 ^ j) + 2 ^ t * 2 ^ (j - t) := by omega
            have hdiv_eq : m / 2 ^ t = (m - 2 ^ j) / 2 ^ t + 2 ^ (j - t) := by
              conv => lhs; rw [hm_eq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
            rw [hdiv_eq]
            rcases h2dvd with ⟨q, hq⟩
            rw [hq, Nat.add_mul_mod_self_left]
          have hgen : ∀ s : Nat, s ≤ j → popcountBits (m - 2 ^ j) s = popcountBits m s := by
            intro s
            induction s with
            | zero => intro _; rfl
            | succ s' ihs =>
              intro hs
              unfold popcountBits
              rw [ihs (by omega), hsub_bit s' (by omega)]
          exact hgen j (Nat.le_refl j)
        rw [← hpop_sub] at hpj
        have hrec := ih (m - 2 ^ j) hlow_lt hpj
        rw [Nat.pow_succ]; omega
    exact aux 12
  have h4095_ne : sonaPlaitLoops 3 3 (by omega) (maskToCfg 3 3 4095) ≠ 1 := by
    intro h1
    have hf := (fastIsMonolinear_iff_sonaPlaitLoops_eq_one (m := 3) (n := 3) (by omega) (by omega) 4095).mpr h1
    have hfalse : fastIsMonolinear 3 3 4095 = false := by decide
    rw [hfalse] at hf; cases hf
  have htot : exactMonolinearCount 3 3 12 (by omega) = 240 := by
    rw [partition_monolinear_two_levels (m := 3) (n := 3) (totalE := 12) (e1 := 8) (e2 := 10)
        (by omega) (by omega) (by omega)]
    · rw [h8, h10]
    · intro mask hlt hmono
      have hc := sona_monolinear_edge_count_constraint (m := 3) (n := 3) (by omega) (by omega)
        (maskToCfg 3 3 mask) hmono
      rw [activeEdges_len_eq_popcount 3 3 mask, show 3 * (3 - 1) + (3 - 1) * 3 = 12 from rfl] at hc
      have hle := popcountBits_le mask 12
      by_cases h12 : popcountBits mask 12 = 12
      · exfalso
        have h4095 := hpop12_eq mask hlt h12
        rw [h4095] at hmono
        exact h4095_ne hmono
      · omega
  exact ⟨h8, h10, htot⟩

end SonaYupanaSymplectic
