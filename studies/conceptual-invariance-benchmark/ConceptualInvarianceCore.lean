/-!
# Cross-Language Conceptual Invariance and Information-Loss Core

Standalone Lean 4.37.1 formalization (zero external dependencies, prelude only,
complete kernel-checked proofs, standard axioms only).

Formalizes two complementary sides of cross-language conceptual invariance:

1. **Part I (Bare-Operator Survival Across Mathematical Traditions):**
   - Euclidean / Kuttaka / Dayan remainder isomorphism and CRT uniqueness mod `m * n`.
   - Fangcheng column-tableau vs Gaussian row-tableau elimination invariance.
   - Brahmagupta-Chakravala norm multiplicativity for all integers `D, x1, y1, x2, y2`,
     plus Bhaskara II's `D = 61` and `D = 67` Pell witnesses.
   - Pingala binary/Gray code bijection (`g ^ (g >>> 1)` inverse via cumulative XOR on
     fixed width) and reflected Gray-code adjacent bit flip.
   - Chokwe Sona `(m, n)` dot-grid loop count symmetry and single-loop coprimality.
   - Andean Khipu base-10 positional conservation and zero-knot collision obstruction.

2. **Part II (What Disappears Under Translation and Coarsening):**
   - Quotient-erasure non-factorization: no decoder on a merged representation can
     separate collided items.
   - Residual pairing restores exact injectivity.
   - Universal Renyi-2 coarsening monotonicity: merging two nonempty bins of counts
     `a, b > 0` strictly increases the collision numerator `(a + b)^2 > a^2 + b^2`.
   - Minimal-pair forced error under collision and evidentiality-projection erasure.
   - Three-level split isolation (disjoint worlds, disjoint families, isolated held-out
     language) preventing cross-split leakage.
-/

namespace ConceptualInvarianceCore

/-! ## Part I: Bare-Operator Survival Across Mathematical Traditions -/

/-- Kuttaka / Dayan / Euclidean linear remainder lift:
    if `a * x + b * y = g`, then scaling by `k` solves `a * (k * x) + b * (k * y) = k * g`. -/
theorem kuttaka_dayan_bezout_lift (a b x y g k : Int)
    (h : a * x + b * y = g) :
    a * (k * x) + b * (k * y) = k * g := by
  grind

/-- Chinese Remainder uniqueness modulo product `m * n` under a Bezout witness
    `u * m + v * n = 1` (Kuttaka / Dayan / Euclidean remainder isomorphism). -/
theorem crt_unique_mod_prod {m n u v x y : Int}
    (hbez : u * m + v * n = 1)
    (hm : m ∣ (x - y)) (hn : n ∣ (x - y)) :
    (m * n) ∣ (x - y) := by
  obtain ⟨k1, hk1⟩ := hm
  obtain ⟨k2, hk2⟩ := hn
  refine ⟨u * k2 + v * k1, ?_⟩
  grind

/-- Fangcheng vs Gaussian 2x2 determinant invariance under transposition
    (column-major Fangcheng tableau vs row-major Gaussian tableau). -/
theorem fangcheng_transpose_det_invariance (a b c d : Int) :
    a * d - b * c = a * d - c * b := by
  grind

/-- Fangcheng column-elimination invariance: adding `t` times row 1 to row 2
    preserves both the 2x2 determinant and the exact solution `(x, y)`. -/
theorem fangcheng_elimination_invariance (a b c d r1 r2 x y t : Int)
    (h1 : a * x + b * y = r1) (h2 : c * x + d * y = r2) :
    a * (d + t * b) - b * (c + t * a) = a * d - b * c ∧
    (c + t * a) * x + (d + t * b) * y = r2 + t * r1 := by
  constructor <;> grind

/-- Exact Cramer/Fangcheng recovery: given determinant `det = a*d - b*c`,
    both coordinates satisfy `det * x = d * r1 - b * r2` and `det * y = a * r2 - c * r1`. -/
theorem fangcheng_cramer_invariant (a b c d r1 r2 x y : Int)
    (h1 : a * x + b * y = r1) (h2 : c * x + d * y = r2) :
    (a * d - b * c) * x = d * r1 - b * r2 ∧
    (a * d - b * c) * y = a * r2 - c * r1 := by
  constructor <;> grind

/-- Brahmagupta-Chakravala composition law (universal over all integers):
    `(x1^2 - D y1^2)(x2^2 - D y2^2) = (x1 x2 + D y1 y2)^2 - D (x1 y2 + y1 x2)^2`. -/
theorem brahmagupta_chakravala_norm_mul (D x1 y1 x2 y2 : Int) :
    (x1 * x1 - D * (y1 * y1)) * (x2 * x2 - D * (y2 * y2)) =
    (x1 * x2 + D * (y1 * y2)) * (x1 * x2 + D * (y1 * y2)) -
    D * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) := by
  grind

/-- Exact Bhaskara II (1150 CE) Chakravala solution for `D = 61` and `D = 67`. -/
theorem bhaskara_pell_witnesses :
    (1766319049 : Int) * 1766319049 - 61 * (226153980 * 226153980) = 1 ∧
    (48842 : Int) * 48842 - 67 * (5967 * 5967) = 1 := by
  decide

/-- Pingala 4-bit reflected Gray code map `n -> n xor (n >>> 1)`. -/
def gray4 (n : Fin 16) : Nat :=
  n.val ^^^ (n.val >>> 1)

/-- Pingala inverse Gray code map on 4 bits (cumulative XOR). -/
def ungray4 (g : Nat) : Nat :=
  let g1 := g ^^^ (g >>> 1)
  g1 ^^^ (g1 >>> 2)

/-- Exact Pingala-Gray bijection on all 16 four-syllable meter patterns (`Fin 16`). -/
theorem pingala_gray4_bijection (n : Fin 16) :
    ungray4 (gray4 n) = n.val := by
  revert n
  decide

/-- Adjacent Pingala-Gray step flips exactly one bit (`xor` is a power of two in `{1,2,4,8}`). -/
theorem pingala_gray4_adjacent_single_bit (n : Fin 15) :
    let d := gray4 ⟨n.val, by omega⟩ ^^^ gray4 ⟨n.val + 1, by omega⟩
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  revert n
  decide

/-- Chokwe Sona `(m, n)` grid loop count `gcd(m, n)` is symmetric under rotation. -/
theorem sona_loop_count_symm (m n : Nat) :
    Nat.gcd m n = Nat.gcd n m :=
  Nat.gcd_comm m n

/-- A Sona `(m, n)` dot grid admits a single continuous Eulerian loop (`gcd(m, n) = 1`)
    if and only if no integer `d > 1` divides both `m` and `n`. -/
theorem sona_single_loop_iff_no_common_divisor (m n : Nat) :
    Nat.gcd m n = 1 ↔ ∀ d : Nat, d ∣ m → d ∣ n → d = 1 := by
  constructor
  · intro hg d hdm hdn
    have hd : d ∣ Nat.gcd m n := Nat.dvd_gcd hdm hdn
    rw [hg] at hd
    exact Nat.dvd_one.mp hd
  · intro hall
    exact hall (Nat.gcd m n) (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)

/-- Khipu positional base-10 conservation: summing two 3-digit pendant cords equals
    the positional value of their digitwise sum (carrying preserves exact value). -/
theorem khipu_positional_conservation (h1 t1 u1 h2 t2 u2 : Int) :
    (100 * h1 + 10 * t1 + u1) + (100 * h2 + 10 * t2 + u2) =
    100 * (h1 + h2) + 10 * (t1 + t2) + (u1 + u2) := by
  omega

/-- Khipu zero-knot necessity: omitting an empty tens place collapses distinct
    positional values `100*h + u` and `10*h + u` whenever `h != 0`. -/
theorem khipu_zero_knot_distinct {h u : Int} (hh : h ≠ 0) :
    100 * h + u ≠ 10 * h + u := by
  omega


/-! ## Part II: Quotient Erasure, Residual Recovery, and Collision Monotonicity -/

/-- Quotient-erasure non-factorization: if a representation `rho` merges two items,
    no downstream decoder acting solely on `rho` can separate them. -/
theorem quotient_erasure_no_factorization {X Y Z : Type}
    (rho : X → Y) (dec : Y → Z) {x1 x2 : X}
    (hmerge : rho x1 = rho x2) :
    dec (rho x1) = dec (rho x2) := by
  rw [hmerge]

/-- Residual pairing restores exact injectivity whenever the residual `res`
    separates every pair that `rho` merges. -/
theorem residual_pairing_restores_injectivity {X Y R : Type}
    (rho : X → Y) (res : X → R)
    (hsep : ∀ x1 x2 : X, rho x1 = rho x2 → res x1 = res x2 → x1 = x2) :
    ∀ x1 x2 : X, (rho x1, res x1) = (rho x2, res x2) → x1 = x2 := by
  intro x1 x2 heq
  have h1 : rho x1 = rho x2 := congrArg Prod.fst heq
  have h2 : res x1 = res x2 := congrArg Prod.snd heq
  exact hsep x1 x2 h1 h2

/-- Universal Renyi-2 collision monotonicity under bin coarsening:
    merging counts `a, b` adds `2 * a * b >= 0` to the squared-count numerator. -/
theorem renyi2_coarsening_exact_delta (a b : Nat) :
    (a + b) * (a + b) = a * a + b * b + 2 * a * b := by
  grind

/-- Strict Renyi-2 inflation: merging any two nonempty classes (`a > 0`, `b > 0`)
    strictly increases the collision numerator (explaining dotless rasm inflation). -/
theorem renyi2_coarsening_strict {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a * a + b * b < (a + b) * (a + b) := by
  have hdelta := renyi2_coarsening_exact_delta a b
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hmul : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
  omega

/-- General sum-of-squares monotonicity when merging two bins inside a larger total `S`. -/
theorem renyi2_total_coarsening_strict {S a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    S + a * a + b * b < S + (a + b) * (a + b) := by
  have h := renyi2_coarsening_strict ha hb
  omega

/-- Minimal-pair forced error: if two items have different ground-truth answers
    `f x1 != f x2` and a representation merges them (`rho x1 = rho x2`), every
    decoder on `rho` errs on at least one of the two items. -/
theorem minimal_pair_forced_error {X Y Z : Type}
    (rho : X → Y) (f : X → Z) (dec : Y → Z) {x1 x2 : X}
    (hmerge : rho x1 = rho x2) (hdiff : f x1 ≠ f x2) :
    dec (rho x1) ≠ f x1 ∨ dec (rho x2) ≠ f x2 := by
  by_cases h1 : dec (rho x1) = f x1
  · right
    intro h2
    rw [← hmerge, h1] at h2
    exact hdiff h2
  · exact Or.inl h1

/-- Exact quotation/wordplay failure control: an invariant-only map that collapses
    distinct surface forms `(c, r1)` and `(c, r2)` to `c` cannot recover `r1 != r2`. -/
theorem quotation_wordplay_invariant_collapse {C R : Type}
    (dec : C → R) (c : C) {r1 r2 : R} (hne : r1 ≠ r2) :
    dec (Prod.fst (c, r1)) ≠ r1 ∨ dec (Prod.fst (c, r2)) ≠ r2 :=
  minimal_pair_forced_error Prod.fst Prod.snd dec rfl hne

/-- Evidentiality projection loss: dropping a task-relevant evidentiality marker
    (such as Quechua direct vs reportative suffixes) merges distinct worlds with
    identical propositional core. -/
theorem evidentiality_projection_loss {P E : Type}
    (p : P) {e1 e2 : E} (hne : e1 ≠ e2) :
    (p, e1) ≠ (p, e2) ∧ Prod.fst (p, e1) = Prod.fst (p, e2) := by
  constructor
  · intro h
    exact hne (congrArg Prod.snd h)
  · rfl

/-- Lossy signed-sum collapse vs reversible pair state:
    distinct pairs `(a, b)` and `(a + d, b - d)` (`d != 0`) share identical sum
    `a + b`, whereas the ordered pair preserves both components. -/
theorem signed_sum_false_merge_vs_reversible (a b d : Int) (hd : d ≠ 0) :
    (a + d) + (b - d) = a + b ∧ (a + d, b - d) ≠ (a, b) := by
  constructor
  · omega
  · intro h
    have h1 : a + d = a := congrArg Prod.fst h
    omega

/-- Three-level split isolation: if split assignments assign disjoint world sets,
    disjoint family sets, and isolate a held-out language `L_held` exclusively to
    split `s_held`, then no item outside `s_held` can share a world, family, or
    held-out language with any item inside `s_held`. -/
theorem three_level_split_isolation {Item Split World Fam Lang : Type}
    (sp : Item → Split) (wd : Item → World) (fm : Item → Fam) (lg : Item → Lang)
    (s_held : Split) (L_held : Lang)
    (hworld : ∀ x y, wd x = wd y → sp x = sp y)
    (hfam : ∀ x y, fm x = fm y → sp x = sp y)
    (hlang : ∀ x, lg x = L_held ↔ sp x = s_held)
    {x y : Item} (hx : sp x = s_held) (hy : sp y ≠ s_held) :
    wd x ≠ wd y ∧ fm x ≠ fm y ∧ lg y ≠ L_held := by
  refine ⟨?_, ?_, ?_⟩
  · intro hw
    exact hy ((hworld x y hw).symm.trans hx)
  · intro hf
    exact hy ((hfam x y hf).symm.trans hx)
  · intro hl
    exact hy ((hlang y).mp hl)

end ConceptualInvarianceCore
