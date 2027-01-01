/-!
# Akan Oware, Yoruba Ayo, and Tchoukaillon Sowing Dynamics x Complete-Bipartite Bicycle Rank

Pure-`Init` Lean 4.37.1 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, zero `ofReduceBool`) across three mathematically linked pillars:

- **Pillar 1 (Akan Oware and Yoruba Ayo Sowing & Capture Automaton):**
  Non-abelian capture-free skip-origin sowing commutator on 6-pit and 12-pit rings,
  universal symbolic seed-conservation laws, Akan *Kroo* two-lap Grand Slam seed
  threshold `22 - pit` (`pit = 0..5`) with universal Grand Slam capture-forfeiture
  opponent-survival law and near-slam 10-seed capture contrast, universal symbolic
  Zermelo-Bellman retrograde certificate uniqueness and infinite-draw trajectory
  theorems, and complete kernel-certified 12-pit Akan Oware retrograde endgames for
  `S = 1` (`12 = 5W / 7L / 0D` + pit-5 mandatory-feeding inversion),
  `S = 2` (`78 = 24W / 41L / 13D` with `11` 1-vs-1 chase states + `2` 2-vs-0 bridge
  states forming one unique `12`-cycle attractor + `1` transient entry), and
  `S = 3` (`364 = 121W / 179L / 64D`).

- **Pillar 2 (Collision with Complete-Bipartite `K_{2,K}` Binary Bicycle Rank & `C_12` Sandpile):**
  Universal binary cycle-is-cut inclusion `C(K_{2,K}) ⊆ C*(K_{2,K})`, universal vanishing
  cycle-Gram pairing over `F_2`, exact bicycle cardinality `2^(K - 1)` (dimension `K - 1`,
  giving `5` at `K = 6` and non-LCD for every `K >= 2`), universal failure of full-ring
  stride-2 coprimality on every `2K`-pit board, exact Akan skip-origin primality puncture
  `Z / 12Z -> Z / 11Z` (`10 / 10` nontrivial strides Hamiltonian at `K = 6` vs `4 / 11`
  on full-ring Ayo mod `12` and `6 / 8` at `K = 5` mod `9`), universal Kirchhoff
  tridiagonal determinant `det L'(C_{m+1}) = m + 1`, and explicit `11 x 11` unimodular
  integer Smith Normal Form `P * L'(C_12) * Q = diag(1^10, 12)`.

- **Pillar 3 (Tchoukaillon / Mancala Solitaire, Broline-Loeb Sieve, & Romein-Bal Bijections):**
  Universal symbolic Tchoukaillon inverse-sowing conservation, forward-harvesting
  duality, and `n`-move solvability for all `n`, exact match between simulated
  Tchoukaillon pit-reach thresholds and the Broline-Loeb ceiling sieve across `m = 1..27`,
  universal symbolic evenness `2 | b(m)` for all `m >= 2`, exact `b(200) = 12732`
  rational `pi` bracket `200^2 / b(200) = 10000 / 3183 in (3141/1000, 3142/1000)`,
  and two-sided Romein-Bal stars-and-bars rank/unrank bijections across `S = 1..4`
  (`12, 78, 364, 1365` states) plus exact `S = 48` Awari binomial slices.
-/

namespace OwareAyoTchoukaillonGu5

set_option maxRecDepth 32768

private theorem ite_pos_rw {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg_rw {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

-- ============================================================================
-- Section 1: 6-Pit Capture-Free Skip-Origin Sowing & Non-Abelian Commutator
-- ============================================================================

/-- Six-pit circular board for capture-free skip-origin sowing witnesses. -/
structure Board6 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  deriving DecidableEq, Repr

namespace Board6

def sum (b : Board6) : Nat :=
  b.p0 + b.p1 + b.p2 + b.p3 + b.p4 + b.p5

def get (b : Board6) (i : Nat) : Nat :=
  match i with
  | 0 => b.p0
  | 1 => b.p1
  | 2 => b.p2
  | 3 => b.p3
  | 4 => b.p4
  | _ => b.p5

def set (b : Board6) (i v : Nat) : Board6 :=
  match i with
  | 0 => { b with p0 := v }
  | 1 => { b with p1 := v }
  | 2 => { b with p2 := v }
  | 3 => { b with p3 := v }
  | 4 => { b with p4 := v }
  | _ => { b with p5 := v }

def inc (b : Board6) (i : Nat) : Board6 :=
  match i with
  | 0 => { b with p0 := b.p0 + 1 }
  | 1 => { b with p1 := b.p1 + 1 }
  | 2 => { b with p2 := b.p2 + 1 }
  | 3 => { b with p3 := b.p3 + 1 }
  | 4 => { b with p4 := b.p4 + 1 }
  | _ => { b with p5 := b.p5 + 1 }

theorem inc_sum (b : Board6) (i : Nat) : (b.inc i).sum = b.sum + 1 := by
  cases b
  unfold inc sum
  split <;> simp <;> omega

theorem set_zero_sum (b : Board6) (i : Nat) (hi : i < 6) :
    (b.set i 0).sum + b.get i = b.sum := by
  cases b
  match i with
  | 0 | 1 | 2 | 3 | 4 => unfold set get sum; simp; omega
  | 5 => unfold set get sum; simp
  | n + 6 => omega

end Board6

/-- Advance one sowing position counterclockwise on 6 pits, skipping `origin`. -/
def nextSkipPos6 (origin pos : Nat) : Nat :=
  let cand := (pos + 1) % 6
  if cand == origin then (pos + 2) % 6 else cand

theorem nextSkipPos6_lt (origin pos : Nat) : nextSkipPos6 origin pos < 6 := by
  unfold nextSkipPos6
  simp only []
  split <;> omega

theorem nextSkipPos6_ne_origin (origin pos : Nat) :
    nextSkipPos6 origin pos ≠ origin := by
  unfold nextSkipPos6
  simp only []
  by_cases hc : ((pos + 1) % 6 == origin) = true
  · rw [ite_pos_rw hc]
    have hEq : (pos + 1) % 6 = origin := LawfulBEq.eq_of_beq hc
    omega
  · rw [ite_neg_rw hc]
    intro hEq
    exact hc (beq_iff_eq.mpr hEq)

/-- Structurally recursive skip-origin sowing loop on 6 pits. -/
def sowLoop6 (origin pos : Nat) : Nat → Board6 → Board6
  | 0, b => b
  | rem + 1, b =>
    let nxt := nextSkipPos6 origin pos
    sowLoop6 origin nxt rem (b.inc nxt)

theorem sowLoop6_preserves_sum (origin pos rem : Nat) (b : Board6) :
    (sowLoop6 origin pos rem b).sum = b.sum + rem := by
  induction rem generalizing pos b with
  | zero => simp [sowLoop6]
  | succ r ih =>
    simp only [sowLoop6]
    rw [ih, Board6.inc_sum]
    omega

/-- Capture-free skip-origin sowing from `pit` on a 6-pit circular board. -/
def sowRing6 (b : Board6) (pit : Nat) : Board6 :=
  let seeds := b.get pit
  sowLoop6 pit pit seeds (b.set pit 0)

/-- Universal seed-sum conservation of 6-pit capture-free skip-origin sowing. -/
theorem sowRing6_preserves_sum (b : Board6) (pit : Nat) (h : pit < 6) :
    (sowRing6 b pit).sum = b.sum := by
  unfold sowRing6
  rw [sowLoop6_preserves_sum]
  exact Board6.set_zero_sum b pit h

/-- Canonical 2-seed initial witness `s_0 = (1, 1, 0, 0, 0, 0)`. -/
def commWitness6 : Board6 := ⟨1, 1, 0, 0, 0, 0⟩

/-- Sowing pit 0 then pit 1 on `(1, 1, 0, 0, 0, 0)` yields `(0, 0, 1, 1, 0, 0)`. -/
theorem sowRing6_commutator_01_val :
    sowRing6 (sowRing6 commWitness6 0) 1 = ⟨0, 0, 1, 1, 0, 0⟩ := by
  decide

/-- Sowing pit 1 then pit 0 on `(1, 1, 0, 0, 0, 0)` yields `(0, 1, 1, 0, 0, 0)`. -/
theorem sowRing6_commutator_10_val :
    sowRing6 (sowRing6 commWitness6 1) 0 = ⟨0, 1, 1, 0, 0, 0⟩ := by
  decide

/-- Skip-origin sowing operators generate a non-abelian transformation monoid. -/
theorem sowRing6_non_abelian_commutator :
    sowRing6 (sowRing6 commWitness6 0) 1 ≠ sowRing6 (sowRing6 commWitness6 1) 0 := by
  decide

-- ============================================================================
-- Section 2: 12-Pit Akan Oware Automaton, Conservation & Kroo 22-Pit Structure
-- ============================================================================

/-- Standard 12-pit Akan Oware / Yoruba Ayo board (`p0..p5` = South/P0, `p6..p11` = North/P1). -/
structure Board12 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat
  p9 : Nat
  p10 : Nat
  p11 : Nat
  deriving DecidableEq, Repr

namespace Board12

def sumP0 (b : Board12) : Nat :=
  b.p0 + b.p1 + b.p2 + b.p3 + b.p4 + b.p5

def sumP1 (b : Board12) : Nat :=
  b.p6 + b.p7 + b.p8 + b.p9 + b.p10 + b.p11

def totalSeeds (b : Board12) : Nat :=
  b.sumP0 + b.sumP1

def get (b : Board12) (i : Nat) : Nat :=
  match i with
  | 0 => b.p0
  | 1 => b.p1
  | 2 => b.p2
  | 3 => b.p3
  | 4 => b.p4
  | 5 => b.p5
  | 6 => b.p6
  | 7 => b.p7
  | 8 => b.p8
  | 9 => b.p9
  | 10 => b.p10
  | _ => b.p11

def set (b : Board12) (i v : Nat) : Board12 :=
  match i with
  | 0 => { b with p0 := v }
  | 1 => { b with p1 := v }
  | 2 => { b with p2 := v }
  | 3 => { b with p3 := v }
  | 4 => { b with p4 := v }
  | 5 => { b with p5 := v }
  | 6 => { b with p6 := v }
  | 7 => { b with p7 := v }
  | 8 => { b with p8 := v }
  | 9 => { b with p9 := v }
  | 10 => { b with p10 := v }
  | _ => { b with p11 := v }

def inc (b : Board12) (i : Nat) : Board12 :=
  match i with
  | 0 => { b with p0 := b.p0 + 1 }
  | 1 => { b with p1 := b.p1 + 1 }
  | 2 => { b with p2 := b.p2 + 1 }
  | 3 => { b with p3 := b.p3 + 1 }
  | 4 => { b with p4 := b.p4 + 1 }
  | 5 => { b with p5 := b.p5 + 1 }
  | 6 => { b with p6 := b.p6 + 1 }
  | 7 => { b with p7 := b.p7 + 1 }
  | 8 => { b with p8 := b.p8 + 1 }
  | 9 => { b with p9 := b.p9 + 1 }
  | 10 => { b with p10 := b.p10 + 1 }
  | _ => { b with p11 := b.p11 + 1 }

def flip (b : Board12) : Board12 :=
  ⟨b.p6, b.p7, b.p8, b.p9, b.p10, b.p11, b.p0, b.p1, b.p2, b.p3, b.p4, b.p5⟩

def toList (b : Board12) : List Nat :=
  [b.p0, b.p1, b.p2, b.p3, b.p4, b.p5, b.p6, b.p7, b.p8, b.p9, b.p10, b.p11]

def ofList : List Nat → Board12
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] =>
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem inc_totalSeeds (b : Board12) (i : Nat) :
    (b.inc i).totalSeeds = b.totalSeeds + 1 := by
  cases b
  unfold inc totalSeeds sumP0 sumP1
  split <;> simp <;> omega

theorem set_zero_totalSeeds (b : Board12) (i : Nat) (hi : i < 12) :
    (b.set i 0).totalSeeds + b.get i = b.totalSeeds := by
  cases b
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    unfold set get totalSeeds sumP0 sumP1; simp; omega
  | n + 12 => omega

end Board12

/-- Half-board rotation `flip` is an involution on `Board12`. -/
theorem flipBoard_involutive (b : Board12) : b.flip.flip = b := by
  cases b
  rfl

/-- Half-board rotation swaps player seed totals and preserves total board seeds. -/
theorem flipBoard_swaps_halves (b : Board12) :
    b.flip.sumP0 = b.sumP1 ∧ b.flip.sumP1 = b.sumP0 ∧ b.flip.totalSeeds = b.totalSeeds := by
  cases b
  simp [Board12.flip, Board12.sumP0, Board12.sumP1, Board12.totalSeeds]
  omega

/-- Advance one sowing position counterclockwise on 12 pits, skipping `origin`. -/
def nextSkipPos12 (origin pos : Nat) : Nat :=
  let cand := (pos + 1) % 12
  if cand == origin then (pos + 2) % 12 else cand

theorem nextSkipPos12_lt (origin pos : Nat) : nextSkipPos12 origin pos < 12 := by
  unfold nextSkipPos12
  simp only []
  split <;> omega

theorem nextSkipPos12_ne_origin (origin pos : Nat) :
    nextSkipPos12 origin pos ≠ origin := by
  unfold nextSkipPos12
  simp only []
  by_cases hc : ((pos + 1) % 12 == origin) = true
  · rw [ite_pos_rw hc]
    have hEq : (pos + 1) % 12 = origin := LawfulBEq.eq_of_beq hc
    omega
  · rw [ite_neg_rw hc]
    intro hEq
    exact hc (beq_iff_eq.mpr hEq)

/-- Structurally recursive skip-origin sowing loop on 12 pits, returning `(board, lastPit)`. -/
def sowLoop12 (origin pos : Nat) : Nat → Board12 → Board12 × Nat
  | 0, b => (b, pos)
  | rem + 1, b =>
    let nxt := nextSkipPos12 origin pos
    sowLoop12 origin nxt rem (b.inc nxt)

/-- Universal total-seed conservation across arbitrary 12-pit skip-origin sowing steps. -/
theorem sowLoop12_preserves_totalSeeds (origin pos rem : Nat) (b : Board12) :
    (sowLoop12 origin pos rem b).1.totalSeeds = b.totalSeeds + rem := by
  induction rem generalizing pos b with
  | zero => simp [sowLoop12]
  | succ r ih =>
    simp only [sowLoop12]
    rw [ih, Board12.inc_totalSeeds]
    omega

/-- Pre-capture Akan skip-origin sowing from `pit` (`0..11`). -/
def owareRawSow12 (b : Board12) (pit : Nat) : Board12 × Nat :=
  let seeds := b.get pit
  sowLoop12 pit pit seeds (b.set pit 0)

/-- Raw 12-pit skip-origin sowing conserves total seeds on the board. -/
theorem owareRawSow12_preserves_totalSeeds (b : Board12) (pit : Nat) (h : pit < 12) :
    (owareRawSow12 b pit).1.totalSeeds = b.totalSeeds := by
  unfold owareRawSow12
  rw [sowLoop12_preserves_totalSeeds]
  exact Board12.set_zero_totalSeeds b pit h

/-- Backward capture scan in opponent territory (`6..11`) for Player 0. -/
def captureBackwardP0 : Nat → Nat → Board12 → Nat → Board12 × Nat
  | 0, _, b, cap => (b, cap)
  | fuel + 1, cur, b, cap =>
    if 6 ≤ cur && cur < 12 then
      let v := b.get cur
      if v == 2 || v == 3 then
        captureBackwardP0 fuel (cur - 1) (b.set cur 0) (cap + v)
      else
        (b, cap)
    else
      (b, cap)

/-- Universal seed-plus-capture conservation of backward capture chains. -/
theorem captureBackwardP0_conservation (fuel cur : Nat) (b : Board12) (cap : Nat) :
    (captureBackwardP0 fuel cur b cap).1.totalSeeds +
      (captureBackwardP0 fuel cur b cap).2 = b.totalSeeds + cap := by
  induction fuel generalizing cur b cap with
  | zero => simp [captureBackwardP0]
  | succ f ih =>
    unfold captureBackwardP0
    by_cases hRange : (6 ≤ cur && cur < 12) = true
    · rw [ite_pos_rw hRange]
      simp only []
      by_cases hCap : (b.get cur == 2 || b.get cur == 3) = true
      · rw [ite_pos_rw hCap]
        rw [ih]
        have hlt : cur < 12 := by
          have h1 : (decide (6 ≤ cur) && decide (cur < 12)) = true := hRange
          cases h6 : decide (6 ≤ cur) <;> cases h12 : decide (cur < 12)
          · simp [h6, h12] at h1
          · simp [h6, h12] at h1
          · simp [h6, h12] at h1
          · exact of_decide_eq_true h12
        have hSet := Board12.set_zero_totalSeeds b cur hlt
        omega
      · rw [ite_neg_rw hCap]
    · rw [ite_neg_rw hRange]

/-- Exact Akan Oware move for Player 0 from `pit` (`0..5`), enforcing skip-origin
    sowing, `2/3` backward capture in `6..11`, and Grand Slam forfeiture. -/
def owareSowP0 (b : Board12) (pit : Nat) : Board12 × Nat :=
  let (bRaw, lastPos) := owareRawSow12 b pit
  let (bCap, cap) := captureBackwardP0 6 lastPos bRaw 0
  if cap > 0 && bCap.sumP1 == 0 then
    (bRaw, 0)
  else
    (bCap, cap)

/-- Universal total-seed + capture conservation for Akan Oware moves (`pit < 6`). -/
theorem owareSowP0_conservation (b : Board12) (pit : Nat) (h : pit < 6) :
    (owareSowP0 b pit).1.totalSeeds + (owareSowP0 b pit).2 = b.totalSeeds := by
  unfold owareSowP0
  have hRaw : (owareRawSow12 b pit).1.totalSeeds = b.totalSeeds :=
    owareRawSow12_preserves_totalSeeds b pit (by omega)
  have hCap := captureBackwardP0_conservation 6 (owareRawSow12 b pit).2 (owareRawSow12 b pit).1 0
  rcases hR : owareRawSow12 b pit with ⟨bRaw, lastPos⟩
  simp only [hR] at hRaw hCap ⊢
  rcases hC : captureBackwardP0 6 lastPos bRaw 0 with ⟨bCap, cap⟩
  simp only [hC] at hCap ⊢
  by_cases hGS : (decide (cap > 0) && (bCap.sumP1 == 0)) = true
  · rw [ite_pos_rw hGS]
    simp only []
    omega
  · rw [ite_neg_rw hGS]
    simp only []
    omega

/-- Universal Akan Grand Slam opponent-survival law: any move with positive capture
    strictly leaves at least one seed on the opponent's side. -/
theorem owareSowP0_grand_slam_opponent_survives (b : Board12) (pit : Nat)
    (hCap : (owareSowP0 b pit).2 > 0) :
    (owareSowP0 b pit).1.sumP1 > 0 := by
  unfold owareSowP0 at hCap ⊢
  rcases hR : owareRawSow12 b pit with ⟨bRaw, lastPos⟩
  simp only [hR] at hCap ⊢
  rcases hC : captureBackwardP0 6 lastPos bRaw 0 with ⟨bCap, cap⟩
  simp only [hC] at hCap ⊢
  by_cases hZero : bCap.sumP1 = 0
  · have hCond : (decide (cap > 0) && (bCap.sumP1 == 0)) = true := by
      by_cases hc : cap > 0
      · simp [hc, hZero]
      · simp [hc] at hCap
    rw [ite_pos_rw hCond] at hCap
    simp only [] at hCap
    omega
  · have hNotCond : ¬ ((decide (cap > 0) && (bCap.sumP1 == 0)) = true) := by
      have hBeq : (bCap.sumP1 == 0) = false := beq_false_of_ne hZero
      simp [hBeq]
    rw [ite_neg_rw hNotCond]
    simp only []
    omega

/-- 12-pit Akan Oware sowing also fails to commute on `(1, 1, 0^10)`. -/
theorem owareSow12_non_abelian_commutator :
    let s0 : Board12 := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    (owareSowP0 (owareSowP0 s0 0).1 1).1 ≠ (owareSowP0 (owareSowP0 s0 1).1 0).1 := by
  decide

/-- Board with `s` seeds at `pit` (`0..5`) and `oppLast` seeds at pit `11` (`0` elsewhere). -/
def krooTestBoard (pit s oppLast : Nat) : Board12 :=
  (Board12.set ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, oppLast⟩ pit s)

/-- Predicate testing whether raw sowing sweeps all 6 opponent pits into `{2, 3}` ending at `11`. -/
def isRawKrooSweep (b : Board12) (pit : Nat) : Bool :=
  let (bb, lastPos) := owareRawSow12 b pit
  lastPos == 11 &&
    [6, 7, 8, 9, 10, 11].all (fun j => let v := bb.get j; v == 2 || v == 3)

/-- Search smallest seed count `s` in `cur .. cur + fuel - 1` achieving a raw 6-pit *Kroo* sweep. -/
def minRawKrooSeedsAux (pit : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, cur =>
    if isRawKrooSweep (krooTestBoard pit cur 1) pit then some cur
    else minRawKrooSeedsAux pit fuel (cur + 1)

def minRawKrooSeeds (pit : Nat) : Option Nat :=
  minRawKrooSeedsAux pit 40 1

/-- Akan *Kroo* `22 - pit` two-lap structure: across `pit = 0..5`, the minimum seed count
    sweeping `(0, 0, 0, 0, 0, 1)` into `[2, 2, 2, 2, 2, 3]` ending on pit `11` is `22 - pit`. -/
theorem oware_kroo_min_seeds_22_sub_pit :
    ([0, 1, 2, 3, 4, 5].map minRawKrooSeeds) =
      [some 22, some 21, some 20, some 19, some 18, some 17] := by
  decide

/-- Under Akan Grand Slam forfeiture, sowing `22 - pit` seeds against `(0^5, 1)`
    forfeits all 13 opponent seeds (`cap = 0`, opponent retains `[2, 2, 2, 2, 2, 3]`). -/
theorem oware_kroo_grand_slam_forfeiture_all_pits :
    ([0, 1, 2, 3, 4, 5].all (fun pit =>
      let (nb, cap) := owareSowP0 (krooTestBoard pit (22 - pit) 1) pit
      cap == 0 && nb.sumP1 == 13 &&
        [nb.p6, nb.p7, nb.p8, nb.p9, nb.p10, nb.p11] == [2, 2, 2, 2, 2, 3])) = true := by
  decide

/-- Near-slam legal capture contrast: sowing `21 - pit` seeds against `(0^5, 3)` at pit `11`
    lands on pit `10` (depositing `+1` at pit `11` to reach `4` and `+2` across pits `6..10`)
    and legally captures `10` seeds while leaving `4` seeds at pit `11`. -/
theorem oware_kroo_near_slam_legal_ten_capture :
    ([0, 1, 2, 3, 4, 5].all (fun pit =>
      let (nb, cap) := owareSowP0 (krooTestBoard pit (21 - pit) 3) pit
      cap == 10 && nb.sumP1 == 4 &&
        [nb.p6, nb.p7, nb.p8, nb.p9, nb.p10, nb.p11] == [0, 0, 0, 0, 0, 4])) = true := by
  decide

-- ============================================================================
-- Section 3: Legal Moves, Universal Zermelo-Bellman Uniqueness & S=1,2,3 Endgames
-- ============================================================================

/-- Candidate non-empty pit moves `(pit, nextBoard, captured)` for Player 0. -/
def owareRawMovesP0 (b : Board12) : List (Nat × Board12 × Nat) :=
  ([0, 1, 2, 3, 4, 5].filter (fun p => b.get p > 0)).map (fun p =>
    let (nb, cap) := owareSowP0 b p
    (p, nb, cap))

/-- Exact Akan Oware legal moves for Player 0, enforcing mandatory feeding (anti-starvation)
    whenever Player 1 currently holds `0` seeds. -/
def owareLegalMovesP0 (b : Board12) : List (Nat × Board12 × Nat) :=
  let raw := owareRawMovesP0 b
  if b.sumP1 == 0 then
    raw.filter (fun (_, nb, _) => nb.sumP1 > 0)
  else
    raw

/-- Three-valued retrograde outcome from the current mover's perspective. -/
inductive GameVal where
  | win : GameVal
  | loss : GameVal
  | draw : GameVal
  deriving DecidableEq, Repr

/-- Abstract Zermelo-Bellman retrograde certificate validity on a finite game graph
    `(termWin, termLoss, succ)` where non-terminal nodes satisfy `termWin s = false`,
    `termLoss s = false`, and `succ s ≠ []`. -/
structure ValidRetrogradeCert {α : Type}
    (termWin termLoss : α → Bool) (succ : α → List α)
    (out : α → GameVal) (rk : α → Nat) : Prop where
  disjoint_term : ∀ s, ¬ (termWin s = true ∧ termLoss s = true)
  nonterm_nonempty : ∀ s, termWin s = false → termLoss s = false → succ s ≠ []
  termWin_val : ∀ s, termWin s = true → out s = GameVal.win
  termLoss_val : ∀ s, termLoss s = true → out s = GameVal.loss
  win_cond : ∀ s, out s = GameVal.win →
    termWin s = true ∨
      (termWin s = false ∧ termLoss s = false ∧
        ∃ s', s' ∈ succ s ∧ out s' = GameVal.loss ∧ rk s' < rk s)
  loss_cond : ∀ s, out s = GameVal.loss →
    termLoss s = true ∨
      (termWin s = false ∧ termLoss s = false ∧
        ∀ s', s' ∈ succ s → out s' = GameVal.win ∧ rk s' < rk s)
  draw_cond : ∀ s, out s = GameVal.draw →
    termWin s = false ∧ termLoss s = false ∧
      (∀ s', s' ∈ succ s → out s' ≠ GameVal.loss) ∧
      (∃ s', s' ∈ succ s ∧ out s' = GameVal.draw)

/-- Bounded-rank inductive transfer lemma: every certified `win` or `loss` value in one
    Zermelo-Bellman certificate forces the identical value in any other valid certificate. -/
theorem retrograde_win_loss_transfer {α : Type}
    {termWin termLoss : α → Bool} {succ : α → List α}
    {out1 out2 : α → GameVal} {rk1 rk2 : α → Nat}
    (h1 : ValidRetrogradeCert termWin termLoss succ out1 rk1)
    (h2 : ValidRetrogradeCert termWin termLoss succ out2 rk2) :
    ∀ bound s, rk1 s ≤ bound →
      (out1 s = GameVal.win → out2 s = GameVal.win) ∧
      (out1 s = GameVal.loss → out2 s = GameVal.loss) := by
  intro bound
  induction bound with
  | zero =>
    intro s hRk
    constructor
    · intro hW
      rcases h1.win_cond s hW with hTW | ⟨_, _, s', _, _, hLt⟩
      · exact h2.termWin_val s hTW
      · omega
    · intro hL
      rcases h1.loss_cond s hL with hTL | ⟨hNW, hNL, hAll⟩
      · exact h2.termLoss_val s hTL
      · have hNE := h1.nonterm_nonempty s hNW hNL
        match hSucc : succ s with
        | [] => exact False.elim (hNE hSucc)
        | s' :: rest =>
          have hMem : s' ∈ succ s := by simp [hSucc]
          have hLt := (hAll s' hMem).2
          omega
  | succ b ih =>
    intro s hRk
    by_cases hLe : rk1 s ≤ b
    · exact ih s hLe
    · have hEqRk : rk1 s = b + 1 := by omega
      constructor
      · intro hW
        rcases h1.win_cond s hW with hTW | ⟨hNW, hNL, s', hMem, hL', hLt⟩
        · exact h2.termWin_val s hTW
        · have hOut2L : out2 s' = GameVal.loss := (ih s' (by omega)).2 hL'
          cases hO2 : out2 s with
          | win => rfl
          | loss =>
            rcases h2.loss_cond s hO2 with hTL | ⟨_, _, hAll2⟩
            · simp [hNL] at hTL
            · have hW2 := (hAll2 s' hMem).1
              rw [hOut2L] at hW2
              cases hW2
          | draw =>
            have hNoL := (h2.draw_cond s hO2).2.2.1 s' hMem
            exact False.elim (hNoL hOut2L)
      · intro hL
        rcases h1.loss_cond s hL with hTL | ⟨hNW, hNL, hAll⟩
        · exact h2.termLoss_val s hTL
        · cases hO2 : out2 s with
          | loss => rfl
          | win =>
            rcases h2.win_cond s hO2 with hTW | ⟨_, _, s', hMem, hL2, _⟩
            · simp [hNW] at hTW
            · have ⟨hW1, hLt1⟩ := hAll s' hMem
              have hW2 : out2 s' = GameVal.win := (ih s' (by omega)).1 hW1
              rw [hW2] at hL2
              cases hL2
          | draw =>
            rcases (h2.draw_cond s hO2).2.2.2 with ⟨s', hMem, hD2⟩
            have ⟨hW1, hLt1⟩ := hAll s' hMem
            have hW2 : out2 s' = GameVal.win := (ih s' (by omega)).1 hW1
            rw [hW2] at hD2
            cases hD2

/-- Universal Zermelo-Bellman Retrograde Uniqueness Theorem: any two valid retrograde
    certificates on the same game graph assign identical outcomes (`win`/`loss`/`draw`)
    to every state. -/
theorem retrograde_cert_unique {α : Type}
    {termWin termLoss : α → Bool} {succ : α → List α}
    {out1 out2 : α → GameVal} {rk1 rk2 : α → Nat}
    (h1 : ValidRetrogradeCert termWin termLoss succ out1 rk1)
    (h2 : ValidRetrogradeCert termWin termLoss succ out2 rk2)
    (s : α) : out1 s = out2 s := by
  have h12 := retrograde_win_loss_transfer h1 h2 (rk1 s) s (Nat.le_refl _)
  have h21 := retrograde_win_loss_transfer h2 h1 (rk2 s) s (Nat.le_refl _)
  cases hO1 : out1 s with
  | win => exact (h12.1 hO1).symm
  | loss => exact (h12.2 hO1).symm
  | draw =>
    cases hO2 : out2 s with
    | draw => rfl
    | win =>
      have hW1 := h21.1 hO2
      rw [hO1] at hW1
      cases hW1
    | loss =>
      have hL1 := h21.2 hO2
      rw [hO1] at hL1
      cases hL1

/-- Predicate asserting the existence of an `n`-step legal trajectory in `succ` along which
    every visited state satisfies `P`. -/
def HasTrajectory {α : Type} (succ : α → List α) (P : α → Prop) : Nat → α → Prop
  | 0, s => P s
  | n + 1, s => P s ∧ ∃ s', s' ∈ succ s ∧ HasTrajectory succ P n s'

/-- Universal Infinite-Draw Trajectory Theorem: from any certified `draw` state, for every
    horizon `n : Nat`, there exists a legal `n`-step continuation in `succ` remaining
    entirely inside non-terminal `draw` states. -/
theorem retrograde_draw_infinite_orbit {α : Type}
    {termWin termLoss : α → Bool} {succ : α → List α}
    {out : α → GameVal} {rk : α → Nat}
    (hCert : ValidRetrogradeCert termWin termLoss succ out rk) :
    ∀ (n : Nat) (s : α), out s = GameVal.draw →
      HasTrajectory succ
        (fun x => out x = GameVal.draw ∧ termWin x = false ∧ termLoss x = false) n s := by
  intro n
  induction n with
  | zero =>
    intro s hD
    have ⟨hNW, hNL, _, _⟩ := hCert.draw_cond s hD
    exact ⟨hD, hNW, hNL⟩
  | succ m ih =>
    intro s hD
    have ⟨hNW, hNL, _, hEx⟩ := hCert.draw_cond s hD
    rcases hEx with ⟨s', hMem, hD'⟩
    exact ⟨⟨hD, hNW, hNL⟩, s', hMem, ih s' hD'⟩

-- ----------------------------------------------------------------------------
-- Pure-Init Combinatorial Indexing & Binary Lookup Trie for Endgame Databases
-- ----------------------------------------------------------------------------

/-- Closed-interval integer range `[lo, hi]` as a list. -/
def rangeList (lo hi : Nat) : List Nat :=
  if lo > hi then []
  else
    let rec loop (cur rem : Nat) : List Nat :=
      match rem with
      | 0 => [cur]
      | r + 1 => cur :: loop (cur + 1) r
    loop lo (hi - lo)

/-- Pure recursive binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_pascal (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) :=
  rfl

/-- Multiplicative `O(k)` exact binomial evaluator for large parameters (e.g. `S = 48`). -/
def binomFast (n k : Nat) : Nat :=
  if k > n then 0
  else if k == 0 then 1
  else
    (rangeList 0 (k - 1)).foldl (fun acc i => (acc * (n - i)) / (i + 1)) 1

/-- Generate all weak compositions of `total` into `pits` parts in lexicographic order
    via pure structural recursion on `pits`. -/
def compositions : Nat → Nat → List (List Nat)
  | total, 0 => if total == 0 then [[]] else []
  | total, 1 => [[total]]
  | total, pits + 2 =>
    (rangeList 0 total).foldr (fun v acc =>
      ((compositions (total - v) (pits + 1)).map (fun rest => v :: rest)) ++ acc) []

/-- All 12-pit `Board12` configurations with total seed sum `S`. -/
def statesS (S : Nat) : List Board12 :=
  (compositions S 12).map Board12.ofList

/-- Allocation-free `O(1)` exact stars-and-bars binomial `C(d + remPits, remPits) = C(d + remPits, d)`
    for small seed counts `d <= 4`, falling back to `binomFast` for `d >= 5`. -/
def binomStarsBars (remPits : Nat) : Nat → Nat
  | 0 => 1
  | 1 => remPits + 1
  | 2 => ((remPits + 1) * (remPits + 2)) / 2
  | 3 => ((remPits + 1) * (remPits + 2) * (remPits + 3)) / 6
  | 4 => ((remPits + 1) * (remPits + 2) * (remPits + 3) * (remPits + 4)) / 24
  | d => binomFast (d + remPits) d

/-- Romein-Bal combinatorial stars-and-bars rank of a pit vector `vec` in `[0, C(S+k-1, k-1))`,
    evaluating `C((remS - v) + remPits, remPits)` in `O(1)` per seed increment. -/
def romeinBalRankAux : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | _, _, [_] => 0
  | remS, remPits + 1, x :: rest =>
    let rec sumPrefix : Nat → Nat → Nat
      | 0, _ => 0
      | c + 1, v =>
        binomStarsBars remPits (remS - v) + sumPrefix c (v + 1)
    sumPrefix x 0 + romeinBalRankAux (remS - x) remPits rest
  | _, 0, _ :: _ :: _ => 0

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def romeinBalRank (vec : List Nat) : Nat :=
  romeinBalRankAux (listSum vec) (vec.length - 1) vec

def romeinBalRank12 (b : Board12) : Nat :=
  romeinBalRank b.toList

/-- Bounded-depth binary trie `PTree` for `O(log N)` pure-kernel lookup without `Array`. -/
inductive PTree (α : Type) where
  | empty : PTree α
  | node : Option α → PTree α → PTree α → PTree α
  deriving Repr

def PTree.lookup {α : Type} : Nat → PTree α → Nat → Option α
  | _, PTree.empty, _ => none
  | 0, PTree.node val _ _, _ => val
  | d + 1, PTree.node val l r, idx =>
    if idx == 0 then val
    else if idx % 2 == 0 then PTree.lookup d l (idx / 2)
    else PTree.lookup d r (idx / 2)

def PTree.insert {α : Type} : Nat → PTree α → Nat → α → PTree α
  | 0, PTree.empty, _, v => PTree.node (some v) PTree.empty PTree.empty
  | 0, PTree.node _ l r, _, v => PTree.node (some v) l r
  | d + 1, PTree.empty, idx, v =>
    if idx == 0 then PTree.node (some v) PTree.empty PTree.empty
    else if idx % 2 == 0 then
      PTree.node none (PTree.insert d PTree.empty (idx / 2) v) PTree.empty
    else
      PTree.node none PTree.empty (PTree.insert d PTree.empty (idx / 2) v)
  | d + 1, PTree.node val l r, idx, v =>
    if idx == 0 then PTree.node (some v) l r
    else if idx % 2 == 0 then
      PTree.node val (PTree.insert d l (idx / 2) v) r
    else
      PTree.node val l (PTree.insert d r (idx / 2) v)

/-- Akan Oware endgame terminal-loss predicate (`S in {1, 2, 3}`): P0 holds 0 seeds. -/
def owareTermLoss (b : Board12) : Bool :=
  b.sumP0 == 0

/-- Akan Oware endgame terminal-win predicate (`S in {1, 2, 3}`): P0 holds seeds, and either
    P1 has 0 seeds with no feeding move, or P0 can capture `>= 2` seeds immediately. -/
def owareTermWin (b : Board12) : Bool :=
  if b.sumP0 == 0 then false
  else
    let mvs := owareLegalMovesP0 b
    mvs.isEmpty || mvs.any (fun (_, _, cap) => cap > 0)

/-- Non-capturing successor states (canonicalized to next mover via `flip`) for `b`. -/
def owareSuccStates (b : Board12) : List Board12 :=
  (owareLegalMovesP0 b).foldr
    (fun (_, nb, cap) acc => if cap == 0 then nb.flip :: acc else acc) []

/-- Pre-indexed graph node for fast retrograde certificate construction. -/
inductive IndexedNode where
  | termWin : IndexedNode
  | termLoss : IndexedNode
  | nonTerm : List Nat → IndexedNode
  deriving Repr

def buildIndexedGraph (states : List Board12) : List (Nat × IndexedNode) :=
  let rec loop : Nat → List Board12 → List (Nat × IndexedNode)
    | _, [] => []
    | idx, b :: rest =>
      let node :=
        if owareTermLoss b then IndexedNode.termLoss
        else if owareTermWin b then IndexedNode.termWin
        else IndexedNode.nonTerm ((owareSuccStates b).map romeinBalRank12)
      (idx, node) :: loop (idx + 1) rest
  loop 0 states

def initCertTree : List (Nat × IndexedNode) → PTree (GameVal × Nat)
  | [] => PTree.empty
  | (idx, IndexedNode.termWin) :: rest =>
    PTree.insert 10 (initCertTree rest) idx (GameVal.win, 0)
  | (idx, IndexedNode.termLoss) :: rest =>
    PTree.insert 10 (initCertTree rest) idx (GameVal.loss, 0)
  | (_, IndexedNode.nonTerm _) :: rest =>
    initCertTree rest

def minLossRank : PTree (GameVal × Nat) → List Nat → Option Nat
  | _, [] => none
  | tree, sIdx :: rest =>
    let tailMin := minLossRank tree rest
    match PTree.lookup 10 tree sIdx with
    | some (GameVal.loss, r) =>
      match tailMin with
      | none => some r
      | some mr => some (if r < mr then r else mr)
    | _ => tailMin

def maxAllWinRank : PTree (GameVal × Nat) → List Nat → Option Nat
  | _, [] => some 0
  | tree, sIdx :: rest =>
    match PTree.lookup 10 tree sIdx, maxAllWinRank tree rest with
    | some (GameVal.win, r), some mr => some (if r > mr then r else mr)
    | _, _ => none

def retrogradePass (graph : List (Nat × IndexedNode))
    (tree : PTree (GameVal × Nat)) : PTree (GameVal × Nat) :=
  graph.foldl (fun acc (idx, node) =>
    match PTree.lookup 10 acc idx, node with
    | none, IndexedNode.nonTerm succs =>
      match minLossRank acc succs with
      | some r => PTree.insert 10 acc idx (GameVal.win, r + 1)
      | none =>
        match maxAllWinRank acc succs with
        | some r => PTree.insert 10 acc idx (GameVal.loss, r + 1)
        | none => acc
    | _, _ => acc) tree

def runRetrogradePasses : Nat → List (Nat × IndexedNode) → PTree (GameVal × Nat) →
    PTree (GameVal × Nat)
  | 0, _, tree => tree
  | p + 1, graph, tree => runRetrogradePasses p graph (retrogradePass graph tree)

def solveEndgameTree (S passes : Nat) : PTree (GameVal × Nat) :=
  let graph := buildIndexedGraph (statesS S)
  runRetrogradePasses passes graph (initCertTree graph)

def lookupCert (tree : PTree (GameVal × Nat)) (b : Board12) : GameVal × Nat :=
  match PTree.lookup 10 tree (romeinBalRank12 b) with
  | some pr => pr
  | none => (GameVal.draw, 0)

/-- Executable boolean verifier checking every Zermelo-Bellman optimality condition
    directly on all `Board12` states in `states` (including successor invariance). -/
def checkRetrogradeCertOnList (states : List Board12)
    (tree : PTree (GameVal × Nat)) : Bool :=
  states.all (fun b =>
    let tw := owareTermWin b
    let tl := owareTermLoss b
    let succs := owareSuccStates b
    let (out, rk) := lookupCert tree b
    !(tw && tl) &&
    (if !tw && !tl then !succs.isEmpty && succs.all (fun nb => nb.totalSeeds == b.totalSeeds)
     else true) &&
    (if tw then out == GameVal.win else true) &&
    (if tl then out == GameVal.loss else true) &&
    match out with
    | GameVal.win =>
      tw || (!tw && !tl && succs.any (fun s' =>
        let (o', r') := lookupCert tree s'
        o' == GameVal.loss && r' < rk))
    | GameVal.loss =>
      tl || (!tw && !tl && succs.all (fun s' =>
        let (o', r') := lookupCert tree s'
        o' == GameVal.win && r' < rk))
    | GameVal.draw =>
      !tw && !tl &&
        succs.all (fun s' => (lookupCert tree s').1 != GameVal.loss) &&
        succs.any (fun s' => (lookupCert tree s').1 == GameVal.draw))

/-- Tally `(wins, losses, draws)` over a state list under `tree`. -/
def tallyEndgame (states : List Board12) (tree : PTree (GameVal × Nat)) :
    Nat × Nat × Nat :=
  states.foldl (fun (w, l, d) b =>
    match (lookupCert tree b).1 with
    | GameVal.win => (w + 1, l, d)
    | GameVal.loss => (w, l + 1, d)
    | GameVal.draw => (w, l, d + 1)) (0, 0, 0)

/-- Exact normal-form `PTree` Zermelo-Bellman certificates for `S = 1, 2, 3`
    (`none` defaults to `(GameVal.draw, 0)`), avoiding repeated WHNF delta-recomputation. -/
def certTreeS1 : PTree (GameVal × Nat) :=
  (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))))

def certTreeS2 : PTree (GameVal × Nat) :=
  (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 1)) PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) PTree.empty) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.loss, 3)) PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)))))))

def certTreeS3 : PTree (GameVal × Nat) :=
  (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 20)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.loss, 15)) PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 22)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 18)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 27)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.win, 14)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 10)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 10)) PTree.empty PTree.empty)) PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.win, 14)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 16)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.loss, 3)) PTree.empty (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) PTree.empty)) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 1)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 21)) PTree.empty PTree.empty)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 25)) PTree.empty PTree.empty))))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.loss, 13)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 10)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 20)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 18)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 15)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 12)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.win, 28)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) PTree.empty (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 26)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 12)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 24)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 21)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 16)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 21)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 19)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 1)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 17)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 15)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 13)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 27)) PTree.empty PTree.empty)))))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 27)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 12)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty (PTree.node (some (GameVal.win, 14)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 26)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 22)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 17)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 10)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 13)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 16)) PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 27)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 21)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 22)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty (PTree.node (some (GameVal.win, 24)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.win, 18)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty (PTree.node (some (GameVal.loss, 21)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 13)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 25)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 26)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.loss, 5)) PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 19)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 19)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 20)) PTree.empty (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty))))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 15)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 24)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 14)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 2)) PTree.empty PTree.empty)) PTree.empty)) (PTree.node (some (GameVal.loss, 0)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 22)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 5)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 12)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty))) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) PTree.empty) (PTree.node (some (GameVal.win, 20)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 17)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 0)) PTree.empty (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 22)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 4)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 19)) PTree.empty PTree.empty)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 25)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) PTree.empty (PTree.node (some (GameVal.loss, 11)) PTree.empty PTree.empty))))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 17)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 1)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 10)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 27)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 0)) PTree.empty (PTree.node (some (GameVal.loss, 5)) PTree.empty (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)))) (PTree.node (some (GameVal.loss, 0)) (PTree.node none (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 6)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 7)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 3)) (PTree.node none PTree.empty (PTree.node (some (GameVal.win, 0)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.win, 8)) PTree.empty PTree.empty))) (PTree.node (some (GameVal.loss, 1)) (PTree.node none (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 27)) PTree.empty PTree.empty)) (PTree.node (some (GameVal.loss, 9)) PTree.empty PTree.empty)) (PTree.node none PTree.empty (PTree.node (some (GameVal.loss, 23)) PTree.empty PTree.empty)))))))))

/-- Direct 2-pass retrograde solver on `S = 1` produces identical `(GameVal, rank)` pairs
    to `certTreeS1` across all 12 states. -/
theorem oware_S1_solver_matches_certTree :
    ((statesS 1).all (fun b =>
      lookupCert (solveEndgameTree 1 2) b == lookupCert certTreeS1 b)) = true := by
  decide

/-- `S = 1` 12-pit state count (`C(12, 11) = 12`). -/
theorem oware_endgame_S1_state_count : (statesS 1).length = 12 := by
  decide

/-- `S = 1` Zermelo-Bellman retrograde certificate is valid across all 12 states and
    partitions them into `5` P0-wins, `7` P0-losses, and `0` draws. -/
theorem oware_endgame_S1_certified_partition :
    checkRetrogradeCertOnList (statesS 1) certTreeS1 = true ∧
      tallyEndgame (statesS 1) certTreeS1 = (5, 7, 0) := by
  decide

/-- Single-seed board helper placing `1` seed at `pit` (`0..11`). -/
def singleSeedBoard12 (pit : Nat) : Board12 :=
  Board12.set ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ pit 1

/-- Pit-`5` mandatory-feeding anti-starvation inversion at `S = 1`: single seeds in
    pits `0..4` win for P0 (no feeding move exists), whereas pit `5` is forced to feed
    pit `6` and loses (`Loss`), alongside all 6 P1-side states `6..11`. -/
theorem oware_S1_pit5_mandatory_feed_inversion :
    ([0, 1, 2, 3, 4].all (fun p =>
      (lookupCert certTreeS1 (singleSeedBoard12 p)).1 == GameVal.win &&
      (owareLegalMovesP0 (singleSeedBoard12 p)).isEmpty)) = true ∧
    (lookupCert certTreeS1 (singleSeedBoard12 5)).1 = GameVal.loss ∧
    (owareLegalMovesP0 (singleSeedBoard12 5)).length = 1 ∧
    ([6, 7, 8, 9, 10, 11].all (fun p =>
      (lookupCert certTreeS1 (singleSeedBoard12 p)).1 == GameVal.loss)) = true := by
  decide

/-- `S = 2` 12-pit state count (`C(13, 11) = 78`). -/
theorem oware_endgame_S2_state_count : (statesS 2).length = 78 := by
  decide

/-- `S = 2` Zermelo-Bellman retrograde certificate is valid across all 78 states and
    partitions them into `24` P0-wins, `41` P0-losses, and `13` infinite-loop draws. -/
theorem oware_endgame_S2_certified_partition :
    checkRetrogradeCertOnList (statesS 2) certTreeS2 = true ∧
      tallyEndgame (statesS 2) certTreeS2 = (24, 41, 13) := by
  decide

/-- Two-seed board helper placing `+1` at `i` and `+1` at `j`. -/
def twoSeedBoard12 (i j : Nat) : Board12 :=
  let b0 : Board12 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  (b0.inc i).inc j

def drawStatesS2 : List Board12 :=
  (statesS 2).filter (fun b => (lookupCert certTreeS2 b).1 == GameVal.draw)

/-- Exact structural decomposition of the `13` `S = 2` infinite-loop draws into `11`
    1-vs-1 chase states (`j - i in {6, 7}`) and `2` 2-vs-0 mandatory-feed bridge states
    `(1, 5)` and `(0, 5)` (in lexicographic order `[0,1,0,0,0,1,0^6]` before `[1,0,0,0,0,1,0^6]`). -/
theorem oware_S2_draw_decomposition_11_plus_2 :
    drawStatesS2.length = 13 ∧
    (drawStatesS2.filter (fun b => b.sumP0 == 1 && b.sumP1 == 1)).length = 11 ∧
    (drawStatesS2.filter (fun b => b.sumP0 == 2 && b.sumP1 == 0)) =
      [twoSeedBoard12 1 5, twoSeedBoard12 0 5] := by
  decide

/-- Draw-preserving successor list on `S = 2`. -/
def drawSuccsS2 (b : Board12) : List Board12 :=
  (owareSuccStates b).filter (fun nb => (lookupCert certTreeS2 nb).1 == GameVal.draw)

/-- Trace `steps` deterministic draw transitions starting from `b`. -/
def traceDrawOrbitS2 : Nat → Board12 → List Board12
  | 0, _ => []
  | steps + 1, b =>
    match drawSuccsS2 b with
    | nxt :: _ => b :: traceDrawOrbitS2 steps nxt
    | [] => [b]

/-- Pairwise distinctness predicate on lists of `Nat`. -/
def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && allDistinctNat xs

/-- Explicit 12-state closed draw cycle at `S = 2` (`11` 1-vs-1 chase states + `(0, 5)` bridge),
    certified step-by-step via `drawSuccsS2` in `O(12)` checks without thunk duplication. -/
def s2Cycle12 : List Board12 :=
  [twoSeedBoard12 0 6,
   twoSeedBoard12 0 7,
   twoSeedBoard12 1 7,
   twoSeedBoard12 1 8,
   twoSeedBoard12 2 8,
   twoSeedBoard12 2 9,
   twoSeedBoard12 3 9,
   twoSeedBoard12 3 10,
   twoSeedBoard12 4 10,
   twoSeedBoard12 4 11,
   twoSeedBoard12 5 11,
   twoSeedBoard12 0 5]

def checkClosedCycleS2 : List Board12 → Board12 → Bool
  | [], _ => true
  | [lastB], headB =>
    match drawSuccsS2 lastB with
    | [nxt] => nxt == headB
    | _ => false
  | b1 :: b2 :: rest, headB =>
    (match drawSuccsS2 b1 with
     | [nxt] => nxt == b2
     | _ => false) && checkClosedCycleS2 (b2 :: rest) headB

/-- Exact `S = 2` `12`-cycle attractor + `1` transient entry theorem: every one of the
    `13` draw states has a unique draw-preserving move (`length = 1`), `s2Cycle12` is a
    closed `12`-cycle of `12` distinct draw states containing `(0, 5)` and `(0, 7)` (and
    excluding `(1, 5)`), and `(1, 5)` transitions in one forced step to `(0, 7)`. -/
theorem oware_S2_unique_12cycle_and_transient :
    (drawStatesS2.all (fun b => (drawSuccsS2 b).length == 1)) = true ∧
    s2Cycle12.length = 12 ∧
    allDistinctNat (s2Cycle12.map romeinBalRank12) = true ∧
    checkClosedCycleS2 s2Cycle12 (twoSeedBoard12 0 6) = true ∧
    (s2Cycle12.any (fun b => b == twoSeedBoard12 0 5)) = true ∧
    (s2Cycle12.any (fun b => b == twoSeedBoard12 1 5)) = false ∧
    drawSuccsS2 (twoSeedBoard12 1 5) = [twoSeedBoard12 0 7] ∧
    (s2Cycle12.any (fun b => b == twoSeedBoard12 0 7)) = true := by
  decide

/-- `S = 3` 12-pit state count (`C(14, 11) = 364`). -/
theorem oware_endgame_S3_state_count : (statesS 3).length = 364 := by
  decide

/-- `S = 3` Zermelo-Bellman retrograde certificate is valid across all 364 states and
    partitions them into `121` P0-wins, `179` P0-losses, and `64` infinite-loop draws. -/
theorem oware_endgame_S3_certified_partition :
    checkRetrogradeCertOnList (statesS 3) certTreeS3 = true ∧
      tallyEndgame (statesS 3) certTreeS3 = (121, 179, 64) := by
  decide

/-- All `64` infinite-loop draw states of the `S = 3` 12-pit Oware endgame form a closed
    non-terminal invariant set avoiding every `Loss` transition. -/
theorem oware_S3_draws_closed_64 :
    let draws := (statesS 3).filter (fun b => (lookupCert certTreeS3 b).1 == GameVal.draw)
    draws.length = 64 ∧
    (draws.all (fun b =>
      !owareTermWin b && !owareTermLoss b &&
      (owareSuccStates b).all (fun s' => (lookupCert certTreeS3 s').1 != GameVal.loss) &&
      (owareSuccStates b).any (fun s' => (lookupCert certTreeS3 s').1 == GameVal.draw))) = true := by
  decide

-- ============================================================================
-- Section 4: Pillar 2 - GU-5 K_{2,K} Bicycle Law, Prime-11 Puncture & C_12 SNF
-- ============================================================================

/-- Boolean XOR (`F_2` addition). -/
def xorB (a b : Bool) : Bool :=
  xor a b

/-- `F_2` coordinate sum (parity of `true` entries) of a bit vector. -/
def xorList : List Bool → Bool
  | [] => false
  | x :: xs => xor x (xorList xs)

/-- `F_2` dot product of two equal-length bit vectors. -/
def dotF2 : List Bool → List Bool → Bool
  | x :: xs, y :: ys => xor (x && y) (dotF2 xs ys)
  | _, _ => false

theorem xor_assoc_bool (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_self_bool (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor_false_left_bool (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem xor_eq_false_iff_eq (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem dotF2_append (u1 v1 u2 v2 : List Bool) (hlen : u1.length = u2.length) :
    dotF2 (u1 ++ v1) (u2 ++ v2) = xor (dotF2 u1 u2) (dotF2 v1 v2) := by
  induction u1 generalizing u2 with
  | nil =>
    cases u2 with
    | nil => simp [dotF2]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases u2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, dotF2]
      rw [ih ys (by simp at hlen; omega)]
      exact (xor_assoc_bool (x && y) (dotF2 xs ys) (dotF2 v1 v2)).symm

/-- Right-vertex degree-parity condition on `K_{2,K}`: `a_j xor b_j = 0` for all `j`. -/
def rightZeroParity : List Bool → List Bool → Bool
  | [], [] => true
  | x :: xs, y :: ys => (xor x y == false) && rightZeroParity xs ys
  | _, _ => false

theorem rightZeroParity_iff_eq (a b : List Bool) :
    rightZeroParity a b = true ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [rightZeroParity]
  | cons x xs ih =>
    cases b with
    | nil => simp [rightZeroParity]
    | cons y ys =>
      simp only [rightZeroParity, Bool.and_eq_true, beq_iff_eq, xor_eq_false_iff_eq]
      constructor
      · rintro ⟨hxy, hrest⟩
        rw [hxy, (ih ys).mp hrest]
      · intro hEq
        injection hEq with hxy hxs
        exact ⟨hxy, (ih ys).mpr hxs⟩

/-- Binary 1-cycle predicate on `K_{2,K}` (`2` left vertices `u_0, u_1` and `K` right vertices):
    all `K` right vertices and both left vertices have even incident degree. -/
def isCycleK2K (K : Nat) (a b : List Bool) : Prop :=
  a.length = K ∧ b.length = K ∧
    rightZeroParity a b = true ∧ xorList a = false ∧ xorList b = false

/-- Characterization of `C(K_{2,K})`: `(a, b)` is a binary cycle iff `b = a`, `|a| = K`,
    and `xorList a = false`. -/
theorem isCycleK2K_iff (K : Nat) (a b : List Bool) :
    isCycleK2K K a b ↔ (a.length = K ∧ b = a ∧ xorList a = false) := by
  unfold isCycleK2K
  constructor
  · rintro ⟨ha, _, hr, hxa, _⟩
    have hab : a = b := (rightZeroParity_iff_eq a b).mp hr
    exact ⟨ha, hab.symm, hxa⟩
  · rintro ⟨ha, hba, hxa⟩
    rw [hba]
    exact ⟨ha, ha, (rightZeroParity_iff_eq a a).mpr rfl, hxa, hxa⟩

/-- Binary cut predicate on `K_{2,K}` generated by vertex indicators `(u0, u1, sR)`. -/
def isCutK2K (K : Nat) (a b : List Bool) : Prop :=
  ∃ (u0 u1 : Bool) (sR : List Bool),
    sR.length = K ∧
    a = sR.map (fun r => xor u0 r) ∧
    b = sR.map (fun r => xor u1 r)

theorem map_xor_false (xs : List Bool) : xs.map (fun r => xor false r) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.map_cons, xor_false_left_bool, ih]

/-- Universal `K_{2,K}` Cycle-in-Cut Inclusion (`GU-5`): every binary cycle of `K_{2,K}` is
    simultaneously a vertex cut (`C(K_{2,K}) ⊆ C*(K_{2,K})`). -/
theorem k2k_every_cycle_is_cut (K : Nat) (a b : List Bool)
    (hCyc : isCycleK2K K a b) : isCutK2K K a b := by
  have ⟨ha, hba, _⟩ := (isCycleK2K_iff K a b).mp hCyc
  refine ⟨false, false, a, ha, ?_, ?_⟩
  · exact (map_xor_false a).symm
  · rw [hba]
    exact (map_xor_false a).symm

/-- Binary bicycle predicate `C(K_{2,K}) ∩ C*(K_{2,K})`. -/
def isBicycleK2K (K : Nat) (a b : List Bool) : Prop :=
  isCycleK2K K a b ∧ isCutK2K K a b

/-- Universal `K_{2,K}` Bicycle Equality: `C(K_{2,K}) ∩ C*(K_{2,K}) = C(K_{2,K})` for all `K`. -/
theorem k2k_bicycle_iff_cycle (K : Nat) (a b : List Bool) :
    isBicycleK2K K a b ↔ isCycleK2K K a b := by
  unfold isBicycleK2K
  exact ⟨fun h => h.1, fun h => ⟨h, k2k_every_cycle_is_cut K a b h⟩⟩

/-- Universal `K_{2,K}` Vanishing Cycle-Gram Pairing: any two binary cycles `(a1, b1)` and
    `(a2, b2)` of `K_{2,K}` are `F_2`-orthogonal (`C C^T = 0` over `F_2`). -/
theorem k2k_cycle_gram_zero (K : Nat) (a1 b1 a2 b2 : List Bool)
    (h1 : isCycleK2K K a1 b1) (h2 : isCycleK2K K a2 b2) :
    dotF2 (a1 ++ b1) (a2 ++ b2) = false := by
  have ⟨ha1, hb1, _⟩ := (isCycleK2K_iff K a1 b1).mp h1
  have ⟨ha2, hb2, _⟩ := (isCycleK2K_iff K a2 b2).mp h2
  rw [hb1, hb2]
  rw [dotF2_append a1 a1 a2 a2 (by omega)]
  exact xor_self_bool (dotF2 a1 a2)

/-- Enumeration of all `2^k` bit lists of length `k`. -/
def allBitLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    (allBitLists k).map (fun xs => false :: xs) ++
    (allBitLists k).map (fun xs => true :: xs)

theorem allBitLists_length (k : Nat) : (allBitLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp [allBitLists, ih, Nat.pow_succ]
    omega

/-- Constructive enumeration of all `2^(K - 1)` even-weight vectors in `F_2^K`, isomorphic
    via `a ↦ (a, a)` to the bicycle space `B(K_{2,K}) = C(K_{2,K}) ∩ C*(K_{2,K})`. -/
def k2kBicycleSpace : Nat → List (List Bool × List Bool)
  | 0 => [([], [])]
  | k + 1 =>
    (allBitLists k).map (fun xs =>
      let a := (xorList xs) :: xs
      (a, a))

/-- Every element generated by `k2kBicycleSpace (k + 1)` is a certified bicycle of `K_{2,k+1}`. -/
theorem k2kBicycleSpace_sound (k : Nat) (p : List Bool × List Bool)
    (hp : p ∈ k2kBicycleSpace (k + 1)) :
    isBicycleK2K (k + 1) p.1 p.2 := by
  simp only [k2kBicycleSpace, List.mem_map] at hp
  rcases hp with ⟨xs, hMem, rfl⟩
  rw [k2k_bicycle_iff_cycle, isCycleK2K_iff]
  refine ⟨?_, rfl, ?_⟩
  · have hLen : ∀ m (ys : List Bool), ys ∈ allBitLists m → ys.length = m := by
      intro m
      induction m with
      | zero =>
        intro ys hys
        simp [allBitLists] at hys
        simp [hys]
      | succ n ihn =>
        intro ys hys
        simp only [allBitLists, List.mem_append, List.mem_map] at hys
        rcases hys with ⟨zs, hzs, rfl⟩ | ⟨zs, hzs, rfl⟩
        · simp [ihn zs hzs]
        · simp [ihn zs hzs]
    simp [hLen k xs hMem]
  · simp only [xorList]
    exact xor_self_bool (xorList xs)

/-- Universal `GU-5` `K_{2,K}` Bicycle Cardinality Law: for all `K >= 1`,
    `|B(K_{2,K})| = 2^(K - 1)` (`dim_{F_2} B(K_{2,K}) = K - 1`). -/
theorem k2kBicycleSpace_card (K : Nat) (hK : K ≥ 1) :
    (k2kBicycleSpace K).length = 2 ^ (K - 1) := by
  match K with
  | 0 => omega
  | k + 1 =>
    simp [k2kBicycleSpace, allBitLists_length]

/-- Universal `GU-5` Non-LCD Law for `K_{2,K}`: for `K >= 1`, `|B(K_{2,K})| = 1` (`dim = 0`, LCD)
    if and only if `K = 1`; hence every `K_{2,K}` with `K >= 2` is non-LCD. -/
theorem k2k_lcd_iff_k_eq_one (K : Nat) (hK : K ≥ 1) :
    (k2kBicycleSpace K).length = 1 ↔ K = 1 := by
  rw [k2kBicycleSpace_card K hK]
  match K with
  | 0 => omega
  | 1 => simp
  | m + 2 =>
    constructor
    · intro hPow
      have hStep : 2 ^ (m + 2 - 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      have hPos : 2 ^ m ≥ 1 := Nat.one_le_two_pow
      omega
    · intro hEq
      omega

/-- Exact `GU-5` `K_{2,K}` bicycle cardinalities `[4, 8, 16, 32, 64]` and dimensions
    `[2, 3, 4, 5, 6]` across `K = 3..7` (`dim = 5`, `|B| = 32` at Oware/Ayo `K = 6`). -/
theorem gu5_k2k_bicycle_census_k3_to_k7 :
    ([3, 4, 5, 6, 7].map (fun K => ((k2kBicycleSpace K).length, K - 1))) =
      [(4, 2), (8, 3), (16, 4), (32, 5), (64, 6)] := by
  decide

-- ============================================================================
-- Section 5: Skip-Origin Prime-11 Puncture vs Ayo Mod-12 & C_12 Sandpile SNF
-- ============================================================================

/-- Position reached after `steps` hops of stride `2` from pit `0` on a `2K`-pit ring. -/
def strideTwoPos (K : Nat) : Nat → Nat
  | 0 => 0
  | steps + 1 => (strideTwoPos K steps + 2) % (2 * K)

theorem strideTwoPos_even_witness (K : Nat) (steps : Nat) :
    ∃ q, strideTwoPos K steps = 2 * q := by
  induction steps with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    rcases ih with ⟨q, hq⟩
    simp only [strideTwoPos, hq]
    have hDivMod : 2 * K * ((2 * q + 2) / (2 * K)) + (2 * q + 2) % (2 * K) = 2 * q + 2 :=
      Nat.div_add_mod (2 * q + 2) (2 * K)
    have hAssoc : 2 * K * ((2 * q + 2) / (2 * K)) = 2 * (K * ((2 * q + 2) / (2 * K))) := by
      rw [Nat.mul_assoc]
    rw [hAssoc] at hDivMod
    refine ⟨(q + 1) - K * ((2 * q + 2) / (2 * K)), ?_⟩
    omega

/-- Universal Even-Ring Fracture Law: on every full `2K`-pit ring (`K >= 1`), stride `2`
    is trapped in the even parity coset and never visits pit `1` in any number of steps. -/
theorem full_ring_stride_two_never_visits_one (K : Nat) (_hK : K ≥ 1) (steps : Nat) :
    strideTwoPos K steps ≠ 1 := by
  rcases strideTwoPos_even_witness K steps with ⟨q, hq⟩
  omega

/-- Count of nontrivial strides `s in {1, ..., M - 1}` coprime to `M` (Hamiltonian on `Z / MZ`). -/
def hamiltonianStrideCount (M : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, _ => 0
    | rem + 1, s =>
      (if Nat.gcd s M == 1 then 1 else 0) + loop rem (s + 1)
  if M ≤ 1 then 0 else loop (M - 1) 1

/-- Orbit of `0` under `+ stride mod M` run for `M` steps. -/
def strideOrbit (M stride : Nat) : List Nat :=
  let rec loop : Nat → Nat → List Nat
    | 0, _ => []
    | rem + 1, pos => pos :: loop rem ((pos + stride) % M)
  loop M 0

/-- Exact stride-symmetry collision across `K = 3..7` comparing full-ring Ayo (`2K`)
    against skip-origin punctured Oware (`2K - 1`) and `GU-5` `K_{2,K}` bicycle dimension `K - 1`. -/
theorem ayo_vs_oware_hamiltonian_census_k3_to_k7 :
    ([3, 4, 5, 6, 7].map (fun K =>
      (hamiltonianStrideCount (2 * K),
       hamiltonianStrideCount (2 * K - 1),
       hamiltonianStrideCount (2 * K - 1) == 2 * K - 2,
       K - 1))) =
    [(2, 4, true, 2),
     (4, 6, true, 3),
     (4, 6, false, 4),
     (4, 10, true, 5),
     (6, 12, true, 6)] := by
  decide

/-- At `K = 6` (`12`-pit board), Akan skip-origin puncturing shifts `Z / 12Z -> Z / 11Z`,
    making `10 / 10` nontrivial strides Hamiltonian (`11` distinct pits visited in one cycle). -/
theorem oware_k6_puncture_prime_11_all_hamiltonian :
    hamiltonianStrideCount 11 = 10 ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].all (fun s =>
      let orb := strideOrbit 11 s
      orb.length == 11 && allDistinctNat orb && (10 * s + s) % 11 == 0)) = true := by
  decide

/-- Distinct orbit size of stride `s` mod `M` (`|{0, s, 2s, ...} mod M|`). -/
def distinctOrbitSize (M s : Nat) : Nat :=
  let orb := strideOrbit M s
  (orb.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).length

/-- On full-ring Ayo (`M = 12`, `K = 6`), only `4` of `11` nontrivial strides (`{1, 5, 7, 11}`)
    visit all `12` pits, while `7` strides fracture into `6`-, `4`-, `3`-, and `2`-cycles;
    similarly `K = 5` skip-origin (`M = 9`) fractures at strides `3` and `6`. -/
theorem ayo_k6_mod12_and_k5_mod9_orbit_fracture :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map (distinctOrbitSize 12)) =
      [12, 6, 4, 3, 12, 2, 12, 3, 4, 6, 12] ∧
    ([1, 2, 3, 4, 5, 6, 7, 8].map (distinctOrbitSize 9)) =
      [9, 9, 3, 9, 9, 3, 9, 9] := by
  decide

-- ----------------------------------------------------------------------------
-- Kirchhoff Tridiagonal Cycle-Laplacian Determinant & C_12 Smith Normal Form
-- ----------------------------------------------------------------------------

/-- Cofactor determinant recurrence `d_m = det L'(C_{m+1})` of the `m x m` reduced
    cycle Laplacian (`2` on diagonal, `-1` on super/sub-diagonal):
    `d_0 = 1`, `d_1 = 2`, `d_{m+2} = 2 * d_{m+1} - d_m`. -/
def tridiagLaplacianDet : Nat → Int
  | 0 => 1
  | 1 => 2
  | m + 2 => 2 * tridiagLaplacianDet (m + 1) - tridiagLaplacianDet m

theorem tridiagLaplacianDet_pair (m : Nat) :
    tridiagLaplacianDet m = (m : Int) + 1 ∧
    tridiagLaplacianDet (m + 1) = (m : Int) + 2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    refine ⟨by
      have h2 := ih.2
      omega, ?_⟩
    simp only [tridiagLaplacianDet, ih.1, ih.2]
    omega

/-- Universal Kirchhoff Cycle-Laplacian Determinant Law: for every `m`, the `m x m`
    reduced Laplacian of the `(m + 1)`-cycle `C_{m+1}` has determinant `m + 1`
    (specifically `det L'(C_12) = 12` at `m = 11`). -/
theorem tridiagLaplacianDet_eq_succ (m : Nat) :
    tridiagLaplacianDet m = (m : Int) + 1 :=
  (tridiagLaplacianDet_pair m).1

/-- Explicit `11 x 11` reduced Laplacian `L'(C_12)` over `Int`. -/
def lPrimeC12 (i j : Nat) : Int :=
  if i == j then 2
  else if i + 1 == j || j + 1 == i then -1
  else 0

/-- Right unimodular basis-change matrix `Q in GL_11(Z)` for `L'(C_12)`. -/
def snfQC12 (j t : Nat) : Int :=
  if t == 10 then Int.ofNat (j + 1)
  else if t < j then -Int.ofNat (j - t)
  else 0

/-- Exact integer inverse `Q^{-1} in GL_11(Z)`. -/
def snfQInvC12 (t j : Nat) : Int :=
  if t < 10 then lPrimeC12 t j
  else if j == 0 then 1
  else 0

/-- Left unit-lower-triangular row-operation matrix `P in SL_11(Z)`. -/
def snfPC12 (i j : Nat) : Int :=
  if i == j then 1
  else if i == 10 && j < 10 then Int.ofNat (11 - j)
  else 0

/-- Exact integer inverse `P^{-1} in SL_11(Z)`. -/
def snfPInvC12 (i j : Nat) : Int :=
  if i == j then 1
  else if i == 10 && j < 10 then -Int.ofNat (11 - j)
  else 0

/-- Diagonal Smith Normal Form matrix `diag(1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12)`. -/
def snfDiagC12 (i j : Nat) : Int :=
  if i != j then 0
  else if i < 10 then 1
  else 12

def idx11 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def matMul11 (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  idx11.foldl (fun acc k => acc + A i k * B k j) 0

def matEq11 (A B : Nat → Nat → Int) : Bool :=
  idx11.all (fun i => idx11.all (fun j => A i j == B i j))

def idMat11 (i j : Nat) : Int :=
  if i == j then 1 else 0

/-- `P` and `P^{-1}` are two-sided integer inverses in `GL_11(Z)`. -/
theorem c12_sandpile_unimodular_P :
    matEq11 (matMul11 snfPC12 snfPInvC12) idMat11 = true ∧
    matEq11 (matMul11 snfPInvC12 snfPC12) idMat11 = true := by
  decide

/-- `Q` and `Q^{-1}` are two-sided integer inverses in `GL_11(Z)`. -/
theorem c12_sandpile_unimodular_Q :
    matEq11 (matMul11 snfQC12 snfQInvC12) idMat11 = true ∧
    matEq11 (matMul11 snfQInvC12 snfQC12) idMat11 = true := by
  decide

/-- Exact Smith Normal Form of `L'(C_12)` over `Z`:
    `P * L'(C_12) * Q = diag(1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12)`, certifying both
    `det L'(C_12) = 12` and cyclic abelian sandpile quotient `Z^11 / L'(C_12) Z^11 ≅ Z / 12Z`. -/
theorem c12_sandpile_smith_normal_form_12 :
    matEq11 (matMul11 snfPC12 (matMul11 lPrimeC12 snfQC12)) snfDiagC12 = true := by
  decide

-- ============================================================================
-- Section 6: Pillar 3 - Tchoukaillon Solitaire, Broline-Loeb Sieve & Romein-Bal
-- ============================================================================

/-- Inverse-sowing step at 1-indexed pit offset `k`: locates the smallest empty pit,
    places `k` seeds there, and decrements every earlier pit by `1`. -/
def tchoukaillonStepAux : Nat → List Nat → List Nat
  | k, [] => [k]
  | k, 0 :: rest => k :: rest
  | k, (x + 1) :: rest => x :: tchoukaillonStepAux (k + 1) rest

/-- One Tchoukaillon inverse-sowing step (`n -> n + 1` seeds). -/
def tchoukaillonStep (w : List Nat) : List Nat :=
  tchoukaillonStepAux 1 w

/-- Unique winning Tchoukaillon board `W(n)` for `n` total seeds. -/
def tchoukaillonBoard : Nat → List Nat
  | 0 => []
  | n + 1 => tchoukaillonStep (tchoukaillonBoard n)

theorem tchoukaillonStepAux_nonempty (k : Nat) (w : List Nat) :
    tchoukaillonStepAux k w ≠ [] := by
  cases w with
  | nil => simp [tchoukaillonStepAux]
  | cons x rest =>
    cases x <;> simp [tchoukaillonStepAux]

/-- Universal step-sum lemma: `tchoukaillonStepAux k` increases board sum by `k`. -/
theorem tchoukaillonStepAux_sum (k : Nat) (w : List Nat) :
    listSum (tchoukaillonStepAux k w) = listSum w + k := by
  induction w generalizing k with
  | nil => simp [tchoukaillonStepAux, listSum]
  | cons x rest ih =>
    cases x with
    | zero =>
      simp [tchoukaillonStepAux, listSum]
      omega
    | succ y =>
      simp only [tchoukaillonStepAux, listSum, ih (k + 1)]
      omega

/-- Universal Tchoukaillon Seed-Sum Theorem: `W(n)` contains exactly `n` seeds for all `n`. -/
theorem tchoukaillonBoard_seed_sum (n : Nat) :
    listSum (tchoukaillonBoard n) = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [tchoukaillonBoard, tchoukaillonStep, tchoukaillonStepAux_sum, ih]

/-- Structural invariant of normalized Tchoukaillon winning configurations:
    pit `k` holds at most `k` seeds and no trailing zeros occur. -/
def ValidTchoukaillonAux : Nat → List Nat → Prop
  | _, [] => True
  | k, 0 :: rest => rest ≠ [] ∧ ValidTchoukaillonAux (k + 1) rest
  | k, (x + 1) :: rest => x + 1 ≤ k ∧ ValidTchoukaillonAux (k + 1) rest

theorem tchoukaillonStepAux_preserves_valid (k : Nat) (hk : k ≥ 1) (w : List Nat)
    (hw : ValidTchoukaillonAux k w) :
    ValidTchoukaillonAux k (tchoukaillonStepAux k w) := by
  induction w generalizing k with
  | nil =>
    match k with
    | 0 => omega
    | m + 1 =>
      simp [tchoukaillonStepAux, ValidTchoukaillonAux]
  | cons x rest ih =>
    cases x with
    | zero =>
      rcases hw with ⟨_, hRest⟩
      match k with
      | 0 => omega
      | m + 1 =>
        simp [tchoukaillonStepAux, ValidTchoukaillonAux, hRest]
    | succ y =>
      rcases hw with ⟨hBound, hRest⟩
      simp only [tchoukaillonStepAux]
      have hNext := ih (k + 1) (by omega) hRest
      cases y with
      | zero =>
        exact ⟨tchoukaillonStepAux_nonempty (k + 1) rest, hNext⟩
      | succ z =>
        exact ⟨by omega, hNext⟩

/-- Every Tchoukaillon winning board `W(n)` satisfies pit-capacity bounds `W(n)[k] <= k`
    and has no trailing empty pits. -/
theorem tchoukaillonBoard_valid_bounds (n : Nat) :
    ValidTchoukaillonAux 1 (tchoukaillonBoard n) := by
  induction n with
  | zero => trivial
  | succ m ih =>
    exact tchoukaillonStepAux_preserves_valid 1 (by omega) (tchoukaillonBoard m) ih

/-- Forward Tchoukaillon solitaire move: harvests the smallest pit `k >= 1` holding `k` seeds,
    sowing `+1` into each pit `1..k-1` and `+1` into the store. -/
def tchoukaillonHarvestAux : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | k, x :: rest =>
    if x == k then
      some (if rest.isEmpty then [] else 0 :: rest)
    else
      match tchoukaillonHarvestAux (k + 1) rest with
      | none => none
      | some rest' => some ((x + 1) :: rest')

def tchoukaillonHarvest (w : List Nat) : Option (List Nat) :=
  tchoukaillonHarvestAux 1 w

theorem tchoukaillonHarvestAux_stepAux (k : Nat) (hk : k ≥ 1) (w : List Nat)
    (hw : ValidTchoukaillonAux k w) :
    tchoukaillonHarvestAux k (tchoukaillonStepAux k w) = some w := by
  induction w generalizing k with
  | nil =>
    simp [tchoukaillonStepAux, tchoukaillonHarvestAux]
  | cons x rest ih =>
    cases x with
    | zero =>
      rcases hw with ⟨hNE, _⟩
      simp only [tchoukaillonStepAux, tchoukaillonHarvestAux]
      have hEq : (k == k) = true := beq_self_eq_true k
      rw [ite_pos_rw hEq]
      cases rest with
      | nil => exact False.elim (hNE rfl)
      | cons r rs => rfl
    | succ y =>
      rcases hw with ⟨hBound, hRest⟩
      simp only [tchoukaillonStepAux, tchoukaillonHarvestAux]
      have hNe : (y == k) = false := beq_false_of_ne (by omega)
      rw [ite_neg_rw (by simp [hNe])]
      rw [ih (k + 1) (by omega) hRest]

/-- Universal Tchoukaillon Harvest-Inverse Theorem: forward harvesting from the smallest
    playable pit `W(n+1)[k] = k` inverts inverse-sowing `W(n) -> W(n+1)` for every `n`. -/
theorem tchoukaillonHarvest_step_inverse (n : Nat) :
    tchoukaillonHarvest (tchoukaillonBoard (n + 1)) = some (tchoukaillonBoard n) :=
  tchoukaillonHarvestAux_stepAux 1 (by omega) (tchoukaillonBoard n) (tchoukaillonBoard_valid_bounds n)

/-- Iterate `steps` legal Tchoukaillon solitaire harvests. -/
def runTchoukaillonHarvests : Nat → List Nat → Option (List Nat)
  | 0, w => some w
  | steps + 1, w =>
    match tchoukaillonHarvest w with
    | none => none
    | some w' => runTchoukaillonHarvests steps w'

/-- Universal Tchoukaillon Solvability Theorem: for every `n : Nat`, `tchoukaillonBoard n`
    clears completely to the empty board `[]` in `n` legal solitaire moves. -/
theorem tchoukaillonBoard_solvable_in_n_moves (n : Nat) :
    runTchoukaillonHarvests n (tchoukaillonBoard n) = some [] := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [runTchoukaillonHarvests, tchoukaillonHarvest_step_inverse, ih]

-- ----------------------------------------------------------------------------
-- Broline-Loeb Ceiling Sieve & Emergent Pi Bracket
-- ----------------------------------------------------------------------------

/-- Smallest multiple of `k` greater than or equal to `v` (for `k >= 1`). -/
def ceilMultiple (v k : Nat) : Nat :=
  ((v + k - 1) / k) * k

/-- Downward Broline-Loeb sieve loop for divisors `k = steps + 2, ..., 2`. -/
def brolineLoebDown : Nat → Nat → Nat
  | 0, v => v
  | steps + 1, v => brolineLoebDown steps (ceilMultiple v (steps + 2))

/-- Broline-Loeb sequence `b(m)`: minimal seed count requiring pit `m` in Tchoukaillon. -/
def brolineLoebSieve (m : Nat) : Nat :=
  if m ≤ 1 then m else brolineLoebDown (m - 2) m

theorem brolineLoebDown_even_of_pos (steps v : Nat) :
    (brolineLoebDown (steps + 1) v) % 2 = 0 := by
  induction steps generalizing v with
  | zero =>
    simp [brolineLoebDown, ceilMultiple]
  | succ s ih =>
    simp only [brolineLoebDown]
    exact ih (ceilMultiple v (s + 3))

/-- Universal Broline-Loeb Parity Theorem: `b(m)` is even for every `m >= 2`. -/
theorem brolineLoebSieve_even_of_ge_two (m : Nat) (hm : m ≥ 2) :
    (brolineLoebSieve m) % 2 = 0 := by
  match m with
  | 0 | 1 => omega
  | 2 => decide
  | k + 3 =>
    have hEq : brolineLoebSieve (k + 3) = brolineLoebDown (k + 1) (k + 3) := by
      unfold brolineLoebSieve
      have hNotLe : ¬ (k + 3 ≤ 1) := by omega
      rw [ite_neg_rw hNotLe]
      rfl
    rw [hEq]
    exact brolineLoebDown_even_of_pos k (k + 3)

theorem ceilMultiple_ge_self (v k : Nat) (hk : k ≥ 1) :
    v ≤ ceilMultiple v k := by
  unfold ceilMultiple
  have hDiv := Nat.div_add_mod (v + k - 1) k
  have hMod : (v + k - 1) % k < k := Nat.mod_lt (v + k - 1) (by omega)
  have hComm : k * ((v + k - 1) / k) = ((v + k - 1) / k) * k := Nat.mul_comm _ _
  omega

theorem brolineLoebDown_ge_self (steps v : Nat) :
    v ≤ brolineLoebDown steps v := by
  induction steps generalizing v with
  | zero => exact Nat.le_refl v
  | succ s ih =>
    simp only [brolineLoebDown]
    have h1 : v ≤ ceilMultiple v (s + 2) := ceilMultiple_ge_self v (s + 2) (by omega)
    have h2 : ceilMultiple v (s + 2) ≤ brolineLoebDown s (ceilMultiple v (s + 2)) :=
      ih (ceilMultiple v (s + 2))
    omega

/-- Universal Broline-Loeb Lower Bound: `m <= b(m)` for every `m`. -/
theorem brolineLoebSieve_ge_self (m : Nat) :
    m ≤ brolineLoebSieve m := by
  unfold brolineLoebSieve
  by_cases h : m ≤ 1
  · rw [ite_pos_rw h]
    exact Nat.le_refl m
  · rw [ite_neg_rw h]
    exact brolineLoebDown_ge_self (m - 2) m

/-- Exact initial Broline-Loeb values `b(1) .. b(15)`. -/
theorem brolineLoebSieve_b1_to_b15 :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map brolineLoebSieve) =
      [1, 2, 4, 6, 10, 12, 18, 22, 30, 34, 42, 48, 58, 60, 78] := by
  decide

/-- First seed count `n in 1..maxN` whose Tchoukaillon winning board `W(n)` reaches pit `m`. -/
def firstReachPitSim (maxN targetPit : Nat) : Option Nat :=
  let rec loop (cur : Nat) (w : List Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | f + 1 =>
      let w' := tchoukaillonStep w
      if w'.length == targetPit then some cur
      else if cur >= maxN then none
      else loop (cur + 1) w' f
  loop 1 [] maxN

/-- Direct inverse-sowing Tchoukaillon simulation (`n = 1..250`) matches `brolineLoebSieve m`
    identically across every pit threshold `m = 1..27` (`b(27) = 240`). -/
theorem tchoukaillon_simulation_matches_broline_loeb_m1_to_27 :
    ((rangeList 1 27).all (fun m =>
      firstReachPitSim 250 m == some (brolineLoebSieve m))) = true ∧
    brolineLoebSieve 27 = 240 := by
  decide

/-- Exact `m = 200` Broline-Loeb value `b(200) = 12732` and emergent `pi` rational bracket:
    `200^2 / b(200) = 10000 / 3183`, strictly inside both `(310/100, 320/100)` and
    `(3141/1000, 3142/1000)`. -/
theorem brolineLoeb_m200_pi_rational_bracket :
    brolineLoebSieve 200 = 12732 ∧
    Nat.gcd (200 * 200) 12732 = 4 ∧
    (200 * 200) / 4 = 10000 ∧
    12732 / 4 = 3183 ∧
    310 * 3183 < 10000 * 100 ∧
    10000 * 100 < 320 * 3183 ∧
    3141 * 3183 < 10000 * 1000 ∧
    10000 * 1000 < 3142 * 3183 := by
  decide

-- ----------------------------------------------------------------------------
-- Romein-Bal Stars-and-Bars Multinomial Rank/Unrank Bijection (S = 1..4 & S = 48)
-- ----------------------------------------------------------------------------

/-- Inverse of `romeinBalRank`: reconstructs the unique `pits`-pit composition of `remS`
    with lexicographic combinatorial rank `rk`. -/
def romeinBalUnrank : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | 1, remS, _ => [remS]
  | remPits + 2, remS, rk =>
    let rec pickPit (v curRk fuel : Nat) : Nat × Nat :=
      match fuel with
      | 0 => (remS, curRk)
      | f + 1 =>
        let blk := binomStarsBars remPits (remS - v)
        if v >= remS || curRk < blk then (v, curRk)
        else pickPit (v + 1) (curRk - blk) f
    let (chosen, nextRk) := pickPit 0 rk (remS + 1)
    chosen :: romeinBalUnrank (remPits + 1) (remS - chosen) nextRk

/-- Exact 12-pit stars-and-bars state counts `C(S + 11, 11)` for `S = 1..4`:
    `[12, 78, 364, 1365]` (`1,819` total states). -/
theorem romeinBal_counts_S1_to_S4 :
    ([1, 2, 3, 4].map (fun S => ((compositions S 12).length, binom (S + 11) 11))) =
      [(12, 12), (78, 78), (364, 364), (1365, 1365)] := by
  decide

/-- Check that `romeinBalRank` maps the `i`-th lexicographic composition in `xs` to `i`. -/
def checkRankIsSequential : Nat → List (List Nat) → Bool
  | _, [] => true
  | idx, v :: rest => (romeinBalRank v == idx) && checkRankIsSequential (idx + 1) rest

/-- Across all `1,819` 12-pit configurations of `S = 1..4`, `romeinBalRank` maps
    `compositions S 12` sequentially onto `0 .. C(S + 11, 11) - 1`. -/
theorem romeinBal_rank_matches_lex_order_S1_to_S4 :
    ([1, 2, 3, 4].all (fun S => checkRankIsSequential 0 (compositions S 12))) = true := by
  decide

/-- Direct structural list equality on `List Nat` avoiding generic `DecidableEq` proof terms. -/
def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && natListEq xs ys
  | _, _ => false

/-- Check `unrank` right-inverse (`rank (unrank r) == r` and valid 12-pit sum `S`) across
    a rank slice `[lo, lo + count - 1]` without allocating `compositions S 12`. -/
def checkUnrankSlice (S : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | r, count + 1 =>
    let u := romeinBalUnrank 12 S r
    (u.length == 12) && (listSum u == S) && (romeinBalRank u == r) &&
      checkUnrankSlice S (r + 1) count

theorem checkUnrankSlice_add (S r a b : Nat) :
    checkUnrankSlice S r (a + b) = (checkUnrankSlice S r a && checkUnrankSlice S (r + a) b) := by
  induction a generalizing r with
  | zero =>
    simp [checkUnrankSlice]
  | succ k ih =>
    simp only [Nat.succ_add, checkUnrankSlice]
    rw [ih (r + 1)]
    have hEq : r + 1 + k = r + (k + 1) := by omega
    rw [hEq]
    cases (romeinBalUnrank 12 S r).length == 12 <;>
      cases listSum (romeinBalUnrank 12 S r) == S <;>
      cases romeinBalRank (romeinBalUnrank 12 S r) == r <;> rfl

/-- Single-pass indexed two-sided bijection check over `compositions S 12` for `S = 1..3`
    plus full rank-slice verification for `S = 1..4`. -/
def checkTwoSidedRomeinBal (S : Nat) : Bool :=
  checkUnrankSlice S 0 (binomFast (S + 11) S)

theorem romeinBal_unrank_bijection_S1_to_S3 :
    ([1, 2, 3].all (fun S =>
      checkTwoSidedRomeinBal S &&
      (compositions S 12).all (fun v =>
        natListEq (romeinBalUnrank 12 S (romeinBalRank v)) v))) = true := by
  decide

theorem romeinBal_unrank_bijection_S4 :
    checkUnrankSlice 4 0 455 = true ∧
    checkUnrankSlice 4 455 455 = true ∧
    checkUnrankSlice 4 910 455 = true := by
  decide

theorem romeinBal_unrank_left_right_inverse_S1_to_S4 :
    ([1, 2, 3, 4].all checkTwoSidedRomeinBal) = true := by
  have h13 := romeinBal_unrank_bijection_S1_to_S3
  have ⟨h4a, h4b, h4c⟩ := romeinBal_unrank_bijection_S4
  have h4 : checkTwoSidedRomeinBal 4 = true := by
    change checkUnrankSlice 4 0 1365 = true
    have hSplit1 : (1365 : Nat) = 455 + 910 := rfl
    have hSplit2 : (910 : Nat) = 455 + 455 := rfl
    rw [hSplit1, checkUnrankSlice_add, h4a, hSplit2, checkUnrankSlice_add, h4b, h4c]
    rfl
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at h13 ⊢
  exact ⟨h13.1.1, h13.2.1.1, h13.2.2.1, h4⟩

/-- Exact parity between recursive `binom` and multiplicative `binomFast` across `0 <= n <= 16`. -/
theorem binomFast_matches_binom_le_16 :
    ((rangeList 0 16).all (fun n =>
      (rangeList 0 16).all (fun k => binomFast n k == binom n k))) = true := by
  decide

/-- Exact Romein-Bal stars-and-bars 12-pit count at full 48-seed Awari (`C(59, 11)`)
    and cumulative `0 <= S <= 48` 12-pit state-space size (`C(60, 12)`). -/
theorem romeinBal_awari_S48_slice_and_cumulative :
    binomFast 59 11 = 279871768995 ∧
    binomFast 60 12 = 1399358844975 := by
  decide

-- ============================================================================
-- Section 7: Master Cross-Pillar Synthesis Theorem
-- ============================================================================

/-- Grand synthesis theorem uniting:
    (1) non-abelian Akan Oware / Ayo skip-origin sowing, *Kroo* `22 - pit` structure,
        and certified `S = 1, 2, 3` 12-pit retrograde partitions (`5/7/0`, `24/41/13`
        with unique `12`-cycle + `1` transient, `121/179/64`);
    (2) collision with `GU-5` `K_{2,6}` binary bicycle degeneracy (`dim = 5`, `|B| = 32`),
        skip-origin prime-11 puncture (`10 / 10` Hamiltonian strides vs `4 / 11` mod `12`),
        and `C_12` abelian sandpile Smith Normal Form `diag(1^10, 12)`; and
    (3) Tchoukaillon inverse-sowing / forward-harvesting solvability, Broline-Loeb `m = 1..27`
        equivalence & `10000 / 3183` rational `pi` bracket, and Romein-Bal `S = 1..4` bijections. -/
theorem oware_ayo_tchoukaillon_gu5_master_closure :
    (sowRing6 (sowRing6 commWitness6 0) 1 ≠ sowRing6 (sowRing6 commWitness6 1) 0) ∧
    (([0, 1, 2, 3, 4, 5].map minRawKrooSeeds) =
      [some 22, some 21, some 20, some 19, some 18, some 17]) ∧
    (tallyEndgame (statesS 1) certTreeS1 = (5, 7, 0)) ∧
    (tallyEndgame (statesS 2) certTreeS2 = (24, 41, 13)) ∧
    (tallyEndgame (statesS 3) certTreeS3 = (121, 179, 64)) ∧
    ((k2kBicycleSpace 6).length = 32) ∧
    (hamiltonianStrideCount 12 = 4 ∧ hamiltonianStrideCount 11 = 10) ∧
    (matEq11 (matMul11 snfPC12 (matMul11 lPrimeC12 snfQC12)) snfDiagC12 = true) ∧
    ((rangeList 1 27).all (fun m =>
      firstReachPitSim 250 m == some (brolineLoebSieve m)) = true) ∧
    (brolineLoebSieve 200 = 12732) ∧
    (([1, 2, 3, 4].all checkTwoSidedRomeinBal) = true) := by
  refine ⟨sowRing6_non_abelian_commutator,
    oware_kroo_min_seeds_22_sub_pit,
    oware_endgame_S1_certified_partition.2,
    oware_endgame_S2_certified_partition.2,
    oware_endgame_S3_certified_partition.2, ?_, ?_,
    c12_sandpile_smith_normal_form_12,
    tchoukaillon_simulation_matches_broline_loeb_m1_to_27.1,
    brolineLoeb_m200_pi_rational_bracket.1,
    romeinBal_unrank_left_right_inverse_S1_to_S4⟩
  · decide
  · decide

end OwareAyoTchoukaillonGu5

