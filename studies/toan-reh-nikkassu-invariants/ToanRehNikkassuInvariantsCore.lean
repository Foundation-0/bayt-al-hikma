/-
  ToanRehNikkassuInvariantsCore.lean
  Standalone Pure-`Init` Lean 4.37.1 formalization of three cross-tradition algebraic
  and number-theoretic theorems from Toán Học (Đại Thành / Lập Thành Toán Pháp),
  Ancient Egyptian Rḥ / ꜥḥꜥ (Rhind & Moscow Mathematical Papyri), and Mesopotamian
  Nikkassu (Plimpton 322 & BM 85194 / VAT 8521):

  Pillar A — Plimpton-322 `S_5` Unit-Circle Complete Finiteness Across All of `Nat^2`:
    Across all infinitely many coprime `5`-smooth pairs `(p, q)` with `p > q >= 1`
    (`S_5 = {2^a * 3^b * 5^c}`), the Pythagorean hypotenuse norm `p^2 + q^2` is
    `5`-smooth if and only if `(p, q) ∈ {(2, 1), (3, 1), (4, 3)}`, capping direct
    reciprocal-pair reach into `S^1(Z[1/60])` at step `k = 2`.

  Pillar B — Rhind Papyrus `M_{<=4}(2/p) = 6p` Universal Prime Barrier & 9-Prime Exception Set:
    (1) Universal 4-term `6p` upper bound `(p, 2p, 3p, 6p)` for all `p >= 1`;
    (2) Across ALL odd primes `p` in `Nat`, `2/p` admits a `<= 4`-term distinct
        unit-fraction split with maximum denominator `< 6p` if and only if
        `p ∈ {3, 5, 7, 11, 13, 17, 29, 31, 73}` (certifying Ahmes's RMP `p = 73`
        row `(60, 219, 292, 365)` at `5 * 73 = 365` as the unique largest `< 6p`
        exception prime in arithmetic, and RMP `p = 19, 101` at the universal `6p` wall);
    (3) Universal `<= 3`-term super-linear barrier `2 * M^2 > p^3` for all odd primes `p`;
    (4) Exact semiprime 2-term trichotomy `M_2(2/(p*q))` around `q < p^2` vs `p^2 < q`.

  Pillar C — Đại Thành / MMP #14 / BM 85194 Bilinear Frustum Covariance & `8/13` Sagitta Crossover:
    (1) Universal cleared-denominator bilinear frustum covariance identities
        `V12_exact - V12_mid = h * (a2 - a1) * (b2 - b1)`,
        `V12_end - V12_exact = 2 * h * (a2 - a1) * (b2 - b1)`,
        `2 * V12_mid + V12_end = 3 * V12_exact`, plus saddle-wedge sign reversal;
    (2) Exact circular-segment crossover `(c*v + v^2)/2 = (2/3)*c*v <-> 13*v = 8*R`
        and universal strict Huygens rational dominance `(c*v + v^2)/2 < (2/3)*c*v + v^3/(2*c)`;
    (3) Lập Thành `Q0.16` fixed-point LUT rounding crossover at `k = 8` (`512` bytes, `17`-bit ceiling).

  Zero external dependencies (pure `Init`), zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace ToanRehNikkassu

/-! ## Elementary Arithmetic & Prime Divisibility Helpers (`Init`-only) -/

/-- Primality predicate in pure `Init`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem nat_coprime_dvd_of_dvd_mul {d k m : Nat}
    (hcop : Nat.gcd d m = 1) (hdvd : d ∣ k * m) : d ∣ k := by
  have h1 : Nat.gcd (d * k) (k * m) = k * Nat.gcd d m := by
    rw [Nat.mul_comm d k, Nat.gcd_mul_left]
  rw [hcop, Nat.mul_one] at h1
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right d k) hdvd

/-- Euclid's lemma in pure `Init`: if prime `p | a * b`, then `p | a` or `p | b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hg with h1 | hgp
  · right
    exact nat_coprime_dvd_of_dvd_mul h1 (by rw [Nat.mul_comm]; exact h)
  · left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a

private theorem pow_pos_of_pos {b : Nat} (hb : 0 < b) : ∀ k : Nat, 0 < b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_of_pos hb k) hb

private theorem dvd_pow_succ (b k : Nat) : b ∣ b ^ (k + 1) := by
  refine ⟨b ^ k, ?_⟩
  rw [Nat.pow_succ, Nat.mul_comm]

/-! ## Pillar A: Plimpton-322 `S_5` Unit-Circle Complete Finiteness Theorem -/

/-- A positive integer `n` lies in the Babylonian regular `5`-smooth monoid `S_5`
    if `n = 2^a * 3^b * 5^c` for some `a, b, c : Nat`. -/
def IsFiveSmooth (n : Nat) : Prop :=
  ∃ a b c : Nat, n = 2 ^ a * 3 ^ b * 5 ^ c

private theorem sum_sq_mod3_zero_both (p q : Nat) (h : (p * p + q * q) % 3 = 0) :
    3 ∣ p ∧ 3 ∣ q := by
  have hfin : ∀ a b : Fin 3, (a.1 * a.1 + b.1 * b.1) % 3 = 0 → a.1 = 0 ∧ b.1 = 0 := by decide
  have hsum : ((p % 3) * (p % 3) + (q % 3) * (q % 3)) % 3 = 0 := by
    rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]
    exact h
  have hcases := hfin ⟨p % 3, Nat.mod_lt p (by decide)⟩ ⟨q % 3, Nat.mod_lt q (by decide)⟩ hsum
  exact ⟨Nat.dvd_of_mod_eq_zero hcases.1, Nat.dvd_of_mod_eq_zero hcases.2⟩

private theorem sum_sq_mod4_zero_both (p q : Nat) (h : (p * p + q * q) % 4 = 0) :
    2 ∣ p ∧ 2 ∣ q := by
  have hfin : ∀ a b : Fin 4, (a.1 * a.1 + b.1 * b.1) % 4 = 0 → a.1 % 2 = 0 ∧ b.1 % 2 = 0 := by decide
  have hsum : ((p % 4) * (p % 4) + (q % 4) * (q % 4)) % 4 = 0 := by
    rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]
    exact h
  have hcases := hfin ⟨p % 4, Nat.mod_lt p (by decide)⟩ ⟨q % 4, Nat.mod_lt q (by decide)⟩ hsum
  have hp2 : p % 2 = 0 := by rw [← Nat.mod_mod_of_dvd p ⟨2, rfl⟩]; exact hcases.1
  have hq2 : q % 2 = 0 := by rw [← Nat.mod_mod_of_dvd q ⟨2, rfl⟩]; exact hcases.2
  exact ⟨Nat.dvd_of_mod_eq_zero hp2, Nat.dvd_of_mod_eq_zero hq2⟩

private theorem sq_mod5_zero (x : Nat) (h : (x * x) % 5 = 0) : 5 ∣ x := by
  have hfin : ∀ a : Fin 5, (a.1 * a.1) % 5 = 0 → a.1 = 0 := by decide
  have hx : ((x % 5) * (x % 5)) % 5 = 0 := by rw [← Nat.mul_mod]; exact h
  have h0 : x % 5 = 0 := hfin ⟨x % 5, Nat.mod_lt x (by decide)⟩ hx
  exact Nat.dvd_of_mod_eq_zero h0

private theorem pow3_odd : ∀ k : Nat, (3 ^ k) % 2 = 1
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, Nat.mul_mod, pow3_odd k]

private theorem pow5_mod3 : ∀ k : Nat, (5 ^ k) % 3 = if k % 2 = 0 then 1 else 2
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod]
    have ih := pow5_mod3 k
    by_cases he : k % 2 = 0
    · simp [he] at ih
      have ho : (k + 1) % 2 ≠ 0 := by omega
      simp [ho, ih]
    · simp [he] at ih
      have he' : (k + 1) % 2 = 0 := by omega
      simp [he', ih]

private theorem pow5_mod8 : ∀ k : Nat, (5 ^ k) % 8 = if k % 2 = 0 then 1 else 5
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod]
    have ih := pow5_mod8 k
    by_cases he : k % 2 = 0
    · simp [he] at ih
      have ho : (k + 1) % 2 ≠ 0 := by omega
      simp [ho, ih]
    · simp [he] at ih
      have he' : (k + 1) % 2 = 0 := by omega
      simp [he', ih]

private theorem pow5_mod16 : ∀ k : Nat, (5 ^ k) % 16 = 1 → k % 4 = 0
  | 0, _ => rfl
  | 1, h => by revert h; decide
  | 2, h => by revert h; decide
  | 3, h => by revert h; decide
  | k + 4, h => by
    have hstep : (5 ^ (k + 4)) % 16 = (5 ^ k) % 16 := by
      have h4 : 5 ^ (k + 4) = 5 ^ k * 625 := by
        rw [Nat.pow_add]
      rw [h4, Nat.mul_mod]
      have h625 : 625 % 16 = 1 := by decide
      rw [h625, Nat.mul_one, Nat.mod_mod]
    rw [hstep] at h
    have ih := pow5_mod16 k h
    omega

private theorem pow4_pos (a : Nat) : 0 < 4 ^ a := pow_pos_of_pos (by decide) a
private theorem pow9_pos (b : Nat) : 0 < 9 ^ b := pow_pos_of_pos (by decide) b

private theorem pow9_mod8 : ∀ b : Nat, (9 ^ b) % 8 = 1
  | 0 => rfl
  | b + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow9_mod8 b]

private theorem pow4_mod3 : ∀ a : Nat, (4 ^ a) % 3 = 1
  | 0 => rfl
  | a + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow4_mod3 a]

/-- Fermat/cyclotomic obstruction `13 | (5^(4*k) - 1)` for all `k >= 0`. -/
theorem thirteen_dvd_pow5_four_mul : ∀ k : Nat, 13 ∣ (5 ^ (4 * k) - 1)
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := thirteen_dvd_pow5_four_mul k
    have hpos : 1 ≤ 5 ^ (4 * k) := pow_pos_of_pos (by decide) (4 * k)
    have hexp : 5 ^ (4 * (k + 1)) = 625 * 5 ^ (4 * k) := by
      have hadd : 4 * (k + 1) = 4 * k + 4 := by omega
      rw [hadd, Nat.pow_add, Nat.mul_comm]
    refine ⟨625 * q + 48, ?_⟩
    omega

private theorem pow4_mul_pow9_not_dvd13 : ∀ a b : Nat, ¬ (13 ∣ 4 ^ a * 9 ^ b)
  | 0, 0 => by decide
  | a + 1, b => by
    intro h
    obtain ⟨k, hk⟩ := h
    -- Multiply by 10: 10 * 4 = 40 = 3 * 13 + 1
    have h10 : 13 ∣ 4 ^ a * 9 ^ b := by
      refine ⟨10 * k - 3 * (4 ^ a * 9 ^ b), ?_⟩
      have heq : 40 * (4 ^ a * 9 ^ b) = 10 * (13 * k) := by
        rw [← hk, Nat.pow_succ]; grind
      rw [Nat.mul_sub]
      omega
    exact pow4_mul_pow9_not_dvd13 a b h10
  | 0, b + 1 => by
    intro h
    obtain ⟨k, hk⟩ := h
    -- Multiply by 3: 3 * 9 = 27 = 2 * 13 + 1
    have h3 : 13 ∣ 4 ^ 0 * 9 ^ b := by
      refine ⟨3 * k - 2 * (9 ^ b), ?_⟩
      simp only [Nat.pow_zero, Nat.one_mul] at hk ⊢
      have heq : 27 * (9 ^ b) = 3 * (13 * k) := by
        rw [← hk, Nat.pow_succ]; grind
      rw [Nat.mul_sub]
      omega
    exact pow4_mul_pow9_not_dvd13 0 b h3

/-- Complete solution of Subcase Ib: `1 + 4^a * 9^b = 5^gamma` (`a >= 1`) holds iff `(a, b, gamma) = (1, 0, 1)`. -/
theorem eq_one_add_pow4_pow9_eq_pow5 {a b g : Nat} (ha : 1 ≤ a)
    (heq : 1 + 4 ^ a * 9 ^ b = 5 ^ g) : a = 1 ∧ b = 0 ∧ g = 1 := by
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb0 : b = 0
    · subst hb0
      simp at heq
      have hg1 : g = 1 := by
        cases g with
        | zero => simp at heq
        | succ g' =>
          cases g' with
          | zero => rfl
          | succ g'' =>
            have h25 : 25 ≤ 5 ^ (g'' + 2) := by
              have hp : 1 ≤ 5 ^ g'' := pow_pos_of_pos (by decide) g''
              calc 25 = 1 * 25 := by decide
                   _ ≤ 5 ^ g'' * 5 ^ 2 := Nat.mul_le_mul_right 25 hp
                   _ = 5 ^ (g'' + 2) := (Nat.pow_add 5 g'' 2).symm
            omega
      exact ⟨rfl, rfl, hg1⟩
    · -- a = 1, b >= 1: mod 8 forces g odd, mod 3 forces g even -> contradiction!
      have hmod8 : (5 ^ g) % 8 = 5 := by
        rw [← heq]
        have h9 : (9 ^ b) % 8 = 1 := pow9_mod8 b
        omega
      have hg_odd : g % 2 ≠ 0 := by
        have hp8 := pow5_mod8 g
        intro hge
        simp [hge] at hp8
        omega
      have h9_dvd3 : 3 ∣ 9 ^ b := by
        have hb1 : b = (b - 1) + 1 := by omega
        rw [hb1, Nat.pow_succ]
        exact ⟨9 ^ (b - 1) * 3, by grind⟩
      obtain ⟨t, ht⟩ := h9_dvd3
      have hmod3 : (5 ^ g) % 3 = 1 := by
        simp only [Nat.pow_one] at heq
        rw [← heq, ht]
        have : (1 + 4 * (3 * t)) % 3 = 1 := by omega
        exact this
      have hp3 := pow5_mod3 g
      simp [hg_odd] at hp3
      omega
  · -- a >= 2: 16 | 4^a => 5^g % 16 = 1 => 4 | g => 13 | (5^g - 1) = 4^a * 9^b, contradiction!
    have ha2 : 2 ≤ a := by omega
    have h16_dvd : 16 ∣ 4 ^ a * 9 ^ b := by
      have has : a = (a - 2) + 2 := by omega
      rw [has, Nat.pow_add]
      exact ⟨4 ^ (a - 2) * 9 ^ b, by grind⟩
    obtain ⟨q16, hq16⟩ := h16_dvd
    have h5_16 : (5 ^ g) % 16 = 1 := by
      rw [← heq, hq16]
      omega
    have hg4 : g % 4 = 0 := pow5_mod16 g h5_16
    have hgk : g = 4 * (g / 4) := by omega
    have h13 : 13 ∣ (5 ^ g - 1) := by
      rw [hgk]
      exact thirteen_dvd_pow5_four_mul (g / 4)
    have hdiff : 5 ^ g - 1 = 4 ^ a * 9 ^ b := by omega
    rw [hdiff] at h13
    exact False.elim (pow4_mul_pow9_not_dvd13 a b h13)

private theorem odd_mul_eq_pow4_eq_one : ∀ n u v : Nat, u % 2 = 1 → u * v = 4 ^ n → u = 1
  | 0, u, v, _, h => by
    simp at h
    have hupos : 0 < u := by
      cases u with
      | zero => simp at h
      | succ _ => omega
    have hvpos : 0 < v := by
      cases v with
      | zero => simp at h
      | succ _ => omega
    have hle : u ≤ u * v := Nat.le_mul_of_pos_right u hvpos
    omega
  | n + 1, u, v, hu, h => by
    rw [Nat.pow_succ] at h
    have hfin : ∀ a b : Fin 4, a.1 % 2 = 1 → (a.1 * b.1) % 4 = 0 → b.1 = 0 := by decide
    have hv4 : v % 4 = 0 :=
      hfin ⟨u % 4, Nat.mod_lt u (by decide)⟩ ⟨v % 4, Nat.mod_lt v (by decide)⟩
        (by dsimp only; omega)
        (by rw [← Nat.mul_mod, h]; exact Nat.mul_mod_left (4 ^ n) 4)
    have hv_eq : v = 4 * (v / 4) := by omega
    have hc : (u * (v / 4)) * 4 = 4 ^ n * 4 := by
      calc (u * (v / 4)) * 4 = u * (4 * (v / 4)) := by grind
        _ = u * v := by rw [← hv_eq]
        _ = 4 ^ n * 4 := h
    have h' : u * (v / 4) = 4 ^ n := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hc
    exact odd_mul_eq_pow4_eq_one n u (v / 4) hu h'

/-- Complete solution of Subcase Ia: `4^a + 9^b = 5^gamma` (`a >= 1, b >= 1`) holds iff `(a, b, gamma) = (2, 1, 2)`. -/
theorem eq_pow4_add_pow9_eq_pow5 {a b g : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (heq : 4 ^ a + 9 ^ b = 5 ^ g) : a = 2 ∧ b = 1 ∧ g = 2 := by
  -- Step 1: mod 3 forces g = 2 * m (even)
  have h9_3 : 3 ∣ 9 ^ b := by
    have hb1 : b = (b - 1) + 1 := by omega
    rw [hb1, Nat.pow_succ]
    exact ⟨9 ^ (b - 1) * 3, by grind⟩
  obtain ⟨t3, ht3⟩ := h9_3
  have hmod3 : (5 ^ g) % 3 = 1 := by
    rw [← heq, ht3]
    have h4_3 := pow4_mod3 a
    omega
  have hg_even : g % 2 = 0 := by
    have hp3 := pow5_mod3 g
    by_cases he : g % 2 = 0
    · exact he
    · simp [he] at hp3; omega
  obtain ⟨m, hm_def⟩ : ∃ m, g / 2 = m := ⟨g / 2, rfl⟩
  have hgm : g = m + m := by omega
  have h5g : 5 ^ g = 5 ^ m * 5 ^ m := by rw [hgm, Nat.pow_add]
  have h9b : 9 ^ b = 3 ^ b * 3 ^ b := by
    clear ht3 heq hmod3 hb
    induction b with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ih]
      grind
  have hsq_eq : 4 ^ a + 3 ^ b * 3 ^ b = 5 ^ m * 5 ^ m := by
    rw [← h9b, ← h5g]; exact heq
  have hlt : 3 ^ b < 5 ^ m := by
    have h4pos : 0 < 4 ^ a := pow4_pos a
    have hsq : 3 ^ b * 3 ^ b < 5 ^ m * 5 ^ m := by omega
    by_cases hge : 5 ^ m ≤ 3 ^ b
    · have hle : 5 ^ m * 5 ^ m ≤ 3 ^ b * 3 ^ b := Nat.mul_le_mul hge hge
      omega
    · omega
  -- Factor: (5^m - 3^b) * (5^m + 3^b) = 4^a
  have huv : (5 ^ m - 3 ^ b) * (5 ^ m + 3 ^ b) = 4 ^ a := by
    have hprod : (5 ^ m - 3 ^ b) * (5 ^ m + 3 ^ b) + 3 ^ b * 3 ^ b = 5 ^ m * 5 ^ m := by
      have h1 : (5 ^ m - 3 ^ b) * (5 ^ m + 3 ^ b) =
          (5 ^ m - 3 ^ b) * 5 ^ m + (5 ^ m - 3 ^ b) * 3 ^ b := Nat.mul_add _ _ _
      have h2 : (5 ^ m - 3 ^ b) * 5 ^ m = 5 ^ m * 5 ^ m - 3 ^ b * 5 ^ m := Nat.sub_mul _ _ _
      have h3 : (5 ^ m - 3 ^ b) * 3 ^ b = 5 ^ m * 3 ^ b - 3 ^ b * 3 ^ b := Nat.sub_mul _ _ _
      have hcomm : 3 ^ b * 5 ^ m = 5 ^ m * 3 ^ b := Nat.mul_comm _ _
      have hle1 : 3 ^ b * 3 ^ b ≤ 5 ^ m * 3 ^ b := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
      have hle2 : 3 ^ b * 5 ^ m ≤ 5 ^ m * 5 ^ m := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
      omega
    omega
  -- Both 5^m and 3^b are odd, so u and v are even
  have h5_odd : (5 ^ m) % 2 = 1 := by
    have hp8 := pow5_mod8 m
    by_cases hm : m % 2 = 0 <;> simp [hm] at hp8 <;> omega
  have h3_odd : (3 ^ b) % 2 = 1 := pow3_odd b
  have hu2 : 5 ^ m - 3 ^ b = 2 * ((5 ^ m - 3 ^ b) / 2) := by omega
  have hv2 : 5 ^ m + 3 ^ b = 2 * ((5 ^ m + 3 ^ b) / 2) := by omega
  have hdiff1 : (5 ^ m + 3 ^ b) / 2 - (5 ^ m - 3 ^ b) / 2 = 3 ^ b := by
    have h2diff : 2 * ((5 ^ m + 3 ^ b) / 2) - 2 * ((5 ^ m - 3 ^ b) / 2) = 2 * 3 ^ b := by
      rw [← hv2, ← hu2]; omega
    omega
  have huv1 : ((5 ^ m - 3 ^ b) / 2) * ((5 ^ m + 3 ^ b) / 2) = 4 ^ (a - 1) := by
    have has : 4 ^ a = 4 * 4 ^ (a - 1) := by
      calc 4 ^ a = 4 ^ ((a - 1) + 1) := by congr 1; omega
        _ = 4 * 4 ^ (a - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hc : 4 * (((5 ^ m - 3 ^ b) / 2) * ((5 ^ m + 3 ^ b) / 2)) = 4 * 4 ^ (a - 1) := by
      calc 4 * (((5 ^ m - 3 ^ b) / 2) * ((5 ^ m + 3 ^ b) / 2))
        _ = (2 * ((5 ^ m - 3 ^ b) / 2)) * (2 * ((5 ^ m + 3 ^ b) / 2)) := by grind
        _ = (5 ^ m - 3 ^ b) * (5 ^ m + 3 ^ b) := by rw [← hu2, ← hv2]
        _ = 4 ^ a := huv
        _ = 4 * 4 ^ (a - 1) := has
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hc
  -- Since v1 - u1 = 3^b is odd, one of u1, v1 is odd!
  have hparity : ((5 ^ m - 3 ^ b) / 2) % 2 = 1 ∨ ((5 ^ m + 3 ^ b) / 2) % 2 = 1 := by omega
  have hu1_lt_v1 : (5 ^ m - 3 ^ b) / 2 < (5 ^ m + 3 ^ b) / 2 := by
    have h3pos : 0 < 3 ^ b := pow_pos_of_pos (by decide) b
    omega
  have hu1_eq_one : (5 ^ m - 3 ^ b) / 2 = 1 := by
    rcases hparity with hu1_odd | hv1_odd
    · exact odd_mul_eq_pow4_eq_one (a - 1) _ _ hu1_odd huv1
    · have hv1_one := odd_mul_eq_pow4_eq_one (a - 1) _ _ hv1_odd (by rw [Nat.mul_comm]; exact huv1)
      omega
  have hu_two : 5 ^ m - 3 ^ b = 2 := by omega
  have hv1_pow : (5 ^ m + 3 ^ b) / 2 = 4 ^ (a - 1) := by rw [hu1_eq_one, Nat.one_mul] at huv1; exact huv1
  have h5m_eq : 5 ^ m = 1 + 4 ^ (a - 1) := by omega
  -- If a = 1: 5^m = 2, impossible; if a = 2: 5^m = 5 => m = 1, g = 2, 3^b = 3 => b = 1;
  -- if a >= 3: 16 | 4^(a-1) => 4 | m => 5^m % 3 = 1 => 3^b % 3 = 2, impossible!
  by_cases ha1 : a = 1
  · subst ha1
    rw [(by decide : 1 + 4 ^ (1 - 1) = 2)] at h5m_eq
    have hm0 : 5 ^ m ≠ 2 := by
      cases m with
      | zero => decide
      | succ m' =>
        have hp : 1 ≤ 5 ^ m' := pow_pos_of_pos (by decide) m'
        rw [Nat.pow_succ]; omega
    exact False.elim (hm0 h5m_eq)
  · by_cases ha2 : a = 2
    · subst ha2
      rw [(by decide : 1 + 4 ^ (2 - 1) = 5)] at h5m_eq
      have hm1 : m = 1 := by
        cases m with
        | zero => simp at h5m_eq
        | succ m' =>
          cases m' with
          | zero => rfl
          | succ m'' =>
            have hp : 1 ≤ 5 ^ m'' := pow_pos_of_pos (by decide) m''
            have h25 : 25 ≤ 5 ^ (m'' + 2) := by
              calc 25 = 1 * 25 := by decide
                   _ ≤ 5 ^ m'' * 25 := Nat.mul_le_mul_right 25 hp
                   _ = 5 ^ (m'' + 2) := (Nat.pow_add 5 m'' 2).symm
            omega
      have h3b_3 : 3 ^ b = 3 := by rw [hm1] at hu_two; omega
      have hb1 : b = 1 := by
        cases b with
        | zero => omega
        | succ b' =>
          cases b' with
          | zero => rfl
          | succ b'' =>
            have hp : 1 ≤ 3 ^ b'' := pow_pos_of_pos (by decide) b''
            have h9 : 9 ≤ 3 ^ (b'' + 2) := by
              calc 9 = 1 * 9 := by decide
                   _ ≤ 3 ^ b'' * 9 := Nat.mul_le_mul_right 9 hp
                   _ = 3 ^ (b'' + 2) := (Nat.pow_add 3 b'' 2).symm
            omega
      exact ⟨rfl, hb1, by omega⟩
    · -- a >= 3 => a - 1 >= 2 => 16 | 4^(a-1) => 4 | m => m % 2 = 0 => 5^m % 3 = 1 => 3^b % 3 = 2!
      have ha3 : 2 ≤ a - 1 := by omega
      have h16 : 16 ∣ 4 ^ (a - 1) := by
        have he : a - 1 = (a - 3) + 2 := by omega
        rw [he, Nat.pow_add]
        exact ⟨4 ^ (a - 3), by grind⟩
      obtain ⟨q16, hq16⟩ := h16
      have hm4 : m % 4 = 0 := pow5_mod16 m (by rw [h5m_eq, hq16]; omega)
      have hm2 : m % 2 = 0 := by omega
      have hp3 := pow5_mod3 m
      simp [hm2] at hp3
      have h3_dvd : 3 ∣ 3 ^ b := by
        have hb' : b = (b - 1) + 1 := by omega
        rw [hb', Nat.pow_succ]
        exact ⟨3 ^ (b - 1), by grind⟩
      obtain ⟨q3, hq3⟩ := h3_dvd
      omega

private theorem pow9_mod25_eq_24 : ∀ b : Nat, (9 ^ b) % 25 = 24 → b % 10 = 5
  | 0, h => by revert h; decide
  | 1, h => by revert h; decide
  | 2, h => by revert h; decide
  | 3, h => by revert h; decide
  | 4, h => by revert h; decide
  | 5, _ => rfl
  | 6, h => by revert h; decide
  | 7, h => by revert h; decide
  | 8, h => by revert h; decide
  | 9, h => by revert h; decide
  | b + 10, h => by
    have hstep : (9 ^ (b + 10)) % 25 = (9 ^ b) % 25 := by
      rw [Nat.pow_add, Nat.mul_mod]
      have h10 : (9 ^ 10) % 25 = 1 := by decide
      rw [h10, Nat.mul_one, Nat.mod_mod]
    rw [hstep] at h
    have ih := pow9_mod25_eq_24 b h
    omega

/-- Cyclotomic obstruction `1181 | (9^(10*k + 5) + 1)` for all `k >= 0`. -/
theorem prime1181_dvd_pow9_odd_five : ∀ k : Nat, 1181 ∣ (9 ^ (10 * k + 5) + 1)
  | 0 => ⟨50, by decide⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := prime1181_dvd_pow9_odd_five k
    have hexp : 9 ^ (10 * (k + 1) + 5) = 9 ^ 10 * 9 ^ (10 * k + 5) := by
      have hadd : 10 * (k + 1) + 5 = (10 * k + 5) + 10 := by omega
      rw [hadd, Nat.pow_add, Nat.mul_comm]
    have h10_sub : 9 ^ 10 - 1 = 2952400 * 1181 := by decide
    have hpos : 1 ≤ 9 ^ 10 := by decide
    refine ⟨9 ^ 10 * q - 2952400, ?_⟩
    rw [Nat.mul_sub]
    have hq_ge : 50 ≤ q := by
      have h5 : 59050 ≤ 9 ^ (10 * k + 5) + 1 := by
        have hp : 1 ≤ 9 ^ (10 * k) := pow_pos_of_pos (by decide) (10 * k)
        have hmul : 59049 ≤ 9 ^ (10 * k) * 9 ^ 5 := Nat.mul_le_mul_right (9 ^ 5) hp
        rw [← Nat.pow_add] at hmul
        omega
      omega
    omega

private theorem two_mul_pow5_not_dvd1181 : ∀ g : Nat, ¬ (1181 ∣ 2 * 5 ^ g)
  | 0 => by decide
  | g + 1 => by
    intro h
    obtain ⟨k, hk⟩ := h
    -- Multiply by 945: 945 * 5 = 4725 = 4 * 1181 + 1
    have hprev : 1181 ∣ 2 * 5 ^ g := by
      refine ⟨945 * k - 4 * (2 * 5 ^ g), ?_⟩
      have heq : 4725 * (2 * 5 ^ g) = 945 * (1181 * k) := by
        rw [← hk, Nat.pow_succ]; grind
      rw [Nat.mul_sub]
      omega
    exact two_mul_pow5_not_dvd1181 g hprev

/-- Complete solution of Case II: `9^b + 1 = 2 * 5^gamma` (`b >= 1`) holds iff `(b, gamma) = (1, 1)`. -/
theorem eq_pow9_add_one_eq_two_pow5 {b g : Nat} (hb : 1 ≤ b)
    (heq : 9 ^ b + 1 = 2 * 5 ^ g) : b = 1 ∧ g = 1 := by
  cases g with
  | zero =>
    have h9 : 9 ≤ 9 ^ b := by
      have hb' : b = (b - 1) + 1 := by omega
      rw [hb', Nat.pow_succ]
      have hp : 1 ≤ 9 ^ (b - 1) := pow9_pos (b - 1)
      omega
    simp at heq; omega
  | succ g' =>
    cases g' with
    | zero =>
      simp at heq
      have hb1 : b = 1 := by
        cases b with
        | zero => omega
        | succ b' =>
          cases b' with
          | zero => rfl
          | succ b'' =>
            have hp : 1 ≤ 9 ^ b'' := pow9_pos b''
            have h81 : 81 ≤ 9 ^ (b'' + 2) := by
              calc 81 = 1 * 81 := by decide
                   _ ≤ 9 ^ b'' * 81 := Nat.mul_le_mul_right 81 hp
                   _ = 9 ^ (b'' + 2) := (Nat.pow_add 9 b'' 2).symm
            omega
      exact ⟨hb1, rfl⟩
    | succ g'' =>
      -- g >= 2 => 25 | 5^g => (9^b + 1) % 25 = 0 => b = 10*k + 5 => 1181 | (9^b + 1) = 2 * 5^g!
      have h25 : 25 ∣ 2 * 5 ^ (g'' + 2) := by
        rw [Nat.pow_add]
        exact ⟨2 * 5 ^ g'', by grind⟩
      obtain ⟨q25, hq25⟩ := h25
      have hmod25 : (9 ^ b) % 25 = 24 := by omega
      have hb10 : b % 10 = 5 := pow9_mod25_eq_24 b hmod25
      have hbk : b = 10 * (b / 10) + 5 := by omega
      have h1181 : 1181 ∣ (9 ^ b + 1) := by
        rw [hbk]
        exact prime1181_dvd_pow9_odd_five (b / 10)
      rw [heq] at h1181
      exact False.elim (two_mul_pow5_not_dvd1181 (g'' + 2) h1181)

private theorem sq_pow2_eq_pow4 : ∀ a : Nat, (2 ^ a) * (2 ^ a) = 4 ^ a
  | 0 => rfl
  | a + 1 => by rw [Nat.pow_succ, Nat.pow_succ, ← sq_pow2_eq_pow4 a]; grind

private theorem sq_pow3_eq_pow9 : ∀ b : Nat, (3 ^ b) * (3 ^ b) = 9 ^ b
  | 0 => rfl
  | b + 1 => by rw [Nat.pow_succ, Nat.pow_succ, ← sq_pow3_eq_pow9 b]; grind

/-- **Pillar A Main Theorem (Plimpton-322 `S_5` Unit-Circle Complete Finiteness):**
    Across ALL infinitely many coprime `5`-smooth pairs `(p, q)` with `p > q >= 1`,
    `p^2 + q^2` is `5`-smooth if and only if `(p, q) ∈ {(2, 1), (3, 1), (4, 3)}`. -/
theorem plimpton_s5_unit_circle_iff (p q : Nat) :
    (IsFiveSmooth p ∧ IsFiveSmooth q ∧ 1 ≤ q ∧ q < p ∧ Nat.gcd p q = 1 ∧
      IsFiveSmooth (p * p + q * q)) ↔
    ((p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 1) ∨ (p = 4 ∧ q = 3)) := by
  constructor
  · rintro ⟨⟨a1, b1, c1, hp⟩, ⟨a2, b2, c2, hq⟩, hq1, hqp, hcop, ⟨al, be, ga, hsum⟩⟩
    -- 1. Disjointness of prime exponents from gcd(p, q) = 1
    have ha_disj : a1 = 0 ∨ a2 = 0 := by
      by_cases h1 : a1 = 0
      · exact Or.inl h1
      · right
        by_cases h2 : a2 = 0
        · exact h2
        · exfalso
          have hd1 : 2 ∣ p := by
            have he : a1 = (a1 - 1) + 1 := by omega
            rw [hp, he, Nat.pow_succ]; exact ⟨2 ^ (a1 - 1) * 3 ^ b1 * 5 ^ c1, by grind⟩
          have hd2 : 2 ∣ q := by
            have he : a2 = (a2 - 1) + 1 := by omega
            rw [hq, he, Nat.pow_succ]; exact ⟨2 ^ (a2 - 1) * 3 ^ b2 * 5 ^ c2, by grind⟩
          have hdg : 2 ∣ Nat.gcd p q := Nat.dvd_gcd hd1 hd2
          rw [hcop] at hdg; revert hdg; decide
    have hb_disj : b1 = 0 ∨ b2 = 0 := by
      by_cases h1 : b1 = 0
      · exact Or.inl h1
      · right
        by_cases h2 : b2 = 0
        · exact h2
        · exfalso
          have hd1 : 3 ∣ p := by
            have he : b1 = (b1 - 1) + 1 := by omega
            rw [hp, he, Nat.pow_succ]; exact ⟨2 ^ a1 * 3 ^ (b1 - 1) * 5 ^ c1, by grind⟩
          have hd2 : 3 ∣ q := by
            have he : b2 = (b2 - 1) + 1 := by omega
            rw [hq, he, Nat.pow_succ]; exact ⟨2 ^ a2 * 3 ^ (b2 - 1) * 5 ^ c2, by grind⟩
          have hdg : 3 ∣ Nat.gcd p q := Nat.dvd_gcd hd1 hd2
          rw [hcop] at hdg; revert hdg; decide
    -- 2. be = 0 (since 3 | p^2 + q^2 => 3 | p and 3 | q)
    have hbe0 : be = 0 := by
      by_cases hbe : be = 0
      · exact hbe
      · exfalso
        have hd3 : (p * p + q * q) % 3 = 0 := by
          have he : be = (be - 1) + 1 := by omega
          have hdiv : 3 ∣ (p * p + q * q) := by
            rw [hsum, he, Nat.pow_succ]; exact ⟨2 ^ al * 3 ^ (be - 1) * 5 ^ ga, by grind⟩
          exact Nat.mod_eq_zero_of_dvd hdiv
        obtain ⟨hp3, hq3⟩ := sum_sq_mod3_zero_both p q hd3
        have hdg : 3 ∣ Nat.gcd p q := Nat.dvd_gcd hp3 hq3
        rw [hcop] at hdg; revert hdg; decide
    -- 3. al <= 1 (since 4 | p^2 + q^2 => 2 | p and 2 | q)
    have hal1 : al = 0 ∨ al = 1 := by
      by_cases h0 : al = 0
      · exact Or.inl h0
      · by_cases h1 : al = 1
        · exact Or.inr h1
        · exfalso
          have hd4 : (p * p + q * q) % 4 = 0 := by
            have he : al = (al - 2) + 2 := by omega
            have hdiv : 4 ∣ (p * p + q * q) := by
              rw [hsum, he, Nat.pow_add]; exact ⟨2 ^ (al - 2) * 3 ^ be * 5 ^ ga, by grind⟩
            exact Nat.mod_eq_zero_of_dvd hdiv
          obtain ⟨hp2, hq2⟩ := sum_sq_mod4_zero_both p q hd4
          have hdg : 2 ∣ Nat.gcd p q := Nat.dvd_gcd hp2 hq2
          rw [hcop] at hdg; revert hdg; decide
    -- 4. ga >= 1 (since p >= 2, q >= 1 => p^2 + q^2 >= 5 > 2 >= 2^al)
    have hga1 : 1 ≤ ga := by
      by_cases h0 : ga = 0
      · exfalso
        subst h0 hbe0
        have hp_ge2 : 2 ≤ p := by omega
        have hp4 : 4 ≤ p * p := Nat.mul_le_mul hp_ge2 hp_ge2
        have hq1_sq : 1 ≤ q * q := Nat.mul_le_mul hq1 hq1
        rcases hal1 with rfl | rfl <;> simp at hsum <;> omega
      · omega
    -- 5. c1 = 0 and c2 = 0 (since 5 | p^2 + q^2 and gcd(p, q) = 1)
    have h5_sum : 5 ∣ (p * p + q * q) := by
      have he : ga = (ga - 1) + 1 := by omega
      rw [hsum, he, Nat.pow_succ]; exact ⟨2 ^ al * 3 ^ be * 5 ^ (ga - 1), by grind⟩
    have hc1_0 : c1 = 0 := by
      by_cases hc : c1 = 0
      · exact hc
      · exfalso
        have hp5 : 5 ∣ p := by
          have he : c1 = (c1 - 1) + 1 := by omega
          rw [hp, he, Nat.pow_succ]; exact ⟨2 ^ a1 * 3 ^ b1 * 5 ^ (c1 - 1), by grind⟩
        obtain ⟨k5, hk5⟩ := hp5
        obtain ⟨s5, hs5⟩ := h5_sum
        have hp5_sq : 5 ∣ p * p := ⟨k5 * p, by rw [hk5]; grind⟩
        obtain ⟨kp2, hkp2⟩ := hp5_sq
        have hq5_sq : (q * q) % 5 = 0 := by omega
        have hq5 : 5 ∣ q := sq_mod5_zero q hq5_sq
        have hdg : 5 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨k5, hk5⟩ hq5
        rw [hcop] at hdg; revert hdg; decide
    have hc2_0 : c2 = 0 := by
      by_cases hc : c2 = 0
      · exact hc
      · exfalso
        have hq5 : 5 ∣ q := by
          have he : c2 = (c2 - 1) + 1 := by omega
          rw [hq, he, Nat.pow_succ]; exact ⟨2 ^ a2 * 3 ^ b2 * 5 ^ (c2 - 1), by grind⟩
        obtain ⟨k5, hk5⟩ := hq5
        obtain ⟨s5, hs5⟩ := h5_sum
        have hq5_sq : 5 ∣ q * q := ⟨k5 * q, by rw [hk5]; grind⟩
        obtain ⟨kq2, hkq2⟩ := hq5_sq
        have hp5_sq : (p * p) % 5 = 0 := by omega
        have hp5 : 5 ∣ p := sq_mod5_zero p hp5_sq
        have hdg : 5 ∣ Nat.gcd p q := Nat.dvd_gcd hp5 ⟨k5, hk5⟩
        rw [hcop] at hdg; revert hdg; decide
    subst hbe0 hc1_0 hc2_0
    simp only [Nat.pow_zero, Nat.mul_one] at hp hq hsum
    -- 6. Split al = 0 (p^2 + q^2 = 5^ga) vs al = 1 (p^2 + q^2 = 2 * 5^ga)
    rcases hal1 with rfl | rfl
    · simp only [Nat.pow_zero, Nat.one_mul] at hsum
      -- One of p, q is even and the other is odd (since 5^ga is odd!)
      have h5_odd : (5 ^ ga) % 2 = 1 := by
        have hp8 := pow5_mod8 ga
        by_cases hg : ga % 2 = 0 <;> simp [hg] at hp8 <;> omega
      rcases ha_disj with rfl | rfl
      · -- a1 = 0: p = 3^b1 (odd), so a2 >= 1 (otherwise p^2 + q^2 is even != 5^ga)
        simp only [Nat.pow_zero, Nat.one_mul] at hp
        have ha2_pos : 1 ≤ a2 := by
          by_cases ha20 : a2 = 0
          · subst ha20; simp at hq
            have hp_odd : p % 2 = 1 := by rw [hp]; exact pow3_odd b1
            have hq_odd : q % 2 = 1 := by rw [hq]; exact pow3_odd b2
            have hse : (p * p + q * q) % 2 = 0 := by
              rw [Nat.add_mod, Nat.mul_mod p p, Nat.mul_mod q q, hp_odd, hq_odd]
            omega
          · omega
        rcases hb_disj with rfl | rfl
        · -- b1 = 0 => p = 1, contradicting 1 <= q < p!
          simp at hp; omega
        · -- b2 = 0, b1 >= 1: p = 3^b1, q = 2^a2, so 4^a2 + 9^b1 = 5^ga -> (a2=2, b1=1) => q=4, p=3 (contradicts q < p!)
          simp only [Nat.pow_zero, Nat.mul_one] at hq
          have hb1_pos : 1 ≤ b1 := by
            by_cases hb10 : b1 = 0
            · subst hb10; simp at hp; omega
            · omega
          have heq : 4 ^ a2 + 9 ^ b1 = 5 ^ ga := by
            rw [← sq_pow2_eq_pow4 a2, ← sq_pow3_eq_pow9 b1, ← hq, ← hp]; omega
          obtain ⟨rfl, rfl, _⟩ := eq_pow4_add_pow9_eq_pow5 ha2_pos hb1_pos heq
          simp at hp hq; omega
      · -- a2 = 0: q = 3^b2 (odd), a1 >= 1
        simp only [Nat.pow_zero, Nat.one_mul] at hq
        have ha1_pos : 1 ≤ a1 := by
          by_cases ha10 : a1 = 0
          · subst ha10; simp at hp
            have hp_odd : p % 2 = 1 := by rw [hp]; exact pow3_odd b1
            have hq_odd : q % 2 = 1 := by rw [hq]; exact pow3_odd b2
            have hse : (p * p + q * q) % 2 = 0 := by
              rw [Nat.add_mod, Nat.mul_mod p p, Nat.mul_mod q q, hp_odd, hq_odd]
            omega
          · omega
        rcases hb_disj with rfl | rfl
        · -- b1 = 0: p = 2^a1, q = 3^b2
          simp only [Nat.pow_zero, Nat.mul_one] at hp
          by_cases hb20 : b2 = 0
          · subst hb20; simp at hq
            have heq : 1 + 4 ^ a1 * 9 ^ 0 = 5 ^ ga := by
              have hps : p * p = 4 ^ a1 := by rw [hp]; exact sq_pow2_eq_pow4 a1
              rw [hps, hq] at hsum; simpa using (by omega : 1 + 4 ^ a1 = 5 ^ ga)
            obtain ⟨rfl, _, _⟩ := eq_one_add_pow4_pow9_eq_pow5 ha1_pos heq
            exact Or.inl ⟨hp, hq⟩
          · have hb2_pos : 1 ≤ b2 := by omega
            have heq : 4 ^ a1 + 9 ^ b2 = 5 ^ ga := by
              rw [← sq_pow2_eq_pow4 a1, ← sq_pow3_eq_pow9 b2, ← hp, ← hq]; exact hsum
            obtain ⟨rfl, rfl, _⟩ := eq_pow4_add_pow9_eq_pow5 ha1_pos hb2_pos heq
            exact Or.inr (Or.inr ⟨hp, hq⟩)
        · -- b2 = 0: q = 1, p = 2^a1 * 3^b1 => 1 + 4^a1 * 9^b1 = 5^ga => a1=1, b1=0 => (2, 1)
          simp at hq
          have hp_sq : p * p = 4 ^ a1 * 9 ^ b1 := by
            calc p * p = (2 ^ a1 * 2 ^ a1) * (3 ^ b1 * 3 ^ b1) := by rw [hp]; grind
              _ = 4 ^ a1 * 9 ^ b1 := by rw [sq_pow2_eq_pow4, sq_pow3_eq_pow9]
          have heq : 1 + 4 ^ a1 * 9 ^ b1 = 5 ^ ga := by rw [hp_sq, hq] at hsum; omega
          obtain ⟨rfl, rfl, _⟩ := eq_one_add_pow4_pow9_eq_pow5 ha1_pos heq
          exact Or.inl ⟨by simp at hp; exact hp, hq⟩
    · -- al = 1: p^2 + q^2 = 2 * 5^ga (even!), so p and q cannot have opposite parity => a1 = 0 and a2 = 0!
      simp only [Nat.pow_one] at hsum
      have ha1_0 : a1 = 0 := by
        rcases ha_disj with h0 | rfl
        · exact h0
        · by_cases h1 : a1 = 0
          · exact h1
          · exfalso
            have hp_ev : p % 2 = 0 := by
              have he : a1 = (a1 - 1) + 1 := by omega
              have hdiv : 2 ∣ p := by rw [hp, he, Nat.pow_succ]; exact ⟨2 ^ (a1 - 1) * 3 ^ b1, by grind⟩
              exact Nat.mod_eq_zero_of_dvd hdiv
            simp only [Nat.pow_zero, Nat.one_mul] at hq
            have hq_od : q % 2 = 1 := by rw [hq]; exact pow3_odd b2
            have hodd : (p * p + q * q) % 2 = 1 := by
              rw [Nat.add_mod, Nat.mul_mod p p, Nat.mul_mod q q, hp_ev, hq_od]
            omega
      have ha2_0 : a2 = 0 := by
        rcases ha_disj with rfl | h0
        · by_cases h2 : a2 = 0
          · exact h2
          · exfalso
            have hq_ev : q % 2 = 0 := by
              have he : a2 = (a2 - 1) + 1 := by omega
              have hdiv : 2 ∣ q := by rw [hq, he, Nat.pow_succ]; exact ⟨2 ^ (a2 - 1) * 3 ^ b2, by grind⟩
              exact Nat.mod_eq_zero_of_dvd hdiv
            simp only [Nat.pow_zero, Nat.one_mul] at hp
            have hp_od : p % 2 = 1 := by rw [hp]; exact pow3_odd b1
            have hodd : (p * p + q * q) % 2 = 1 := by
              rw [Nat.add_mod, Nat.mul_mod p p, Nat.mul_mod q q, hp_od, hq_ev]
            omega
        · exact h0
      subst ha1_0 ha2_0
      simp only [Nat.pow_zero, Nat.one_mul] at hp hq
      rcases hb_disj with rfl | rfl
      · simp at hp; omega
      · simp at hq
        have hb1_pos : 1 ≤ b1 := by
          by_cases hb0 : b1 = 0
          · subst hb0; simp at hp; omega
          · omega
        have heq : 9 ^ b1 + 1 = 2 * 5 ^ ga := by
          have hps : p * p = 9 ^ b1 := by rw [hp]; exact sq_pow3_eq_pow9 b1
          rw [hps, hq] at hsum; simpa using hsum
        obtain ⟨rfl, _⟩ := eq_pow9_add_one_eq_two_pow5 hb1_pos heq
        exact Or.inr (Or.inl ⟨by simp at hp; exact hp, hq⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨1, 0, 0, rfl⟩, ⟨0, 0, 0, rfl⟩, by decide, by decide, rfl, ⟨0, 0, 1, rfl⟩⟩
    · refine ⟨⟨0, 1, 0, rfl⟩, ⟨0, 0, 0, rfl⟩, by decide, by decide, rfl, ⟨1, 0, 1, rfl⟩⟩
    · refine ⟨⟨2, 0, 0, rfl⟩, ⟨0, 1, 0, rfl⟩, by decide, by decide, rfl, ⟨0, 0, 2, rfl⟩⟩

/-- Direct corollary: every coprime `5`-smooth Plimpton generator with `5`-smooth hypotenuse
    has reduced hypotenuse norm `<= 25 = 5^2` (step `k <= 2` of `S^1(Z[1/60])`). -/
theorem plimpton_s5_unit_circle_max_hypotenuse_25 (p q : Nat)
    (h : IsFiveSmooth p ∧ IsFiveSmooth q ∧ 1 ≤ q ∧ q < p ∧ Nat.gcd p q = 1 ∧
      IsFiveSmooth (p * p + q * q)) :
    p * p + q * q ≤ 25 := by
  rcases (plimpton_s5_unit_circle_iff p q).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide


/-! ## Pillar B: Rhind Papyrus `M_{<=4}(2/p) = 6p` Universal Prime Barrier & 9-Prime Exception Set -/

/-- `IsUnitFracLe3 n M` holds iff `2 / n` has a distinct unit-fraction decomposition of
    length `1`, `2`, or `3` whose maximum denominator equals `M`. -/
def IsUnitFracLe3 (n M : Nat) : Prop :=
  (0 < M ∧ 2 * M = n) ∨
  (∃ d1 d2 : Nat, 0 < d1 ∧ d1 < d2 ∧ d2 = M ∧ 2 * d1 * d2 = n * (d2 + d1)) ∨
  (∃ d1 d2 d3 : Nat, 0 < d1 ∧ d1 < d2 ∧ d2 < d3 ∧ d3 = M ∧
    2 * d1 * d2 * d3 = n * (d2 * d3 + d1 * d3 + d1 * d2))

/-- `IsUnitFracLe4 n M` holds iff `2 / n` has a distinct unit-fraction decomposition of
    length `1`, `2`, `3`, or `4` whose maximum denominator equals `M`. -/
def IsUnitFracLe4 (n M : Nat) : Prop :=
  IsUnitFracLe3 n M ∨
  (∃ d1 d2 d3 d4 : Nat, 0 < d1 ∧ d1 < d2 ∧ d2 < d3 ∧ d3 < d4 ∧ d4 = M ∧
    2 * d1 * d2 * d3 * d4 =
      n * (d2 * d3 * d4 + d1 * d3 * d4 + d1 * d2 * d4 + d1 * d2 * d3))

/-- The exact 9-prime exception list where `M_{<=4}(2/p) < 6p`. -/
def IsRhindExceptionPrime (p : Nat) : Prop :=
  p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 29 ∨ p = 31 ∨ p = 73

/-- Universal 4-term `6n` construction `2/n = 1/n + 1/(2n) + 1/(3n) + 1/(6n)` (attested at RMP `n = 101`). -/
theorem rhind_universal_four_term_6n (n : Nat) (hn : 0 < n) : IsUnitFracLe4 n (6 * n) := by
  right
  refine ⟨n, 2 * n, 3 * n, 6 * n, hn, by omega, by omega, by omega, rfl, ?_⟩
  have h1 : 2 * n * (2 * n) * (3 * n) * (6 * n) = 72 * (n * n * n * n) := by grind
  have h2 : n * ((2 * n) * (3 * n) * (6 * n) + n * (3 * n) * (6 * n) +
      n * (2 * n) * (6 * n) + n * (2 * n) * (3 * n)) = 72 * (n * n * n * n) := by grind
  rw [h1, h2]

/-- Every one of the 9 exception primes `{3, 5, 7, 11, 13, 17, 29, 31, 73}` admits an explicit
    `<= 4`-term distinct unit-fraction decomposition with maximum denominator `< 6 * p`
    (matching Ahmes's attested Rhind Papyrus rows at `3, 5, 7, 17, 31, 73`). -/
theorem rhind_exception_primes_lt_6p (p : Nat) (h : IsRhindExceptionPrime p) :
    ∃ M : Nat, M < 6 * p ∧ IsUnitFracLe4 p M := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, by decide, Or.inl (Or.inr (Or.inl ⟨2, 6, by decide, by decide, rfl, by decide⟩))⟩
  · exact ⟨15, by decide, Or.inl (Or.inr (Or.inl ⟨3, 15, by decide, by decide, rfl, by decide⟩))⟩
  · exact ⟨21, by decide, Or.inl (Or.inr (Or.inr ⟨6, 14, 21, by decide, by decide, by decide, rfl, by decide⟩))⟩
  · exact ⟨44, by decide, Or.inr ⟨12, 22, 33, 44, by decide, by decide, by decide, by decide, rfl, by decide⟩⟩
  · exact ⟨65, by decide, Or.inl (Or.inr (Or.inr ⟨10, 26, 65, by decide, by decide, by decide, rfl, by decide⟩))⟩
  · exact ⟨68, by decide, Or.inl (Or.inr (Or.inr ⟨12, 51, 68, by decide, by decide, by decide, rfl, by decide⟩))⟩
  · exact ⟨145, by decide, Or.inr ⟨30, 58, 87, 145, by decide, by decide, by decide, by decide, rfl, by decide⟩⟩
  · exact ⟨155, by decide, Or.inl (Or.inr (Or.inr ⟨20, 124, 155, by decide, by decide, by decide, rfl, by decide⟩))⟩
  · exact ⟨365, by decide, Or.inr ⟨60, 219, 292, 365, by decide, by decide, by decide, by decide, rfl, by decide⟩⟩

/-- Scaled quotient weight `q_i = 60 / m` when `d = m * p` (`m ∈ {1..5}`), else `0`. -/
def qSlot (p d : Nat) : Nat :=
  if d = p then 60
  else if d = 2 * p then 30
  else if d = 3 * p then 20
  else if d = 4 * p then 15
  else if d = 5 * p then 12
  else 0

def nonPSlot (p d : Nat) : Nat :=
  if qSlot p d = 0 then d else 1

def flagSlot (p d : Nat) : Nat :=
  if qSlot p d = 0 then 1 else 0

private theorem nonPSlot_pos (p d : Nat) (hd : 0 < d) : 0 < nonPSlot p d := by
  unfold nonPSlot; split <;> omega

private theorem nonPSlot_of_qSlot_zero {p d : Nat} (h : qSlot p d = 0) : nonPSlot p d = d := by
  unfold nonPSlot; simp [h]

private theorem flagSlot_of_qSlot_ne_zero {p d : Nat} (h : qSlot p d ≠ 0) : flagSlot p d = 0 := by
  unfold flagSlot; simp [h]

private theorem dvd_sub_mul_of_cancel {p N Q F : Nat}
    (hcanc : 120 * N = Q * N + 60 * p * F) : p ∣ (120 - Q) * N := by
  refine ⟨60 * F, ?_⟩
  have hcomm : 60 * p * F = p * (60 * F) := by grind
  rw [Nat.sub_mul]
  rw [hcomm] at hcanc
  omega

private theorem slot_identity (p d : Nat) (hp : IsPrimeNat p) (hd0 : 0 < d) (hd6 : d < 6 * p) :
    ¬ (p ∣ nonPSlot p d) ∧
    d * (qSlot p d * nonPSlot p d + 60 * p * flagSlot p d) = 60 * p * nonPSlot p d := by
  have hp2 := hp.1
  by_cases h1 : d = p
  · subst h1
    simp [qSlot, nonPSlot, flagSlot]
    exact ⟨by omega, by grind⟩
  · by_cases h2 : d = 2 * p
    · subst h2
      have hne1 : 2 * p ≠ p := by omega
      simp [qSlot, nonPSlot, flagSlot, hne1]
      exact ⟨by omega, by grind⟩
    · by_cases h3 : d = 3 * p
      · subst h3
        have hne1 : 3 * p ≠ p := by omega
        have hne2 : 3 * p ≠ 2 * p := by omega
        simp [qSlot, nonPSlot, flagSlot, hne1, hne2]
        exact ⟨by omega, by grind⟩
      · by_cases h4 : d = 4 * p
        · subst h4
          have hne1 : 4 * p ≠ p := by omega
          have hne2 : 4 * p ≠ 2 * p := by omega
          have hne3 : 4 * p ≠ 3 * p := by omega
          simp [qSlot, nonPSlot, flagSlot, hne1, hne2, hne3]
          exact ⟨by omega, by grind⟩
        · by_cases h5 : d = 5 * p
          · subst h5
            have hne1 : 5 * p ≠ p := by omega
            have hne2 : 5 * p ≠ 2 * p := by omega
            have hne3 : 5 * p ≠ 3 * p := by omega
            have hne4 : 5 * p ≠ 4 * p := by omega
            simp [qSlot, nonPSlot, flagSlot, hne1, hne2, hne3, hne4]
            exact ⟨by omega, by grind⟩
          · have hq0 : qSlot p d = 0 := by simp [qSlot, h1, h2, h3, h4, h5]
            simp [nonPSlot, flagSlot, hq0]
            refine ⟨?_, by grind⟩
            rintro ⟨m, rfl⟩
            have hm_bounds : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m := by omega
            rcases hm_bounds with rfl | rfl | rfl | rfl | rfl | rfl | hm6
            · omega
            · exact h1 (Nat.mul_one p)
            · exact h2 (Nat.mul_comm p 2)
            · exact h3 (Nat.mul_comm p 3)
            · exact h4 (Nat.mul_comm p 4)
            · exact h5 (Nat.mul_comm p 5)
            · have hge : 6 * p ≤ p * m := by
                rw [Nat.mul_comm 6 p]
                exact Nat.mul_le_mul_left p hm6
              omega

private theorem qSlot_injective (p d1 d2 : Nat) (hlt : d1 < d2) (hnz : qSlot p d1 ≠ 0) :
    qSlot p d1 ≠ qSlot p d2 := by
  have h1 : (qSlot p d1 = 60 ∧ d1 = p) ∨ (qSlot p d1 = 30 ∧ d1 = 2 * p) ∨
      (qSlot p d1 = 20 ∧ d1 = 3 * p) ∨ (qSlot p d1 = 15 ∧ d1 = 4 * p) ∨
      (qSlot p d1 = 12 ∧ d1 = 5 * p) := by
    unfold qSlot at hnz ⊢
    by_cases c1 : d1 = p
    · rw [ite_eq_left c1]; exact Or.inl ⟨rfl, c1⟩
    · by_cases c2 : d1 = 2 * p
      · rw [ite_eq_right c1, ite_eq_left c2]; exact Or.inr (Or.inl ⟨rfl, c2⟩)
      · by_cases c3 : d1 = 3 * p
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, c3⟩))
        · by_cases c4 : d1 = 4 * p
          · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c4⟩)))
          · by_cases c5 : d1 = 5 * p
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c5⟩)))
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5] at hnz
              exact False.elim (hnz rfl)
  have h2 : (qSlot p d2 = 60 ∧ d2 = p) ∨ (qSlot p d2 = 30 ∧ d2 = 2 * p) ∨
      (qSlot p d2 = 20 ∧ d2 = 3 * p) ∨ (qSlot p d2 = 15 ∧ d2 = 4 * p) ∨
      (qSlot p d2 = 12 ∧ d2 = 5 * p) ∨ qSlot p d2 = 0 := by
    unfold qSlot
    by_cases c1 : d2 = p
    · rw [ite_eq_left c1]; exact Or.inl ⟨rfl, c1⟩
    · by_cases c2 : d2 = 2 * p
      · rw [ite_eq_right c1, ite_eq_left c2]; exact Or.inr (Or.inl ⟨rfl, c2⟩)
      · by_cases c3 : d2 = 3 * p
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, c3⟩))
        · by_cases c4 : d2 = 4 * p
          · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c4⟩)))
          · by_cases c5 : d2 = 5 * p
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c5⟩))))
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases h1 with ⟨e1, r1⟩ | ⟨e1, r1⟩ | ⟨e1, r1⟩ | ⟨e1, r1⟩ | ⟨e1, r1⟩ <;>
  rcases h2 with ⟨e2, r2⟩ | ⟨e2, r2⟩ | ⟨e2, r2⟩ | ⟨e2, r2⟩ | ⟨e2, r2⟩ | e2 <;>
  omega

def validQCode : Fin 6 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 60
  | ⟨2, _⟩ => 30
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 15
  | ⟨5, _⟩ => 12

private theorem qSlot_to_code (p d : Nat) : ∃ c : Fin 6, qSlot p d = validQCode c := by
  unfold qSlot
  split
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · split
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · split
      · exact ⟨⟨3, by decide⟩, rfl⟩
      · split
        · exact ⟨⟨4, by decide⟩, rfl⟩
        · split
          · exact ⟨⟨5, by decide⟩, rfl⟩
          · exact ⟨⟨0, by decide⟩, rfl⟩

private def isAllowedRem (r : Nat) : Bool :=
  r == 10 || (r == 15 || (r == 18 || (r == 25 || (r == 28 || (r == 30 || (r == 33 || (r == 40 ||
  (r == 45 || (r == 48 || (r == 55 || (r == 58 || (r == 60 || (r == 63 || (r == 70 || (r == 73 ||
  (r == 75 || (r == 78 || (r == 85 || (r == 88 || (r == 90 || (r == 93 || (r == 100 ||
  (r == 105 || r == 108)))))))))))))))))))))))

private theorem four_codes_no_120 (c1 c2 c3 c4 : Fin 6) :
    (validQCode c1 ≠ 0 → validQCode c1 ≠ validQCode c2 ∧ validQCode c1 ≠ validQCode c3 ∧ validQCode c1 ≠ validQCode c4) →
    (validQCode c2 ≠ 0 → validQCode c2 ≠ validQCode c3 ∧ validQCode c2 ≠ validQCode c4) →
    (validQCode c3 ≠ 0 → validQCode c3 ≠ validQCode c4) →
    validQCode c1 + validQCode c2 + validQCode c3 + validQCode c4 ≠ 120 := by
  revert c1 c2 c3 c4
  decide

private def checkThreeCodesBool (c1 c2 c3 c4 : Fin 6) : Bool :=
  let q1 := validQCode c1
  let q2 := validQCode c2
  let q3 := validQCode c3
  let q4 := validQCode c4
  let s := q1 + q2 + q3 + q4
  (q1 != 0 && (q2 != 0 && (q3 != 0 && q4 != 0))) ||
  ((q1 != 0 && (q1 == q2 || (q1 == q3 || q1 == q4))) ||
  ((q2 != 0 && (q2 == q3 || q2 == q4)) ||
  ((q3 != 0 && q3 == q4) ||
  (Nat.ble 120 s ||
  ((s == 0) ||
  isAllowedRem (120 - s))))))

private theorem checkThreeCodesBool_all (c1 : Fin 6) :
    ∀ c2 c3 c4 : Fin 6, checkThreeCodesBool c1 c2 c3 c4 = true := by
  match c1 with
  | ⟨0, _⟩ => decide +revert
  | ⟨1, _⟩ => decide +revert
  | ⟨2, _⟩ => decide +revert
  | ⟨3, _⟩ => decide +revert
  | ⟨4, _⟩ => decide +revert
  | ⟨5, _⟩ => decide +revert
  | ⟨n + 6, h⟩ => omega

private theorem three_nonzero_codes_rem_in_list (c1 c2 c3 c4 : Fin 6)
    (hz : validQCode c1 = 0 ∨ validQCode c2 = 0 ∨ validQCode c3 = 0 ∨ validQCode c4 = 0)
    (h1 : validQCode c1 ≠ 0 → validQCode c1 ≠ validQCode c2 ∧ validQCode c1 ≠ validQCode c3 ∧ validQCode c1 ≠ validQCode c4)
    (h2 : validQCode c2 ≠ 0 → validQCode c2 ≠ validQCode c3 ∧ validQCode c2 ≠ validQCode c4)
    (h3 : validQCode c3 ≠ 0 → validQCode c3 ≠ validQCode c4)
    (hlt : validQCode c1 + validQCode c2 + validQCode c3 + validQCode c4 < 120)
    (hgt : 0 < validQCode c1 + validQCode c2 + validQCode c3 + validQCode c4) :
    isAllowedRem (120 - (validQCode c1 + validQCode c2 + validQCode c3 + validQCode c4)) = true := by
  have hchk := checkThreeCodesBool_all c1 c2 c3 c4
  unfold checkThreeCodesBool at hchk
  dsimp only at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.ble_eq] at hchk
  rcases hchk with ⟨nz1, nz2, nz3, nz4⟩ | ⟨nz1, eq12 | eq13 | eq14⟩ | ⟨nz2, eq23 | eq24⟩ | ⟨nz3, eq34⟩ | hge120 | heq0 | hok
  · rcases hz with h | h | h | h <;> contradiction
  · exact False.elim ((h1 nz1).1 eq12)
  · exact False.elim ((h1 nz1).2.1 eq13)
  · exact False.elim ((h1 nz1).2.2 eq14)
  · exact False.elim ((h2 nz2).1 eq23)
  · exact False.elim ((h2 nz2).2 eq24)
  · exact False.elim ((h3 nz3) eq34)
  · omega
  · omega
  · exact hok

private theorem prime_dvd_allowed_rem_is_exception (p r : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hr : isAllowedRem r = true) (hdvd : p ∣ r) : IsRhindExceptionPrime p := by
  by_cases hp3_eq : p = 3
  · exact Or.inl hp3_eq
  · by_cases hp5_eq : p = 5
    · exact Or.inr (Or.inl hp5_eq)
    · by_cases hp7_eq : p = 7
      · exact Or.inr (Or.inr (Or.inl hp7_eq))
      · have hnd3 : p % 3 ≠ 0 := by
          intro hm; rcases hp.2 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
        have hnd5 : p % 5 ≠ 0 := by
          intro hm; rcases hp.2 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
        have hnd7 : p % 7 ≠ 0 := by
          intro hm; rcases hp.2 7 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
        have hr_pos_le : 0 < r ∧ r ≤ 108 := by
          simp only [isAllowedRem, Bool.or_eq_true, beq_iff_eq] at hr
          omega
        have hle : p ≤ 108 := Nat.le_trans (Nat.le_of_dvd hr_pos_le.1 hdvd) hr_pos_le.2
        have hp3 : 3 ≤ p := by have := hp.1; omega
        have hcheck : ∀ p' : Fin 109, 3 ≤ p'.1 → p'.1 % 2 = 1 →
            p'.1 % 3 ≠ 0 → p'.1 % 5 ≠ 0 → p'.1 % 7 ≠ 0 →
            r % p'.1 = 0 →
            (p'.1 = 3 ∨ p'.1 = 5 ∨ p'.1 = 7 ∨ p'.1 = 11 ∨ p'.1 = 13 ∨
             p'.1 = 17 ∨ p'.1 = 29 ∨ p'.1 = 31 ∨ p'.1 = 73) := by
          simp only [isAllowedRem, Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hcheck ⟨p, by omega⟩ hp3 hodd hnd3 hnd5 hnd7 (Nat.mod_eq_zero_of_dvd hdvd)

/-- **Pillar B Main Theorem (Rhind `2/p` Universal Four-Term `6p` Barrier & 9-Prime Exception Classification):**
    For EVERY odd prime `p` in `Nat`, `2/p` admits a `<= 4`-term distinct unit-fraction
    representation with maximum denominator `< 6 * p` if and only if
    `p ∈ {3, 5, 7, 11, 13, 17, 29, 31, 73}`. -/
theorem rhind_four_term_lt_6p_iff (p : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1) :
    (∃ M : Nat, M < 6 * p ∧ IsUnitFracLe4 p M) ↔ IsRhindExceptionPrime p := by
  constructor
  · rintro ⟨M, hM6, hrep⟩
    have hp_ge2 : 2 ≤ p := hp.1
    have hp_pos : 0 < p := by omega
    rcases hrep with (⟨hM0, h1⟩ | ⟨d1, d2, hd1, hd12, rfl, h2⟩ | ⟨d1, d2, d3, hd1, hd12, hd23, rfl, h3⟩) |
        ⟨d1, d2, d3, d4, hd1, hd12, hd23, hd34, rfl, h4⟩
    · -- k = 1: 2 * M = p contradicts p odd!
      omega
    · -- k = 2: 2 * d1 * d2 = p * (d2 + d1) with d1 < d2 < 6*p
      obtain ⟨hnp1, hs1⟩ := slot_identity p d1 hp hd1 (by omega)
      obtain ⟨hnp2, hs2⟩ := slot_identity p d2 hp (by omega) hM6
      let q1 := qSlot p d1; let q2 := qSlot p d2
      let n1 := nonPSlot p d1; let n2 := nonPSlot p d2
      let f1 := flagSlot p d1; let f2 := flagSlot p d2
      let N := n1 * n2
      have hmul : (d1 * d2) * (120 * N) =
          (d1 * d2) * ((q1 + q2) * N + 60 * p * (f1 * n2 + f2 * n1)) := by
        have e1 : d1 * (q1 * n1 * n2 + 60 * p * f1 * n2) = 60 * p * N := by
          calc d1 * (q1 * n1 * n2 + 60 * p * f1 * n2)
            _ = d1 * (q1 * n1 + 60 * p * f1) * n2 := by grind
            _ = 60 * p * n1 * n2 := by rw [hs1]
            _ = 60 * p * N := by grind
        have e2 : d2 * (q2 * n2 * n1 + 60 * p * f2 * n1) = 60 * p * N := by
          calc d2 * (q2 * n2 * n1 + 60 * p * f2 * n1)
            _ = d2 * (q2 * n2 + 60 * p * f2) * n1 := by grind
            _ = 60 * p * n2 * n1 := by rw [hs2]
            _ = 60 * p * N := by grind
        exact (calc (d1 * d2) * ((q1 + q2) * N + 60 * p * (f1 * n2 + f2 * n1))
          _ = d2 * (d1 * (q1 * n1 * n2 + 60 * p * f1 * n2)) +
              d1 * (d2 * (q2 * n2 * n1 + 60 * p * f2 * n1)) := by dsimp [N]; grind
          _ = d2 * (60 * p * N) + d1 * (60 * p * N) := by rw [e1, e2]
          _ = p * (d2 + d1) * (60 * N) := by grind
          _ = (2 * d1 * d2) * (60 * N) := by rw [← h2]
          _ = (d1 * d2) * (120 * N) := by grind).symm
      have hd12_pos : 0 < d1 * d2 := Nat.mul_pos hd1 (by omega)
      have hcanc := Nat.eq_of_mul_eq_mul_left hd12_pos hmul
      have hN_pos : 0 < N := Nat.mul_pos (nonPSlot_pos p d1 hd1) (nonPSlot_pos p d2 (by omega))
      have hnot_pN : ¬ (p ∣ N) := by
        intro hdiv
        rcases prime_dvd_mul hp hdiv with h | h
        · exact hnp1 h
        · exact hnp2 h
      have hq_pos : 0 < q1 + q2 := by
        by_cases hqz : q1 + q2 = 0
        · exfalso
          have hpd : p ∣ 2 * (d1 * d2) := ⟨d2 + d1, by grind⟩
          rcases prime_dvd_mul hp hpd with hp2 | hpd12
          · have := Nat.le_of_dvd (by decide) hp2; omega
          · rcases prime_dvd_mul hp hpd12 with hd1p | hd2p
            · have hq10 : qSlot p d1 = 0 := by dsimp [q1, q2] at hqz; omega
              rw [nonPSlot_of_qSlot_zero hq10] at hnp1
              exact hnp1 hd1p
            · have hq20 : qSlot p d2 = 0 := by dsimp [q1, q2] at hqz; omega
              rw [nonPSlot_of_qSlot_zero hq20] at hnp2
              exact hnp2 hd2p
        · omega
      obtain ⟨c1, hc1⟩ : ∃ c, q1 = validQCode c := qSlot_to_code p d1
      obtain ⟨c2, hc2⟩ : ∃ c, q2 = validQCode c := qSlot_to_code p d2
      have hinj : q1 ≠ 0 → q1 ≠ q2 := qSlot_injective p d1 d2 hd12
      have hq_lt : q1 + q2 < 120 := by
        have hle : (q1 + q2) * N ≤ 120 * N := by omega
        have hle120 : q1 + q2 ≤ 120 := Nat.le_of_mul_le_mul_right hle hN_pos
        have hne120 : q1 + q2 ≠ 120 := by
          have := four_codes_no_120 c1 c2 ⟨0, by decide⟩ ⟨0, by decide⟩
            (fun h => ⟨by rw [← hc1, ← hc2]; exact hinj (by rwa [hc1]), h, h⟩)
            (fun h => ⟨h, h⟩) (fun h => absurd rfl h)
          rw [hc1, hc2]; simpa [validQCode] using this
        omega
      have hrem_in : isAllowedRem (120 - (q1 + q2)) = true := by
        have := three_nonzero_codes_rem_in_list c1 c2 ⟨0, by decide⟩ ⟨0, by decide⟩
          (Or.inr (Or.inr (Or.inl rfl)))
          (fun h => ⟨by rw [← hc1, ← hc2]; exact hinj (by rwa [hc1]), h, h⟩)
          (fun h => ⟨h, h⟩) (fun h => absurd rfl h)
          (by rw [← hc1, ← hc2]; simpa [validQCode] using hq_lt)
          (by rw [← hc1, ← hc2]; simpa [validQCode] using hq_pos)
        rw [hc1, hc2]; simpa [validQCode] using this
      have hpdvd_prod : p ∣ (120 - (q1 + q2)) * N := dvd_sub_mul_of_cancel hcanc
      rcases prime_dvd_mul hp hpdvd_prod with hpr | hpN
      · exact prime_dvd_allowed_rem_is_exception p _ hp hodd hrem_in hpr
      · exact False.elim (hnot_pN hpN)
    · -- k = 3: 2 * d1 * d2 * d3 = p * (d2*d3 + d1*d3 + d1*d2)
      obtain ⟨hnp1, hs1⟩ := slot_identity p d1 hp hd1 (by omega)
      obtain ⟨hnp2, hs2⟩ := slot_identity p d2 hp (by omega) (by omega)
      obtain ⟨hnp3, hs3⟩ := slot_identity p d3 hp (by omega) hM6
      let q1 := qSlot p d1; let q2 := qSlot p d2; let q3 := qSlot p d3
      let n1 := nonPSlot p d1; let n2 := nonPSlot p d2; let n3 := nonPSlot p d3
      let f1 := flagSlot p d1; let f2 := flagSlot p d2; let f3 := flagSlot p d3
      let N := n1 * n2 * n3
      have hmul : (d1 * d2 * d3) * (120 * N) =
          (d1 * d2 * d3) * ((q1 + q2 + q3) * N + 60 * p * (f1 * n2 * n3 + f2 * n1 * n3 + f3 * n1 * n2)) := by
        have e1 : d1 * (q1 * N + 60 * p * f1 * n2 * n3) = 60 * p * N := by
          calc d1 * (q1 * N + 60 * p * f1 * n2 * n3)
            _ = d1 * (q1 * n1 + 60 * p * f1) * (n2 * n3) := by dsimp [N]; grind
            _ = (60 * p * n1) * (n2 * n3) := by rw [hs1]
            _ = 60 * p * N := by dsimp [N]; grind
        have e2 : d2 * (q2 * N + 60 * p * f2 * n1 * n3) = 60 * p * N := by
          calc d2 * (q2 * N + 60 * p * f2 * n1 * n3)
            _ = d2 * (q2 * n2 + 60 * p * f2) * (n1 * n3) := by dsimp [N]; grind
            _ = (60 * p * n2) * (n1 * n3) := by rw [hs2]
            _ = 60 * p * N := by dsimp [N]; grind
        have e3 : d3 * (q3 * N + 60 * p * f3 * n1 * n2) = 60 * p * N := by
          calc d3 * (q3 * N + 60 * p * f3 * n1 * n2)
            _ = d3 * (q3 * n3 + 60 * p * f3) * (n1 * n2) := by dsimp [N]; grind
            _ = (60 * p * n3) * (n1 * n2) := by rw [hs3]
            _ = 60 * p * N := by dsimp [N]; grind
        exact (calc (d1 * d2 * d3) * ((q1 + q2 + q3) * N + 60 * p * (f1 * n2 * n3 + f2 * n1 * n3 + f3 * n1 * n2))
          _ = (d2 * d3) * (d1 * (q1 * N + 60 * p * f1 * n2 * n3)) +
              (d1 * d3) * (d2 * (q2 * N + 60 * p * f2 * n1 * n3)) +
              (d1 * d2) * (d3 * (q3 * N + 60 * p * f3 * n1 * n2)) := by grind
          _ = (d2 * d3) * (60 * p * N) + (d1 * d3) * (60 * p * N) + (d1 * d2) * (60 * p * N) := by rw [e1, e2, e3]
          _ = p * (d2 * d3 + d1 * d3 + d1 * d2) * (60 * N) := by grind
          _ = (2 * d1 * d2 * d3) * (60 * N) := by rw [← h3]
          _ = (d1 * d2 * d3) * (120 * N) := by grind).symm
      have hd_pos : 0 < d1 * d2 * d3 := Nat.mul_pos (Nat.mul_pos hd1 (by omega)) (by omega)
      have hcanc := Nat.eq_of_mul_eq_mul_left hd_pos hmul
      have hN_pos : 0 < N :=
        Nat.mul_pos (Nat.mul_pos (nonPSlot_pos p d1 hd1) (nonPSlot_pos p d2 (by omega)))
          (nonPSlot_pos p d3 (by omega))
      have hnot_pN : ¬ (p ∣ N) := by
        intro hdiv
        rcases prime_dvd_mul hp hdiv with h12 | h3'
        · rcases prime_dvd_mul hp h12 with h1' | h2'
          · exact hnp1 h1'
          · exact hnp2 h2'
        · exact hnp3 h3'
      have hq_pos : 0 < q1 + q2 + q3 := by
        by_cases hqz : q1 + q2 + q3 = 0
        · exfalso
          have hpd : p ∣ 2 * (d1 * (d2 * d3)) := ⟨d2 * d3 + d1 * d3 + d1 * d2, by grind⟩
          rcases prime_dvd_mul hp hpd with hp2 | hd123
          · have := Nat.le_of_dvd (by decide) hp2; omega
          · rcases prime_dvd_mul hp hd123 with hd1p | hd23p
            · have hq10 : qSlot p d1 = 0 := by dsimp [q1, q2, q3] at hqz; omega
              rw [nonPSlot_of_qSlot_zero hq10] at hnp1; exact hnp1 hd1p
            · rcases prime_dvd_mul hp hd23p with hd2p | hd3p
              · have hq20 : qSlot p d2 = 0 := by dsimp [q1, q2, q3] at hqz; omega
                rw [nonPSlot_of_qSlot_zero hq20] at hnp2; exact hnp2 hd2p
              · have hq30 : qSlot p d3 = 0 := by dsimp [q1, q2, q3] at hqz; omega
                rw [nonPSlot_of_qSlot_zero hq30] at hnp3; exact hnp3 hd3p
        · omega
      obtain ⟨c1, hc1⟩ : ∃ c, q1 = validQCode c := qSlot_to_code p d1
      obtain ⟨c2, hc2⟩ : ∃ c, q2 = validQCode c := qSlot_to_code p d2
      obtain ⟨c3, hc3⟩ : ∃ c, q3 = validQCode c := qSlot_to_code p d3
      have hinj12 : q1 ≠ 0 → q1 ≠ q2 := qSlot_injective p d1 d2 hd12
      have hinj13 : q1 ≠ 0 → q1 ≠ q3 := qSlot_injective p d1 d3 (Nat.lt_trans hd12 hd23)
      have hinj23 : q2 ≠ 0 → q2 ≠ q3 := qSlot_injective p d2 d3 hd23
      have hq_lt : q1 + q2 + q3 < 120 := by
        have hle : (q1 + q2 + q3) * N ≤ 120 * N := by omega
        have hle120 : q1 + q2 + q3 ≤ 120 := Nat.le_of_mul_le_mul_right hle hN_pos
        have hne120 : q1 + q2 + q3 ≠ 120 := by
          have := four_codes_no_120 c1 c2 c3 ⟨0, by decide⟩
            (fun h => ⟨by rw [← hc1, ← hc2]; exact hinj12 (by rwa [hc1]),
                       by rw [← hc1, ← hc3]; exact hinj13 (by rwa [hc1]), h⟩)
            (fun h => ⟨by rw [← hc2, ← hc3]; exact hinj23 (by rwa [hc2]), h⟩)
            (fun h => h)
          rw [hc1, hc2, hc3]; simpa [validQCode] using this
        omega
      have hrem_in : isAllowedRem (120 - (q1 + q2 + q3)) = true := by
        have := three_nonzero_codes_rem_in_list c1 c2 c3 ⟨0, by decide⟩
          (Or.inr (Or.inr (Or.inr rfl)))
          (fun h => ⟨by rw [← hc1, ← hc2]; exact hinj12 (by rwa [hc1]),
                     by rw [← hc1, ← hc3]; exact hinj13 (by rwa [hc1]), h⟩)
          (fun h => ⟨by rw [← hc2, ← hc3]; exact hinj23 (by rwa [hc2]), h⟩)
          (fun h => h)
          (by rw [← hc1, ← hc2, ← hc3]; simpa [validQCode] using hq_lt)
          (by rw [← hc1, ← hc2, ← hc3]; simpa [validQCode] using hq_pos)
        rw [hc1, hc2, hc3]; simpa [validQCode] using this
      have hpdvd_prod : p ∣ (120 - (q1 + q2 + q3)) * N := dvd_sub_mul_of_cancel hcanc
      rcases prime_dvd_mul hp hpdvd_prod with hpr | hpN
      · exact prime_dvd_allowed_rem_is_exception p _ hp hodd hrem_in hpr
      · exact False.elim (hnot_pN hpN)
    · -- k = 4: 2 * d1 * d2 * d3 * d4 = p * (...)
      obtain ⟨hnp1, hs1⟩ := slot_identity p d1 hp hd1 (by omega)
      obtain ⟨hnp2, hs2⟩ := slot_identity p d2 hp (by omega) (by omega)
      obtain ⟨hnp3, hs3⟩ := slot_identity p d3 hp (by omega) (by omega)
      obtain ⟨hnp4, hs4⟩ := slot_identity p d4 hp (by omega) hM6
      let q1 := qSlot p d1; let q2 := qSlot p d2; let q3 := qSlot p d3; let q4 := qSlot p d4
      let n1 := nonPSlot p d1; let n2 := nonPSlot p d2; let n3 := nonPSlot p d3; let n4 := nonPSlot p d4
      let f1 := flagSlot p d1; let f2 := flagSlot p d2; let f3 := flagSlot p d3; let f4 := flagSlot p d4
      let N := n1 * n2 * n3 * n4
      have hmul : (d1 * d2 * d3 * d4) * (120 * N) =
          (d1 * d2 * d3 * d4) * ((q1 + q2 + q3 + q4) * N +
            60 * p * (f1 * n2 * n3 * n4 + f2 * n1 * n3 * n4 + f3 * n1 * n2 * n4 + f4 * n1 * n2 * n3)) := by
        have e1 : d1 * (q1 * N + 60 * p * f1 * n2 * n3 * n4) = 60 * p * N := by
          calc d1 * (q1 * N + 60 * p * f1 * n2 * n3 * n4)
            _ = d1 * (q1 * n1 + 60 * p * f1) * (n2 * n3 * n4) := by dsimp [N]; grind
            _ = (60 * p * n1) * (n2 * n3 * n4) := by rw [hs1]
            _ = 60 * p * N := by dsimp [N]; grind
        have e2 : d2 * (q2 * N + 60 * p * f2 * n1 * n3 * n4) = 60 * p * N := by
          calc d2 * (q2 * N + 60 * p * f2 * n1 * n3 * n4)
            _ = d2 * (q2 * n2 + 60 * p * f2) * (n1 * n3 * n4) := by dsimp [N]; grind
            _ = (60 * p * n2) * (n1 * n3 * n4) := by rw [hs2]
            _ = 60 * p * N := by dsimp [N]; grind
        have e3 : d3 * (q3 * N + 60 * p * f3 * n1 * n2 * n4) = 60 * p * N := by
          calc d3 * (q3 * N + 60 * p * f3 * n1 * n2 * n4)
            _ = d3 * (q3 * n3 + 60 * p * f3) * (n1 * n2 * n4) := by dsimp [N]; grind
            _ = (60 * p * n3) * (n1 * n2 * n4) := by rw [hs3]
            _ = 60 * p * N := by dsimp [N]; grind
        have e4 : d4 * (q4 * N + 60 * p * f4 * n1 * n2 * n3) = 60 * p * N := by
          calc d4 * (q4 * N + 60 * p * f4 * n1 * n2 * n3)
            _ = d4 * (q4 * n4 + 60 * p * f4) * (n1 * n2 * n3) := by dsimp [N]; grind
            _ = (60 * p * n4) * (n1 * n2 * n3) := by rw [hs4]
            _ = 60 * p * N := by dsimp [N]; grind
        exact (calc (d1 * d2 * d3 * d4) * ((q1 + q2 + q3 + q4) * N +
              60 * p * (f1 * n2 * n3 * n4 + f2 * n1 * n3 * n4 + f3 * n1 * n2 * n4 + f4 * n1 * n2 * n3))
          _ = (d2 * d3 * d4) * (d1 * (q1 * N + 60 * p * f1 * n2 * n3 * n4)) +
              (d1 * d3 * d4) * (d2 * (q2 * N + 60 * p * f2 * n1 * n3 * n4)) +
              (d1 * d2 * d4) * (d3 * (q3 * N + 60 * p * f3 * n1 * n2 * n4)) +
              (d1 * d2 * d3) * (d4 * (q4 * N + 60 * p * f4 * n1 * n2 * n3)) := by grind
          _ = (d2 * d3 * d4) * (60 * p * N) + (d1 * d3 * d4) * (60 * p * N) +
              (d1 * d2 * d4) * (60 * p * N) + (d1 * d2 * d3) * (60 * p * N) := by rw [e1, e2, e3, e4]
          _ = p * (d2 * d3 * d4 + d1 * d3 * d4 + d1 * d2 * d4 + d1 * d2 * d3) * (60 * N) := by grind
          _ = (2 * d1 * d2 * d3 * d4) * (60 * N) := by rw [← h4]
          _ = (d1 * d2 * d3 * d4) * (120 * N) := by grind).symm
      have hd_pos : 0 < d1 * d2 * d3 * d4 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 (by omega)) (by omega)) (by omega)
      have hcanc := Nat.eq_of_mul_eq_mul_left hd_pos hmul
      have hN_pos : 0 < N :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (nonPSlot_pos p d1 hd1) (nonPSlot_pos p d2 (by omega)))
          (nonPSlot_pos p d3 (by omega))) (nonPSlot_pos p d4 (by omega))
      have hnot_pN : ¬ (p ∣ N) := by
        intro hdiv
        rcases prime_dvd_mul hp hdiv with h123 | h4'
        · rcases prime_dvd_mul hp h123 with h12 | h3'
          · rcases prime_dvd_mul hp h12 with h1' | h2'
            · exact hnp1 h1'
            · exact hnp2 h2'
          · exact hnp3 h3'
        · exact hnp4 h4'
      have hq_pos : 0 < q1 + q2 + q3 + q4 := by
        by_cases hqz : q1 + q2 + q3 + q4 = 0
        · exfalso
          have hpd : p ∣ 2 * (d1 * (d2 * (d3 * d4))) :=
            ⟨d2 * d3 * d4 + d1 * d3 * d4 + d1 * d2 * d4 + d1 * d2 * d3, by grind⟩
          rcases prime_dvd_mul hp hpd with hp2 | hd1234
          · have := Nat.le_of_dvd (by decide) hp2; omega
          · rcases prime_dvd_mul hp hd1234 with hd1p | hd234
            · have hq10 : qSlot p d1 = 0 := by dsimp [q1, q2, q3, q4] at hqz; omega
              rw [nonPSlot_of_qSlot_zero hq10] at hnp1; exact hnp1 hd1p
            · rcases prime_dvd_mul hp hd234 with hd2p | hd34p
              · have hq20 : qSlot p d2 = 0 := by dsimp [q1, q2, q3, q4] at hqz; omega
                rw [nonPSlot_of_qSlot_zero hq20] at hnp2; exact hnp2 hd2p
              · rcases prime_dvd_mul hp hd34p with hd3p | hd4p
                · have hq30 : qSlot p d3 = 0 := by dsimp [q1, q2, q3, q4] at hqz; omega
                  rw [nonPSlot_of_qSlot_zero hq30] at hnp3; exact hnp3 hd3p
                · have hq40 : qSlot p d4 = 0 := by dsimp [q1, q2, q3, q4] at hqz; omega
                  rw [nonPSlot_of_qSlot_zero hq40] at hnp4; exact hnp4 hd4p
        · omega
      obtain ⟨c1, hc1⟩ : ∃ c, q1 = validQCode c := qSlot_to_code p d1
      obtain ⟨c2, hc2⟩ : ∃ c, q2 = validQCode c := qSlot_to_code p d2
      obtain ⟨c3, hc3⟩ : ∃ c, q3 = validQCode c := qSlot_to_code p d3
      obtain ⟨c4, hc4⟩ : ∃ c, q4 = validQCode c := qSlot_to_code p d4
      have hinj12 : q1 ≠ 0 → q1 ≠ q2 := qSlot_injective p d1 d2 hd12
      have hinj13 : q1 ≠ 0 → q1 ≠ q3 := qSlot_injective p d1 d3 (Nat.lt_trans hd12 hd23)
      have hinj14 : q1 ≠ 0 → q1 ≠ q4 := qSlot_injective p d1 d4 (Nat.lt_trans (Nat.lt_trans hd12 hd23) hd34)
      have hinj23 : q2 ≠ 0 → q2 ≠ q3 := qSlot_injective p d2 d3 hd23
      have hinj24 : q2 ≠ 0 → q2 ≠ q4 := qSlot_injective p d2 d4 (Nat.lt_trans hd23 hd34)
      have hinj34 : q3 ≠ 0 → q3 ≠ q4 := qSlot_injective p d3 d4 hd34
      have hno120 : q1 + q2 + q3 + q4 ≠ 120 := by
        have := four_codes_no_120 c1 c2 c3 c4
          (fun h => ⟨by rw [← hc1, ← hc2]; exact hinj12 (by rwa [hc1]),
                     by rw [← hc1, ← hc3]; exact hinj13 (by rwa [hc1]),
                     by rw [← hc1, ← hc4]; exact hinj14 (by rwa [hc1])⟩)
          (fun h => ⟨by rw [← hc2, ← hc3]; exact hinj23 (by rwa [hc2]),
                     by rw [← hc2, ← hc4]; exact hinj24 (by rwa [hc2])⟩)
          (fun h => by rw [← hc3, ← hc4]; exact hinj34 (by rwa [hc3]))
        rwa [← hc1, ← hc2, ← hc3, ← hc4] at this
      have hone_zero : q1 = 0 ∨ q2 = 0 ∨ q3 = 0 ∨ q4 = 0 := by
        by_cases hz1 : q1 = 0
        · exact Or.inl hz1
        · by_cases hz2 : q2 = 0
          · exact Or.inr (Or.inl hz2)
          · by_cases hz3 : q3 = 0
            · exact Or.inr (Or.inr (Or.inl hz3))
            · by_cases hz4 : q4 = 0
              · exact Or.inr (Or.inr (Or.inr hz4))
              · exfalso
                have hf1 : f1 = 0 := flagSlot_of_qSlot_ne_zero hz1
                have hf2 : f2 = 0 := flagSlot_of_qSlot_ne_zero hz2
                have hf3 : f3 = 0 := flagSlot_of_qSlot_ne_zero hz3
                have hf4 : f4 = 0 := flagSlot_of_qSlot_ne_zero hz4
                rw [hf1, hf2, hf3, hf4] at hcanc
                simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at hcanc
                have heq120 := Nat.eq_of_mul_eq_mul_right hN_pos hcanc.symm
                exact hno120 heq120
      have hq_lt : q1 + q2 + q3 + q4 < 120 := by
        have hle : (q1 + q2 + q3 + q4) * N ≤ 120 * N := by omega
        have hle120 : q1 + q2 + q3 + q4 ≤ 120 := Nat.le_of_mul_le_mul_right hle hN_pos
        omega
      have hrem_in : isAllowedRem (120 - (q1 + q2 + q3 + q4)) = true := by
        have := three_nonzero_codes_rem_in_list c1 c2 c3 c4
          (by rwa [← hc1, ← hc2, ← hc3, ← hc4])
          (fun h => ⟨by rw [← hc1, ← hc2]; exact hinj12 (by rwa [hc1]),
                     by rw [← hc1, ← hc3]; exact hinj13 (by rwa [hc1]),
                     by rw [← hc1, ← hc4]; exact hinj14 (by rwa [hc1])⟩)
          (fun h => ⟨by rw [← hc2, ← hc3]; exact hinj23 (by rwa [hc2]),
                     by rw [← hc2, ← hc4]; exact hinj24 (by rwa [hc2])⟩)
          (fun h => by rw [← hc3, ← hc4]; exact hinj34 (by rwa [hc3]))
          (by rwa [← hc1, ← hc2, ← hc3, ← hc4])
          (by rwa [← hc1, ← hc2, ← hc3, ← hc4])
        rwa [← hc1, ← hc2, ← hc3, ← hc4] at this
      have hpdvd_prod : p ∣ (120 - (q1 + q2 + q3 + q4)) * N := dvd_sub_mul_of_cancel hcanc
      rcases prime_dvd_mul hp hpdvd_prod with hpr | hpN
      · exact prime_dvd_allowed_rem_is_exception p _ hp hodd hrem_in hpr
      · exact False.elim (hnot_pN hpN)
  · exact rhind_exception_primes_lt_6p p

/-- Explicit corollary: every odd prime `p > 73` satisfies the exact `6 * p` four-term barrier. -/
theorem rhind_all_primes_gt_73_barrier_6p (p M : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hgt : 73 < p) (hrep : IsUnitFracLe4 p M) : 6 * p ≤ M := by
  by_cases hlt : M < 6 * p
  · have hex := (rhind_four_term_lt_6p_iff p hp hodd).mp ⟨M, hlt, hrep⟩
    unfold IsRhindExceptionPrime at hex
    omega
  · omega

/-- Explicit corollary: Rhind Papyrus `p = 19` and `p = 101` hit the exact `6 * p` barrier. -/
theorem rhind_p19_and_p101_barrier (M19 M101 : Nat)
    (h19 : IsUnitFracLe4 19 M19) (h101 : IsUnitFracLe4 101 M101) :
    114 ≤ M19 ∧ 606 ≤ M101 := by
  have hp19 : IsPrimeNat 19 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have hle : d ≤ 19 := Nat.le_of_dvd (by decide) hd
    have hmod : 19 % d = 0 := Nat.mod_eq_zero_of_dvd hd
    have hfin : ∀ x : Fin 20, 19 % x.1 = 0 → x.1 = 1 ∨ x.1 = 19 := by decide
    exact hfin ⟨d, by omega⟩ hmod
  have hp101 : IsPrimeNat 101 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have hle : d ≤ 101 := Nat.le_of_dvd (by decide) hd
    have hmod : 101 % d = 0 := Nat.mod_eq_zero_of_dvd hd
    have hfin : ∀ x : Fin 102, 101 % x.1 = 0 → x.1 = 1 ∨ x.1 = 101 := by decide
    exact hfin ⟨d, by omega⟩ hmod
  constructor
  · by_cases hlt : M19 < 6 * 19
    · have hex := (rhind_four_term_lt_6p_iff 19 hp19 rfl).mp ⟨M19, hlt, h19⟩
      unfold IsRhindExceptionPrime at hex; omega
    · omega
  · exact rhind_all_primes_gt_73_barrier_6p 101 M101 hp101 rfl (by decide) h101

private theorem cube_lt_two_sq_of_bound {p M : Nat} (hp : 0 < p) (hb : p * (p + 1) ≤ 2 * M) :
    p * p * p < 2 * (M * M) := by
  have hsq : (p * (p + 1)) * (p * (p + 1)) ≤ (2 * M) * (2 * M) := Nat.mul_le_mul hb hb
  have h2p : 2 * p < (p + 1) * (p + 1) := by
    have hexp : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by grind
    omega
  have hcube : 2 * (p * p * p) < (p * (p + 1)) * (p * (p + 1)) := by
    have hmul : (p * p) * (2 * p) < (p * p) * ((p + 1) * (p + 1)) :=
      Nat.mul_lt_mul_of_pos_left h2p (Nat.mul_pos hp hp)
    have he1 : 2 * (p * p * p) = (p * p) * (2 * p) := by grind
    have he2 : (p * (p + 1)) * (p * (p + 1)) = (p * p) * ((p + 1) * (p + 1)) := by grind
    omega
  have h4M : (2 * M) * (2 * M) = 4 * (M * M) := by grind
  omega

/-- **Universal Three-Term Super-Linear Lower Bound (`2 * M^2 > p^3`):**
    For EVERY odd prime `p >= 3` and EVERY `<= 3`-term distinct unit-fraction representation
    of `2 / p`, the maximum denominator `M` satisfies `p^3 < 2 * M^2` (`M > p * sqrt(p/2)`),
    proving `<= 3` terms cannot sustain `O(p)` denominators as `p -> infinity`. -/
theorem rhind_three_term_superlinear_lb (p M : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hrep : IsUnitFracLe3 p M) : p * p * p < 2 * (M * M) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hp0 : 0 < p := by omega
  rcases hrep with ⟨_, h1⟩ | ⟨d1, d2, hd1, hd12, rfl, h2⟩ | ⟨d1, d2, d3, hd1, hd12, hd23, rfl, h3⟩
  · omega
  · -- k = 2: one of d1, d2 is m * p, giving 2*m - 1 >= p => M >= m*p >= p*(p+1)/2
    have hpd : p ∣ 2 * (d1 * d2) := ⟨d2 + d1, by grind⟩
    have hp_d12 : p ∣ d1 ∨ p ∣ d2 := by
      rcases prime_dvd_mul hp hpd with hp2 | h12
      · have := Nat.le_of_dvd (by decide) hp2; omega
      · exact prime_dvd_mul hp h12
    by_cases hdiv1 : p ∣ d1
    · obtain ⟨m1, rfl⟩ := hdiv1
      have hm1_pos : 0 < m1 := by cases m1 with | zero => simp at hd1 | succ _ => omega
      by_cases hdiv2 : p ∣ d2
      · obtain ⟨m2, rfl⟩ := hdiv2
        have hm12 : m1 < m2 := by
          by_cases hge : m2 ≤ m1
          · have := Nat.mul_le_mul_left p hge; omega
          · omega
        have hcanc : (2 * (m1 * m2)) * (p * p) = (m2 + m1) * (p * p) := by grind
        have heq := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp0 hp0) hcanc
        have hgt : m2 + m1 < 2 * (m1 * m2) := by
          have hsum_le : 1 * m2 + m1 * 2 ≤ m1 * m2 + m1 * m2 :=
            Nat.add_le_add (Nat.mul_le_mul_right m2 hm1_pos) (Nat.mul_le_mul_left m1 (by omega))
          have h2 : 2 * (m1 * m2) = m1 * m2 + m1 * m2 := by grind
          omega
        omega
      · have heq : (2 * m1) * d2 = d2 + m1 * p := by
          have hcanc : p * ((2 * m1) * d2) = p * (d2 + m1 * p) := by grind
          exact Nat.eq_of_mul_eq_mul_left hp0 hcanc
        have hrel : (2 * m1 - 1) * d2 = m1 * p := by
          rw [Nat.sub_mul, Nat.one_mul]; omega
        have hpd_2m : p ∣ (2 * m1 - 1) * d2 := ⟨m1, by rw [hrel, Nat.mul_comm]⟩
        rcases prime_dvd_mul hp hpd_2m with hpm | hpd2
        · have hge_p : p ≤ 2 * m1 - 1 := Nat.le_of_dvd (by omega) hpm
          have h2d2 : p * (p + 1) ≤ 2 * d2 := by
            have h1 : p * (p + 1) ≤ p * (2 * m1) := Nat.mul_le_mul_left p (by omega)
            have h2 : 2 * (p * m1) < 2 * d2 := Nat.mul_lt_mul_of_pos_left hd12 (by decide)
            have h3 : p * (2 * m1) = 2 * (p * m1) := by grind
            omega
          exact cube_lt_two_sq_of_bound hp0 h2d2
        · exact False.elim (hdiv2 hpd2)
    · have hdiv2 : p ∣ d2 := by rcases hp_d12 with h | h; exact False.elim (hdiv1 h); exact h
      obtain ⟨m2, h_d2⟩ := hdiv2
      have hm2_pos : 0 < m2 := by
        cases m2 with | zero => rw [Nat.mul_zero] at h_d2; omega | succ _ => omega
      have heq : (2 * m2) * d1 = m2 * p + d1 := by
        have hcanc : p * ((2 * m2) * d1) = p * (m2 * p + d1) := by grind
        exact Nat.eq_of_mul_eq_mul_left hp0 hcanc
      have hrel : (2 * m2 - 1) * d1 = m2 * p := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      have hpd_2m : p ∣ (2 * m2 - 1) * d1 := ⟨m2, by rw [hrel, Nat.mul_comm]⟩
      rcases prime_dvd_mul hp hpd_2m with hpm | hpd1
      · have hge_p : p ≤ 2 * m2 - 1 := Nat.le_of_dvd (by omega) hpm
        have h2d2 : p * (p + 1) ≤ 2 * d2 := by
          have h1 : p * (p + 1) ≤ p * (2 * m2) := Nat.mul_le_mul_left p (by omega)
          have h2 : p * (2 * m2) = 2 * d2 := by rw [h_d2]; grind
          omega
        exact cube_lt_two_sq_of_bound hp0 h2d2
      · exact False.elim (hdiv1 hpd1)
  · -- k = 3: split by subset of {d1, d2, d3} divisible by p (1 or 2 multiples of p)
    have hpd : p ∣ 2 * (d1 * (d2 * d3)) := ⟨d2 * d3 + d1 * d3 + d1 * d2, by grind⟩
    have hat_least_one : p ∣ d1 ∨ p ∣ d2 ∨ p ∣ d3 := by
      rcases prime_dvd_mul hp hpd with hp2 | h123
      · have := Nat.le_of_dvd (by decide) hp2; omega
      · rcases prime_dvd_mul hp h123 with h1 | h23
        · exact Or.inl h1
        · exact Or.inr (prime_dvd_mul hp h23)
    -- Helper 1: 1 multiple of p (`d_a = m * p`, `¬ p | u`, `¬ p | v`) => `p <= 2*m - 1`
    have one_mult : ∀ (m u v : Nat), 0 < m → ¬ (p ∣ u) → ¬ (p ∣ v) →
        2 * (m * p) * u * v = p * (u * v + (m * p) * v + (m * p) * u) →
        m * p ≤ d3 → p * p * p < 2 * (d3 * d3) := by
      intro m u v hm hnu hnv heq hle3
      have heq' : (2 * m) * (u * v) = u * v + p * (m * (v + u)) := by
        have hcanc : p * ((2 * m) * (u * v)) = p * (u * v + p * (m * (v + u))) := by grind
        exact Nat.eq_of_mul_eq_mul_left hp0 hcanc
      have hsub : (2 * m - 1) * (u * v) = p * (m * (v + u)) := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      have hdvd : p ∣ (2 * m - 1) * (u * v) := ⟨m * (v + u), hsub⟩
      rcases prime_dvd_mul hp hdvd with hpm | hpuv
      · have hge : p ≤ 2 * m - 1 := Nat.le_of_dvd (by omega) hpm
        have h2d3 : p * (p + 1) ≤ 2 * d3 := by
          have h1 : p * (p + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p (by omega)
          have h2 : 2 * (m * p) ≤ 2 * d3 := Nat.mul_le_mul_left 2 hle3
          have h3 : p * (2 * m) = 2 * (m * p) := by grind
          omega
        exact cube_lt_two_sq_of_bound hp0 h2d3
      · rcases prime_dvd_mul hp hpuv with hpu | hpv
        · exact False.elim (hnu hpu)
        · exact False.elim (hnv hpv)
    -- Helper 2: 2 multiples of p (`m1 * p < m2 * p`, `¬ p | u`) => `p <= 2*m1*m2 - m1 - m2 < 2*m2^2`
    have two_mult : ∀ (m1 m2 u : Nat), 0 < m1 → m1 < m2 → ¬ (p ∣ u) →
        2 * (m1 * p) * (m2 * p) * u = p * ((m2 * p) * u + (m1 * p) * u + (m1 * p) * (m2 * p)) →
        m2 * p ≤ d3 → p * p * p < 2 * (d3 * d3) := by
      intro m1 m2 u hm1 hm12 hnu heq hle3
      have heq' : (2 * (m1 * m2)) * u = (m2 + m1) * u + p * (m1 * m2) := by
        have hcanc : (p * p) * ((2 * (m1 * m2)) * u) =
            (p * p) * ((m2 + m1) * u + p * (m1 * m2)) := by grind
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp0 hp0) hcanc
      have hpos_diff : m2 + m1 < 2 * (m1 * m2) := by
        have h1 : 1 * m2 + m1 * 2 ≤ m1 * m2 + m1 * m2 :=
          Nat.add_le_add (Nat.mul_le_mul_right m2 hm1) (Nat.mul_le_mul_left m1 (by omega))
        have h2 : 2 * (m1 * m2) = m1 * m2 + m1 * m2 := by grind
        omega
      have hsub : (2 * (m1 * m2) - (m2 + m1)) * u = p * (m1 * m2) := by
        rw [Nat.sub_mul]; omega
      have hdvd : p ∣ (2 * (m1 * m2) - (m2 + m1)) * u := ⟨m1 * m2, hsub⟩
      rcases prime_dvd_mul hp hdvd with hpm | hpu
      · have hge : p ≤ 2 * (m1 * m2) - (m2 + m1) := Nat.le_of_dvd (by omega) hpm
        have hlt_2sq : p < 2 * (m2 * m2) := by
          have h1 : (m1 + 1) * m2 ≤ m2 * m2 := Nat.mul_le_mul_right m2 (by omega)
          have h2 : (m1 + 1) * m2 = m1 * m2 + m2 := by grind
          omega
        have hmul_p2 : p * (p * p) < 2 * (m2 * m2) * (p * p) :=
          Nat.mul_lt_mul_of_pos_right hlt_2sq (Nat.mul_pos hp0 hp0)
        have hd3_sq : (m2 * p) * (m2 * p) ≤ d3 * d3 := Nat.mul_le_mul hle3 hle3
        have hd3_2 : 2 * ((m2 * p) * (m2 * p)) ≤ 2 * (d3 * d3) := Nat.mul_le_mul_left 2 hd3_sq
        have he1 : p * (p * p) = p * p * p := by grind
        have he2 : 2 * (m2 * m2) * (p * p) = 2 * ((m2 * p) * (m2 * p)) := by grind
        omega
      · exact False.elim (hnu hpu)
    by_cases hdiv1 : p ∣ d1
    · obtain ⟨m1, hm1_eq⟩ := hdiv1
      have hm1 : 0 < m1 := by cases m1 with | zero => simp at hm1_eq; omega | succ _ => omega
      have hp_m1 : d1 = m1 * p := by rw [hm1_eq, Nat.mul_comm]
      by_cases hdiv2 : p ∣ d2
      · obtain ⟨m2, hm2_eq⟩ := hdiv2
        have hp_m2 : d2 = m2 * p := by rw [hm2_eq, Nat.mul_comm]
        have hm12 : m1 < m2 := by
          by_cases hge : m2 ≤ m1
          · have := Nat.mul_le_mul_right p hge; omega
          · omega
        by_cases hdiv3 : p ∣ d3
        · -- All 3 divisible by p: 2*m1*m2*m3 = m2*m3 + m1*m3 + m1*m2 -> impossible for 1 <= m1 < m2 < m3!
          obtain ⟨m3, hm3_eq⟩ := hdiv3
          have hp_m3 : d3 = m3 * p := by rw [hm3_eq, Nat.mul_comm]
          have hm23 : m2 < m3 := by
            by_cases hge : m3 ≤ m2
            · have := Nat.mul_le_mul_right p hge; omega
            · omega
          have hcanc : (p * p * p) * (2 * (m1 * (m2 * m3))) =
              (p * p * p) * (m2 * m3 + m1 * m3 + m1 * m2) := by
            rw [hp_m1, hp_m2, hp_m3] at h3; grind
          have heq_m := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0) hcanc
          by_cases hm1_1 : m1 = 1
          · subst hm1_1
            simp only [Nat.one_mul] at heq_m
            by_cases hm2_2 : m2 = 2
            · subst hm2_2; omega
            · have hm2_3 : 3 ≤ m2 := by omega
              have h1 : 3 * m3 ≤ m2 * m3 := Nat.mul_le_mul_right m3 hm2_3
              have h2 : m2 * 4 ≤ m2 * m3 := Nat.mul_le_mul_left m2 (by omega)
              omega
          · have hm1_2 : 2 ≤ m1 := by omega
            have h1 : 2 * (m2 * m3) ≤ m1 * (m2 * m3) := Nat.mul_le_mul_right (m2 * m3) hm1_2
            have h2 : 3 * (m1 * m3) ≤ m1 * (m2 * m3) := by
              have h2' := Nat.mul_le_mul_right (m1 * m3) (by omega : 3 ≤ m2)
              have he : m2 * (m1 * m3) = m1 * (m2 * m3) := by grind
              omega
            have h3' : 4 * (m1 * m2) ≤ m1 * (m2 * m3) := by
              have h3'' := Nat.mul_le_mul_right (m1 * m2) (by omega : 4 ≤ m3)
              have he : m3 * (m1 * m2) = m1 * (m2 * m3) := by grind
              omega
            have hpos12 : 0 < m1 * m2 := Nat.mul_pos hm1 (by omega)
            omega
        · exact two_mult m1 m2 d3 hm1 hm12 hdiv3 (by rw [← hp_m1, ← hp_m2]; grind) (by rw [← hp_m2]; omega)
      · by_cases hdiv3 : p ∣ d3
        · obtain ⟨m3, hm3_eq⟩ := hdiv3
          have hp_m3 : d3 = m3 * p := by rw [hm3_eq, Nat.mul_comm]
          have hm13 : m1 < m3 := by
            by_cases hge : m3 ≤ m1
            · have := Nat.mul_le_mul_right p hge; omega
            · omega
          exact two_mult m1 m3 d2 hm1 hm13 hdiv2 (by rw [← hp_m1, ← hp_m3]; grind) (by rw [← hp_m3]; exact Nat.le_refl d3)
        · exact one_mult m1 d2 d3 hm1 hdiv2 hdiv3 (by rw [← hp_m1]; grind) (by rw [← hp_m1]; omega)
    · by_cases hdiv2 : p ∣ d2
      · obtain ⟨m2, hm2_eq⟩ := hdiv2
        have hp_m2 : d2 = m2 * p := by rw [hm2_eq, Nat.mul_comm]
        have hm2 : 0 < m2 := by cases m2 with | zero => simp at hp_m2; omega | succ _ => omega
        by_cases hdiv3 : p ∣ d3
        · obtain ⟨m3, hm3_eq⟩ := hdiv3
          have hp_m3 : d3 = m3 * p := by rw [hm3_eq, Nat.mul_comm]
          have hm23 : m2 < m3 := by
            by_cases hge : m3 ≤ m2
            · have := Nat.mul_le_mul_right p hge; omega
            · omega
          exact two_mult m2 m3 d1 hm2 hm23 hdiv1 (by rw [← hp_m2, ← hp_m3]; grind) (by rw [← hp_m3]; exact Nat.le_refl d3)
        · exact one_mult m2 d1 d3 hm2 hdiv1 hdiv3 (by rw [← hp_m2]; grind) (by rw [← hp_m2]; omega)
      · have hdiv3 : p ∣ d3 := by
          rcases hat_least_one with h | h | h
          · exact False.elim (hdiv1 h)
          · exact False.elim (hdiv2 h)
          · exact h
        obtain ⟨m3, hm3_eq⟩ := hdiv3
        have hp_m3 : d3 = m3 * p := by rw [hm3_eq, Nat.mul_comm]
        have hm3 : 0 < m3 := by cases m3 with | zero => simp at hp_m3; omega | succ _ => omega
        exact one_mult m3 d1 d2 hm3 hdiv1 hdiv2 (by rw [← hp_m3]; grind) (by rw [← hp_m3]; exact Nat.le_refl d3)

/-- Exact 2-term semiprime divisor classification: for odd primes `p < q`, any divisor
    `u < p * q` of `p^2 * q^2` lies in `{1, p, q, p^2}`. -/
theorem semiprime_sq_divisors_lt {p q u : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hpq : p < q) (hu0 : 0 < u) (hult : u < p * q) (hdvd : u ∣ (p * p) * (q * q)) :
    u = 1 ∨ u = p ∨ u = q ∨ u = p * p := by
  have hp_ne_q : p ≠ q := by omega
  by_cases hpu : p ∣ u
  · obtain ⟨u1, rfl⟩ := hpu
    have hu1_0 : 0 < u1 := by cases u1 with | zero => simp at hu0 | succ _ => omega
    have hnq : ¬ (q ∣ u1) := by
      rintro ⟨u2, rfl⟩
      have hu2_1 : 1 ≤ u2 := by cases u2 with | zero => simp at hu1_0 | succ _ => omega
      have : p * q * 1 ≤ p * (q * u2) := by
        have := Nat.mul_le_mul_left (p * q) hu2_1; grind
      omega
    have hcop_q : Nat.gcd q u1 = 1 := by
      rcases hq.2 _ (Nat.gcd_dvd_left q u1) with h1 | hqe
      · exact h1
      · exfalso; apply hnq; rw [← hqe]; exact Nat.gcd_dvd_right q u1
    have hcop_u1_q : Nat.gcd u1 q = 1 := by rw [Nat.gcd_comm]; exact hcop_q
    obtain ⟨w, hw⟩ := hdvd
    have hu1_dvd : u1 ∣ (p * q) * q := by
      refine ⟨w, ?_⟩
      have hc : p * ((p * q) * q) = p * (u1 * w) := by grind
      exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hc
    have hu1_pq : u1 ∣ (p * q) := nat_coprime_dvd_of_dvd_mul hcop_u1_q hu1_dvd
    have hu1_p : u1 ∣ p := nat_coprime_dvd_of_dvd_mul hcop_u1_q hu1_pq
    rcases hp.2 u1 hu1_p with rfl | rfl
    · exact Or.inr (Or.inl (Nat.mul_one p))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have hcop_p : Nat.gcd p u = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p u) with h1 | hpe
      · exact h1
      · exfalso; apply hpu; rw [← hpe]; exact Nat.gcd_dvd_right p u
    have hcop_up : Nat.gcd u p = 1 := by rw [Nat.gcd_comm]; exact hcop_p
    have hu_pq2 : u ∣ (q * q * p) :=
      nat_coprime_dvd_of_dvd_mul hcop_up (by
        have he : (p * p) * (q * q) = (q * q * p) * p := by grind
        rwa [← he])
    have hu_q2 : u ∣ (q * q) := nat_coprime_dvd_of_dvd_mul hcop_up hu_pq2
    by_cases hqu : q ∣ u
    · obtain ⟨u1, rfl⟩ := hqu
      obtain ⟨w, hw⟩ := hu_q2
      have hu1_q : u1 ∣ q := ⟨w, Nat.eq_of_mul_eq_mul_left (by have := hq.1; omega) (by grind)⟩
      rcases hq.2 u1 hu1_q with h1 | hqe
      · rw [h1]; exact Or.inr (Or.inr (Or.inl (Nat.mul_one q)))
      · exfalso
        rw [hqe] at hult
        have : p * q < q * q := Nat.mul_lt_mul_of_pos_right hpq (by have := hq.1; omega)
        omega
    · have hcop_q : Nat.gcd q u = 1 := by
        rcases hq.2 _ (Nat.gcd_dvd_left q u) with h1 | hqe
        · exact h1
        · exfalso; apply hqu; rw [← hqe]; exact Nat.gcd_dvd_right q u
      have hcop_uq : Nat.gcd u q = 1 := by rw [Nat.gcd_comm]; exact hcop_q
      have hu_q : u ∣ q := nat_coprime_dvd_of_dvd_mul hcop_uq hu_q2
      have hu_1 : u ∣ 1 := nat_coprime_dvd_of_dvd_mul hcop_uq (by simpa using hu_q)
      exact Or.inl (Nat.eq_one_of_dvd_one hu_1)

/-- **Exact Semiprime Two-Term Trichotomy (`q < p^2` vs `p^2 < q`):**
    For odd primes `p < q`, every 2-term decomposition `2 / (p * q) = 1 / x + 1 / y` (`0 < x < y`)
    has `2 * y >= q * (p + q)` when `q < p^2` (balanced regime, attained by RMP `35, 91` and beating
    RMP table-reuse on `55, 77, 95`) and `2 * y >= p * q * (p + 1)` when `p^2 < q`. -/
theorem rhind_semiprime_two_term_trichotomy (p q x y : Nat) (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hpq : p < q)
    (hx : 0 < x) (hxy : x < y) (heq : 2 * x * y = (p * q) * (x + y)) :
    (q < p * p → q * (p + q) ≤ 2 * y) ∧ (p * p < q → p * q * (p + 1) ≤ 2 * y) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hq0 : 0 < q := by have := hq.1; omega
  have hn_lt_2x : p * q < 2 * x := by
    by_cases hle : 2 * x ≤ p * q
    · have h1 : (2 * x) * y ≤ (p * q) * y := Nat.mul_le_mul_right y hle
      have h2 : (p * q) * y < (p * q) * (x + y) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hp0 hq0)
      have heq' : (2 * x) * y = (p * q) * (x + y) := by grind
      omega
    · omega
  have h2x_lt_2n : x < p * q := by
    by_cases hge : p * q ≤ x
    · have h1 : (p * q) * x ≤ x * x := Nat.mul_le_mul_right x hge
      have h2 : x * x < x * y := Nat.mul_lt_mul_of_pos_left hxy hx
      have h3 : (p * q) * y ≤ x * y := Nat.mul_le_mul_right y hge
      have heq' : 2 * (x * y) = (p * q) * x + (p * q) * y := by grind
      omega
    · omega
  have hu0 : 0 < 2 * x - p * q := by omega
  have hult : 2 * x - p * q < p * q := by omega
  have huv : (2 * x - p * q) * (2 * y - p * q) = (p * p) * (q * q) := by
    have h1 : (2 * x - p * q) * (2 * y - p * q) =
        (2 * x - p * q) * (2 * y) - (2 * x - p * q) * (p * q) := Nat.mul_sub _ _ _
    have h2 : (2 * x - p * q) * (2 * y) = 2 * (2 * x * y) - 2 * ((p * q) * y) := by rw [Nat.sub_mul]; grind
    have h3 : (2 * x - p * q) * (p * q) = 2 * ((p * q) * x) - (p * q) * (p * q) := by rw [Nat.sub_mul]; grind
    have hle1 : 2 * ((p * q) * y) ≤ 2 * (2 * x * y) := by
      have hm := Nat.mul_le_mul_right (2 * y) (Nat.le_of_lt hn_lt_2x)
      have e1 : (p * q) * (2 * y) = 2 * ((p * q) * y) := by grind
      have e2 : (2 * x) * (2 * y) = 2 * (2 * x * y) := by grind
      omega
    have hle2 : (p * q) * (p * q) ≤ 2 * ((p * q) * x) := by
      have hm := Nat.mul_le_mul_right (p * q) (Nat.le_of_lt hn_lt_2x)
      have e1 : (2 * x) * (p * q) = 2 * ((p * q) * x) := by grind
      omega
    have h4 : 2 * (2 * x * y) = 2 * ((p * q) * x) + 2 * ((p * q) * y) := by grind
    have hnn : (p * q) * (p * q) = (p * p) * (q * q) := by grind
    omega
  have hdivs := semiprime_sq_divisors_lt hp hq hpq hu0 hult ⟨2 * y - p * q, huv.symm⟩
  constructor
  · intro hq_lt_p2
    have hu_le : 2 * x - p * q ≤ p * p := by
      rcases hdivs with h_eq | h_eq | h_eq | h_eq
      · have : 1 ≤ p * p := Nat.mul_pos hp0 hp0; omega
      · have : p ≤ p * p := Nat.le_mul_of_pos_right p hp0; omega
      · omega
      · omega
    have hv_ge : q * q ≤ 2 * y - p * q := by
      by_cases hlt : 2 * y - p * q < q * q
      · have h1 : (2 * x - p * q) * (2 * y - p * q) ≤ (p * p) * (2 * y - p * q) :=
          Nat.mul_le_mul_right _ hu_le
        have h2 : (p * p) * (2 * y - p * q) < (p * p) * (q * q) :=
          Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hp0 hp0)
        omega
      · omega
    have h2y : 2 * y = p * q + (2 * y - p * q) := by omega
    have hexp : q * (p + q) = p * q + q * q := by grind
    omega
  · intro hp2_lt_q
    have hu_le : 2 * x - p * q ≤ q := by
      rcases hdivs with h_eq | h_eq | h_eq | h_eq <;> omega
    have hv_ge : p * p * q ≤ 2 * y - p * q := by
      by_cases hlt : 2 * y - p * q < p * p * q
      · have h1 : (2 * x - p * q) * (2 * y - p * q) ≤ q * (2 * y - p * q) :=
          Nat.mul_le_mul_right _ hu_le
        have h2 : q * (2 * y - p * q) < q * (p * p * q) :=
          Nat.mul_lt_mul_of_pos_left hlt hq0
        have he : q * (p * p * q) = (p * p) * (q * q) := by grind
        omega
      · omega
    have h2y : 2 * y = p * q + (2 * y - p * q) := by omega
    have hexp : p * q * (p + 1) = p * q + p * p * q := by grind
    omega

/-- Attested constructive attainment of the balanced semiprime bound `y = q * (p + q) / 2`
    whenever `p, q` are odd (certified on RMP `n = 35 = 5*7` -> `(30, 42)` and `n = 91 = 7*13` -> `(70, 130)`). -/
theorem rhind_semiprime_balanced_witness (p q : Nat) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) :
    let x := p * (p + q) / 2
    let y := q * (p + q) / 2
    2 * x * y = (p * q) * (x + y) := by
  let k := (p + q) / 2
  have hpk : p + q = 2 * k := by omega
  have hx : p * (p + q) / 2 = p * k := by
    rw [hpk]
    have he : p * (2 * k) = 2 * (p * k) := by grind
    rw [he]
    exact Nat.mul_div_right (p * k) (by decide)
  have hy : q * (p + q) / 2 = q * k := by
    rw [hpk]
    have he : q * (2 * k) = 2 * (q * k) := by grind
    rw [he]
    exact Nat.mul_div_right (q * k) (by decide)
  dsimp only
  rw [hx, hy]
  grind


/-! ## Pillar C: Đại Thành / MMP #14 / BM 85194 Frustum Covariance, `8/13` Sagitta Crossover & Lập Thành `Q0.16` -/

/-- Cleared-by-`12` exact bilinear rectangular-frustum / wedge volume (`12 * V_exact`),
    unifying Đại Thành Toán Pháp *phương đình / sô đồng* and Moscow Papyrus #14 (`a_i = b_i`). -/
def V12Exact (a1 b1 a2 b2 h : Int) : Int :=
  2 * h * ((2 * a1 + a2) * b1 + (2 * a2 + a1) * b2)

/-- Cleared-by-`12` Babylonian midsection frustum approximation (`12 * V_mid`). -/
def V12Mid (a1 b1 a2 b2 h : Int) : Int :=
  3 * h * (a1 + a2) * (b1 + b2)

/-- Cleared-by-`12` Babylonian end-area average approximation (`12 * V_end`). -/
def V12End (a1 b1 a2 b2 h : Int) : Int :=
  6 * h * (a1 * b1 + a2 * b2)

/-- Universal bilinear frustum midsection covariance identity:
    `12 * (V_exact - V_mid) = h * (a2 - a1) * (b2 - b1)`. -/
theorem frustum_mid_covariance_identity (a1 b1 a2 b2 h : Int) :
    V12Exact a1 b1 a2 b2 h - V12Mid a1 b1 a2 b2 h = h * (a2 - a1) * (b2 - b1) := by
  unfold V12Exact V12Mid
  grind

/-- Universal bilinear frustum end-average covariance identity:
    `12 * (V_end - V_exact) = 2 * h * (a2 - a1) * (b2 - b1)`. -/
theorem frustum_end_covariance_identity (a1 b1 a2 b2 h : Int) :
    V12End a1 b1 a2 b2 h - V12Exact a1 b1 a2 b2 h = 2 * h * (a2 - a1) * (b2 - b1) := by
  unfold V12End V12Exact
  grind

/-- Universal `2 : 1` Babylonian / Cavalieri–Simpson frustum weighting identity:
    `2 * V_mid + V_end = 3 * V_exact` identically over `Int`. -/
theorem frustum_cavalieri_two_to_one (a1 b1 a2 b2 h : Int) :
    2 * V12Mid a1 b1 a2 b2 h + V12End a1 b1 a2 b2 h = 3 * V12Exact a1 b1 a2 b2 h := by
  unfold V12Mid V12End V12Exact
  grind

/-- Specialization to Moscow Mathematical Papyrus Problem #14 (`a1 = b1 = a`, `a2 = b2 = b`),
    plus exact MMP #14 evaluation `h = 6, a = 2, b = 4 -> V_exact = 56` (`V12Exact = 672`). -/
theorem mmp14_square_frustum_specialization (a b h : Int) :
    V12Exact a a b b h = 4 * h * (a * a + a * b + b * b) ∧
    V12Exact 2 2 4 4 6 = 12 * 56 := by
  unfold V12Exact
  exact ⟨by grind, by decide⟩

/-- Saddle-wedge / antiprism sign-reversal theorem: when `h > 0`, `a2 > a1`, and `b2 < b1`,
    the midsection approximation strictly OVERESTIMATES the exact volume (`V12Exact < V12Mid`),
    reversing the tapered-frustum inequality! -/
theorem frustum_saddle_wedge_sign_flip (a1 b1 a2 b2 h : Int)
    (hh : 0 < h) (ha : a1 < a2) (hb : b2 < b1) :
    V12Exact a1 b1 a2 b2 h < V12Mid a1 b1 a2 b2 h := by
  have hid := frustum_mid_covariance_identity a1 b1 a2 b2 h
  have hpos1 : 0 < h * (a2 - a1) := Int.mul_pos hh (by omega)
  have hneg : h * (a2 - a1) * (b2 - b1) < 0 := Int.mul_neg_of_pos_of_neg hpos1 (by omega)
  omega

/-- Exact Đại Thành Toán Pháp circular-segment sagitta rod formula vs Archimedes parabolic area:
    on any circle `c^2 = 4 * v * (2 * R - v)` with `v > 0` and `c > 0`,
    `(c * v + v^2) / 2 = (2 / 3) * c * v` (cleared: `3 * (c * v + v^2) = 4 * c * v`)
    holds if and only if `13 * v = 8 * R` (`v / R = 8 / 13`). -/
theorem daithanh_archimedes_crossover_8_13 (c v R : Int) (hv : 0 < v) (hc : 0 < c)
    (hcirc : c * c = 4 * v * (2 * R - v)) :
    (3 * (c * v + v * v) = 4 * c * v) ↔ (13 * v = 8 * R) := by
  constructor
  · intro heq
    have hcv : v * (3 * v - c) = 0 := by grind
    have hc3 : c = 3 * v := by
      rcases Int.mul_eq_zero.mp hcv with hv0 | hsub
      · omega
      · omega
    rw [hc3] at hcirc
    have hv_eq : v * (13 * v - 8 * R) = 0 := by grind
    rcases Int.mul_eq_zero.mp hv_eq with hv0 | h13
    · omega
    · omega
  · intro h13
    -- 8 * R = 13 * v => c^2 = 4 * v * (2*R - v) -> 4 * c^2 = 4 * (8*R*v - 4*v^2) = 4 * 9 * v^2 = (6*v)^2
    have h4c : (2 * c) * (2 * c) = (6 * v) * (6 * v) := by grind
    have hdiff : (2 * c - 6 * v) * (2 * c + 6 * v) = 0 := by grind
    rcases Int.mul_eq_zero.mp hdiff with h1 | h2
    · have hc3 : c = 3 * v := by omega
      rw [hc3]; grind
    · omega

/-- Universal strict rational dominance of Huygens's arc enclosure `(2/3)*c*v + v^3/(2*c)`
    over Đại Thành's `(c*v + v^2)/2`: cleared by `6 * c > 0`,
    `3 * c * (c * v + v^2) < 4 * c^2 * v + 3 * v^3` holds for ALL `v > 0` and `c : Int`! -/
theorem daithanh_strictly_lt_huygens (c v : Int) (hv : 0 < v) :
    3 * c * (c * v + v * v) < 4 * c * c * v + 3 * v * v * v := by
  have hsq1 : 0 ≤ (2 * c - 3 * v) * (2 * c - 3 * v) := by
    by_cases h : 0 ≤ 2 * c - 3 * v
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(2 * c - 3 * v) := by omega
      have := Int.mul_nonneg hn hn
      grind
  have hv2 : 0 < v * v := Int.mul_pos hv hv
  have h4 : 0 < 4 * ((4 * c * c * v + 3 * v * v * v) - 3 * c * (c * v + v * v)) := by
    have hid : 4 * ((4 * c * c * v + 3 * v * v * v) - 3 * c * (c * v + v * v)) =
        v * ((2 * c - 3 * v) * (2 * c - 3 * v) + 3 * (v * v)) := by grind
    rw [hid]
    exact Int.mul_pos hv (by omega)
  omega

/-- **Lập Thành Toán Pháp `Q0.16` Fixed-Point LUT Rounding Saturation Theorem (`k = 8`):**
    Comparing exact-node `C^2` linear-interpolation denominator `2^(2*k + 2)` on `1/x ∈ [1, 2)`
    against `Q0.16` half-ULP denominator `2^17`, interpolation error strictly exceeds `Q0.16`
    rounding iff `k <= 7`, and `Q0.16` rounding strictly dominates for all `k >= 8` (`>= 512` B). -/
theorem lapthanh_q16_rounding_crossover_k8 (k : Nat) :
    (k ≤ 7 → 2 ^ (2 * k + 2) < 2 ^ 17) ∧ (8 ≤ k → 2 ^ 17 < 2 ^ (2 * k + 2)) := by
  have hmono : ∀ a b : Nat, a < b → 2 ^ a < 2 ^ b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b' ih =>
      by_cases heq : a = b'
      · subst heq
        have hp : 0 < 2 ^ a := pow_pos_of_pos (by decide) a
        rw [Nat.pow_succ]; omega
      · have hlt' : a < b' := by omega
        have hp : 0 < 2 ^ b' := pow_pos_of_pos (by decide) b'
        have := ih hlt'
        rw [Nat.pow_succ]; omega
  exact ⟨fun hk => hmono _ _ (by omega), fun hk => hmono _ _ (by omega)⟩

end ToanRehNikkassu
