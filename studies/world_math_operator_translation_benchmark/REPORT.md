# Report: Conceptual Survival and Loss Across Five World Mathematical Traditions

Exact-arithmetic translation benchmark addressing
[issue #43](https://github.com/Foundation-0/bayt-al-hikma/issues/43)
(conceptual invariants and translation residuals across mathematical
traditions and languages). Refs #43.

## 1. Question and method

Issue #43 asks which distinctions are genuinely expression-specific and which
must survive in a language-independent representation. This study answers the
question empirically and exactly: it executes the bare operators of five
world-historical mathematical traditions in pure integer / rational
arithmetic (`int` and `fractions.Fraction` only), then re-executes each
operator under a naive modern textbook flattening (unsigned continued
fractions, unreduced cross-multiplication, rational Gaussian elimination,
Cardano's formula, decimal/binary positional notation, adjacency-dropping
register arithmetic, skip-dropping sowing) and measures the loss with exact
numbers.

The verifier certifies **10 core checks (C01..C10)** and **8 strict
adversarial traps (T01..T08)**. All arithmetic is exact: zero float literals,
zero `float()` calls, zero bare `assert`s (AST-verified), zero non-stdlib
imports. Results are byte-identical across
`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

## 2. Core checks: what survives and what is lost

### C01 - Bharatiya Ganita: Chakravala + Bhavana + Kuttaka vs unsigned CF

- Preserved (algebraic core): the fundamental Pell unit `x^2 - D y^2 = 1` is
  identical across all three solvers for `D in {61, 109, 181, 313}`
  (e.g. `D = 61`: `x = 1766319049`, 10 digits; `D = 109`: 15 digits).
  The Bhavana norm-composition law
  `(a1,b1,k1) * (a2,b2,k2) = (a1 b2 + a2 b1, b1 b2 + D a1 a2, k1 k2)`
  verifies exactly, and the Kuttaka pulverizer solves 4/4 classical linear
  Diophantine instances `a x - b y = c` with `0 <= x < b`.
- Lost (algorithmic): the Chakravala signed-minimal choice of `m`
  (minimizing `|m^2 - D|`) and the Bhavana shortcuts for
  `|k| in {1, 2, 4}` collapse under an unsigned continued-fraction
  presentation. Total step counts over the four discriminants:
  **unsigned CF 128, Chakravala pure 88, Chakravala + Bhavana 23**,
  an exact ratio of **128/23 (~5.57x)**. On `D = 61` alone the blowup is
  **22 vs 2 steps (11x)** (trap T01).

### C02 - Suanxue: Jiuzhang Fangcheng fraction-free elimination

- Preserved: the classic Chapter 8 Problem 1 grain-bundle system
  `[[3,2,1],[2,3,1],[1,2,3]] x = [39,34,26]` solves exactly to
  `(37/4, 17/4, 11/4)` with determinant 12, and a dense 5x5 prime-entry
  system recovers the exact integer solution `(1, -2, 3, -4, 5)` with
  determinant 5,296,736.
- Lost (algorithmic/representational): fraction-free Bareiss-Fangcheng
  pivot division keeps every intermediate an exactly-divisible integer.
  Dropping it costs: unreduced cross-multiplication inflates intermediates
  to **67 bits** (peak entry 83,377,484,295,840,956,416) versus **23 bits**
  (5,296,736) on the coefficient matrix, an exact blowup factor of
  **15,741,295,072,256 (~15.7 trillion)**; the verifier's augmented-system
  keys record 67 vs 25 bits. Naive rational (Q) elimination additionally
  manufactures denominators up to **5,711** where Fangcheng needs none
  (trap T02).

### C03 - Wasan: Seki 1683 resultant + Sangaku Descartes-Apollonian O(3,1;Z)

- Preserved: Seki's 5x5 Sylvester resultant satisfies the discriminant law
  `Res(f, f') = -a0 Disc(f)` exactly on three cubics (values -81, -400,
  5398) and collapses to exactly 0 on a shared root. The Sangaku
  Descartes-Apollonian reflection group preserves the Lorentz form:
  `S_i^2 = I`, `det S_i = -1`, `S_i^T J S_i = J`, and 40 distinct integer
  curvature quadruples reachable from `(-1, 2, 2, 3)` all satisfy
  Descartes' `Q(k) = (sum k)^2 - 2 sum k_i^2 = 0`.
- Lost (representational): perturbing one curvature breaks `Q = 0`
  (trap T03: perturbed quadruple gives `Q = -1`), and a single shared root
  kills the resultant (exactly 0), showing the invariant is sharp, not
  decorative.

### C04 - Riyaziyat / Hisab: al-Samaw'al Laurent inverse + Ibn al-Haytham power sums

- Preserved: al-Samaw'al's formal power-series inversion reproduces the
  Fibonacci coefficients of `1/(1 - x - x^2)` exactly mod `x^12`, and his
  historical Laurent division `(20x^2 + 30x) / (6x^2 + 12)` in `Q[[x^-1]]`
  re-multiplies to the exact dividend mod `u^8` (first terms
  `10/3, 5, -20/3, -10`). Ibn al-Haytham's telescoping identity
  `(n+1) S_k(n) = S_{k+1}(n) + sum_{p=1..n} S_k(p)` holds for all
  `k = 1..4`, `n = 1..10` (40/40 checks), and the closed form
  `S_4(n) = n(n+1)(2n+1)(3n^2+3n-1)/30` verifies for `n = 1..20`.
- Lost: none in the algebraic core; the representational point is that the
  Laurent ring `Q[x, x^-1]` keeps negative powers exact where a
  polynomial-only presentation cannot state the division at all.

### C05 - Omar Khayyam: conic-intersection cubics vs Cardano casus irreducibilis

- Preserved: for `x^3 - 3x - 1` (discriminant 81 > 0) an exact Sturm chain
  over `Q` counts **3 real roots, 1 positive**, and Khayyam's real
  parabola-hyperbola intersection brackets the positive root in the purely
  rational interval `[1879/1000, 47/25]`. For the reducible
  `x^3 - 7x + 6 = (x-1)(x-2)(x+3)`: 3 real roots, 2 positive.
- Lost (representational): Cardano's formula on the same cubics forces
  complex intermediates: the radicand `q^2/4 + p^3/27` is exactly
  **-3/4 < 0** (and **-100/27 < 0**) despite three real roots - the
classic *casus irreducibilis* (trap T04 certifies the negative radicand
  together with three sign changes proving three real roots). The
  geometric conic method never leaves the reals.

### C06 - Babylonian: 5-smooth base-60 lattice + Plimpton 322 vs decimal/binary

- Preserved: all 5 sampled Plimpton 322 generating pairs `(p, q)` yield
  exact Pythagorean triples `a^2 + b^2 = c^2` whose entries are 5-smooth,
  hence exactly representable as terminating base-60 reciprocals.
- Lost (representational): among denominators `<= 60`, terminating
  reciprocals number **26 in base-60, 12 in decimal, 6 in binary** -
  decimal retains only **6/13** of the base-60 lattice. 4 of the 5
  Plimpton triples lose decimal termination (their entries are divisible
  by 3), and 4 of 5 lose binary termination (trap T05: denominator 7
  fails base-60; denominator 3 survives base-60 but fails decimal).

### C07 - Andean Yupana: Zeckendorf representation + local stone-carry addition

- Preserved: every `n = 1..200` has a unique valid non-adjacent Fibonacci
  (Zeckendorf) representation, and pure local carry rules on the Fibonacci
  registers (merge adjacent stones `F_k + F_{k+1} -> F_{k+2}`; split
  duplicates) add 100/100 pairs exactly with no integer conversion.
- Lost (representational): dropping the non-adjacency convention destroys
  uniqueness - `[1,1,0]` and `[0,0,1]` both evaluate to 3 (trap T06).

### C08 - West African Oware-Ayo: Z/12Z sowing conservation

- Preserved: 48-seed conservation holds exactly through opening moves and
  captures; the origin-pit skip invariant places a 13-seed full-lap sow
from pit 0 exactly at pit 2 with pit 0 left empty; a capture-free two-seed
  chase under the mandatory-feeding rule returns to the start state with
  exact period **6** unlabeled / **12** labeled.
- Lost (algorithmic): omitting the origin-pit skip misplaces a 12-seed sow
  (lands on pit 0 instead of pit 1) (trap T07).

### C09 - Luchazi Sona: mirror-billiard monolinearity theorem

- Preserved: on every one of the 64 grids `1 <= m, n <= 8`, the exact
  45-degree mirror-billiard closed-curve count equals
  **`C(m, n) = gcd(m, n)`**, with total segment count exactly `4 m n`;
  43 of the 64 grids are monolinear (coprime `m, n`). Samples: 3x5 -> 1
  loop / 60 segments; 4x6 -> 2 loops / 96 segments; 5x7 -> 1 loop / 140
  segments.
- Lost (representational): non-coprime grids disconnect into exactly
  `gcd(m, n)` disjoint loops - 4x6 splits into 2, 6x9 into 3 (trap T08) -
  so any translation that assumes a single drawn line loses the gcd
  structure.

### C10 - Translation-invariance scoreboard (issue #43)

The scoreboard quantifies the study's answer to issue #43: **5/5 algebraic
core invariants survive translation unchanged (100%)**, while each
tradition carries an exact, measured algorithmic/representational loss
under naive flattening:

| Tradition | Core invariant survives | Exact loss metric | Loss ratio |
| :--- | :--- | :--- | :--- |
| Bharatiya Ganita Chakravala | yes | CF steps / Chakravala+Bhavana steps = 128/23 | 128/23 (~5.57x) |
| Suanxue Fangcheng / Wasan O(3,1;Z) | yes | naive Q denominator 5711 & 67-bit cross-mul vs fraction-free | 5711/1 |
| Riyaziyat (al-Samaw'al, Ibn al-Haytham, Khayyam) | yes | Cardano radicand -3/4 vs real conic bracket | -3/4 |
| Babylonian 5-smooth / Yupana | yes | decimal survival vs base-60 (<= 60) = 12/26 | 6/13 |
| Luchazi Sona / Oware Z/12Z | yes | monolinear fraction in 8x8 census | 43/64 |

## 3. Adversarial traps (T01..T08)

Each trap fires only if the corresponding representational boundary is
real and sharp: T01 unsigned-CF 11x step blowup on `D = 61` (22 vs 2);
T02 67-bit unreduced cross-multiplication and denominator 5,711;
T03 broken Descartes `Q` (-1) and shared-root resultant 0; T04 Cardano
radicand -3/4 with three certified real roots; T05 base-60/decimal
termination asymmetry (7 vs 3); T06 Zeckendorf non-uniqueness without
non-adjacency; T07 origin-skip omission misplacing the sow landing
(pit 0 vs pit 1); T08 non-coprime Sona disconnection (2 and 3 loops).
All 8/8 fire.

## 4. Reproduction (3 modes, byte-identical)

```bash
cd studies/world_math_operator_translation_benchmark
python3 -I -B verify_world_math_operators.py
python3 -I -O -B verify_world_math_operators.py
python3 -I -B -W error verify_world_math_operators.py
```

All three modes exit 0 with empty stderr and byte-identical stdout:

- stdout SHA-256: `26d4985adeac39b0c77f62dc3edc6a1851b267946c983837f9ea9ba14eb076b7`
- summary line: `VERDICT: CERTIFIED | CORE: 10/10 PASS | TRAPS: 8/8 FIRED | PAYLOAD_SHA12: fe90ddaa4cb7`
- results certificate (`--json world_math_operators_results.json`)
  SHA-256: `fe526260087db55699b58ab88b6405f5d7fd7eb158c5c9e2c6c787624df0459c`,
  byte-identical across all three modes.

AST hygiene of the verifier: 0 bare `assert`s, 0 float literals,
0 `float()` calls. Pure Python 3 standard library; no network, no files
read, no host paths.
