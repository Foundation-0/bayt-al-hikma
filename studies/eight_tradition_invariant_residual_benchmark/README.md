# Eight-Tradition Exact Invariant and Translation-Residual Benchmark

Standalone exact-arithmetic benchmark for `Foundation-0/bayt-al-hikma` Issue #43
(`Refs #43`). It executes coordinate-free mathematical operators drawn from
eight historical mathematical traditions in pure Python integer and exact
rational arithmetic (`int` and `fractions.Fraction` only), and separates four
things Issue #43 asks to be distinguished:

1. Algebraic / semantic core invariants that survive exact translation.
2. Algorithmic complexity residuals (step counts, bit widths, convergence orders).
3. Representational / encoding residuals (radix termination, smooth denominators,
   uniqueness, real-vs-complex closure, mirror-lattice topology).
4. Historiographical provenance boundaries (attested procedures vs modern formal
   models vs excluded folklore) and the Issue #43 non-overclaim guards.

## Files

- `verify_eight_tradition_benchmark.py` - the benchmark. Pure standard library
  (`collections`, `fractions`, `hashlib`, `json`, `os`, `sys`), zero float
  literals, zero `float()` calls, zero bare `assert` statements, zero external
  dependencies. Runs standalone from the repo root or from this folder.
- `results.json` - generated certificate, byte-identical to the verifier stdout,
  written next to the script on every run.

## Reproduction

From the repository root:

```bash
python3 -I -B studies/eight_tradition_invariant_residual_benchmark/verify_eight_tradition_benchmark.py
python3 -I -O -B studies/eight_tradition_invariant_residual_benchmark/verify_eight_tradition_benchmark.py
python3 -I -B -W error studies/eight_tradition_invariant_residual_benchmark/verify_eight_tradition_benchmark.py
```

Or from inside this study folder:

```bash
python3 -I -B verify_eight_tradition_benchmark.py
```

Each run rewrites `results.json` in this folder with bytes identical to stdout
and exits 0 only if all 10 checks pass and all 8 adversarial traps are caught.

## Verification receipts (3-mode, byte-identical)

| Mode | Exit | stderr | stdout SHA-256 |
| --- | --- | --- | --- |
| `python3 -I -B` | 0 | 0 B | `e339828e40fca5587626cb54cad2b839cfa6c7639b18f1452f3857b093a18b38` |
| `python3 -I -O -B` | 0 | 0 B | `e339828e40fca5587626cb54cad2b839cfa6c7639b18f1452f3857b093a18b38` |
| `python3 -I -B -W error` | 0 | 0 B | `e339828e40fca5587626cb54cad2b839cfa6c7639b18f1452f3857b093a18b38` |

Result: `10/10 PASS`, `8/8 TRAPS` caught, `core_ratio = 1`, `trap_ratio = 1`.
AST audit of the verifier: `0` `ast.Assert` nodes, `0` float literals, imports
limited to the six standard-library modules listed above.

## The ten exact checks (C01..C10) and eight traps (T01..T08)

### C01 Bharatiya Ganita (Pell, Chakravala + Bhavana, Madhava-Nilakantha)

- Fundamental Pell unit `x^2 - D y^2 = 1` solved two independent ways for
  `D in {61, 109, 181, 313, 409}`: unsigned continued fractions vs the
  Chakravala cycle with Brahmagupta Bhavana composition shortcuts. Both agree
  exactly; totals `165` CF steps vs `35` Chakravala+Bhavana steps (`33/7`x).
  On the hardest case `D = 61`: `21` vs `1` steps.
- Bhavana composition identity verified exactly:
  `(8, 1, 3) * (39, 5, -4) = (617, 79, -12)` on `D = 61`.
- Madhava-Nilakantha rational tail corrections `R1`, `R2`, `R3` verified as exact
  telescoping identities (`-1`, `+4`, `-9` numerators). At `n = 20` the `R3`
  bracket of `pi/4` has width `1/5432422100`, an acceleration of `132,498,100`x
  over the uncorrected tail, and the bracket strictly contains `pi`.
- Trap `T01`: wrong-sign `-R3` inflates the error by `1.3572e+08`x; unsigned CF
  on `D = 61` takes `21` steps where Chakravala+Bhavana takes `1`.

### C02 Riyaziyat (al-Tusi, al-Kashi, al-Karaji)

- Sharaf al-Din al-Tusi: for `f(x) = a x^2 - x^3` with `a = 3`, the positive-root
  maximum is exactly `M = 4 a^3 / 27 = 4` at `x0 = 2a/3 = 2`. The Taylor shift
  `f(x0 + y) = M - (a y^2 + y^3)`, the double root at `c = M`, two distinct
  positive roots for `c = 3 < M`, and zero positive roots for `c = 5 > M` are
  all verified in exact rational arithmetic.
- Jamshid al-Kashi: `sin(1 deg)` by fixed-point contraction
  `T(x) = (sin 3deg + 4 x^3)/3` with exact integer square-root interval bounds
  and Lipschitz constant `1/400` on `[0, 1/40]`. After 7 iterations the interval
  has width `6.8475e-23` and both endpoints agree on the 10 exact base-60 places
  `[0, 1, 2, 49, 43, 11, 14, 44, 16, 26]`.
- al-Karaji: binomial recurrence rows 0..12 (exact `(3+5)^n = 8^n` weighted sums)
  and the inductive gnomon proof `sum k^3 = (sum k)^2` for `n = 1..30`.
- Trap `T02`: super-threshold `c = 5 > 4` kills all positive roots; iterating
  from the unstable branch `x = 9/10` (where `|T'| > 1`) diverges past `10^4`
  in 5 steps.

### C03 Suanxue & Wasan (Fangcheng, Seki, Sangaku)

- Jiuzhang Fangcheng fraction-free (Bareiss) elimination: the classic `3x3`
  system (`det = 12`) and a dense `6x6` integer system solved exactly. Peak
  entry width `20` bits fraction-free vs `98` bits under naive unreduced
  cross-multiplication, a `3.8162e+23`x entry-swell reduction.
- Seki Takakazu / Tianyuanshu Sylvester resultant: for the quartic
  `f = (x-1)(x-2)(x-3)(x-5)`, `Res(f, f') = 2304` (the discriminant) and
  `Res(f, x^2 - 5x + 6) = 0` (shared root detected exactly).
- Wasan Sangaku Descartes-Soddy curvature: 31 distinct integer curvature
  quadruples generated from `(-1, 2, 2, 3)` all satisfy the Descartes quadratic
  exactly, and a complex `Q(i)` four-circle configuration satisfies both exact
  mutual tangency and the complex Descartes identity
  `(sum k_j z_j)^2 = 2 sum (k_j z_j)^2 = -4`.
- Trap `T03`: perturbing one curvature to `k4 = 4` breaks the real Descartes
  quadratic (`Q = -1`) and the complex `Q(i)` identity simultaneously.

### C04 Toan Hoc (Dai Viet mixed-radix units and mensuration)

- Luong The Vinh `Dai thanh toan phap` land units: `1 mau = 10 sao`,
  `1 sao = 15 thuoc`, `1 thuoc = 10 tac`, so `1 mau = 15,000 tac` and
  `1 sao = 150 tac` exactly. Carry/borrow round-trips verified over 500+
  values; `1 sao = 150 tac` is exactly divisible by `3`, `5`, and `15`
  (`1/3 sao = 50 tac`), which 16-bit binary cannot represent (dyadic error
  exactly `1/196608`).
- Square-frustum granary volume `V = h(a^2 + ab + b^2)/3` verified exactly on
  three cases (a cross-tradition invariant shared with Jiuzhang `fangting` and
  Moscow Papyrus Problem 14); the naive average-area prism overestimates by
  exactly `h(a-b)^2/6` (`15/2` on the `a=6, b=3, h=5` case).
- Counting-rod casting-out checks mod 9 and mod 15 verified exactly on the
  mixed-radix encoding.
- Trap `T04`: 16-bit dyadic truncation of `1/3 sao` errs by `1/196608`; the
  average-area prism biases the frustum by `+15/2`.
- Provenance: the surveying/mensuration procedures and unit system are attested
  in `Dai thanh toan phap` (1463). The popular elephant-weighing
  boat-displacement anecdote is explicitly excluded as folklore, not a certified
  surviving theorem text.

### C05 Reh-Aha (Rhind Papyrus 2/n table and false position)

- All 12 attested Rhind Mathematical Papyrus `2/n` decompositions
  (`n in {5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 53, 101}`) verified as exact
  unit-fraction sums, and compared against the Fibonacci-Sylvester greedy
  algorithm. The RMP table beats greedy on maximum denominator in 7 of 12
  entries; on `2/101` the RMP max denominator is `606` vs greedy `5151`
  (`17/2`x smaller). On `7/12` the RMP uses smaller denominators than greedy.
- *Aha* (single false position) on RMP Problem 24 (`x + x/7 = 19`) gives the
  exact solution `133/8`; double false position on the affine `3x + 5 = 20`
  gives exactly `x = 5`.
- Trap `T05`: single false position applied to the affine (non-proportional)
  `3x + 5 = 20` returns the wrong value `40/11`; radix asymmetry (`1/3`
  terminates in base 60 but not base 10; `1/7` terminates in neither) is
  verified exactly.

### C06 Nikkassu (Plimpton 322 and radix termination)

- All 15 Plimpton 322 rows reconstructed from 5-smooth (`2^a 3^b 5^c`)
  generating pairs `(p, q)`; each yields an exact Pythagorean triple
  `(p^2 - q^2, 2pq, p^2 + q^2)`.
- Reciprocal termination census: all `15/15` row ratios `(b/l, d/l)` have
  5-smooth denominators and therefore terminate in base 60, vs `1/15` in
  base 10 and `1/15` in base 2. For all denominators `<= 120` the terminating
  reciprocal counts are `36` (base 60) : `15` (base 10) : `7` (base 2), i.e.
  decimal preserves `5/12` and binary `7/36` of the base-60 terminators.
- Provenance: the generating-pair reconstruction follows modern scholarship
  (Neugebauer, Friberg, Robson); the pedagogical purpose of the tablet remains
  discussed and is not asserted here.

### C07 Khipu-Yupana (Zeckendorf carry-free arithmetic and sum-check parity)

- `250/250` integers `n = 1..250` have a unique valid Zeckendorf representation
  (non-adjacent Fibonacci stones `F = 1, 2, 3, 5, ...`) in the Yupana-style
  stone model.
- `120/120` addition pairs computed by pure local carryless stone-rewrite rules
  (duplicate elimination and adjacent merge, no integer conversion during the
  rewrite) reproduce the exact Zeckendorf normal form of the sum; maximum `13`
  local rewrites.
- Khipu 3-level hierarchical model (6 top cords x 4 pendants = 24 leaves):
  all `24/24` single-cord `+7` perturbations are detected at the grand total
  and uniquely localized to the correct group by top-cord sums.
- Trap `T06`: dropping the non-adjacency rule collides `[1,1,0]` and `[0,0,1]`
  (both value 3), destroying uniqueness; an intra-group `+5/-5` compensating
  pair leaves every group sum and the grand total unchanged, silently bypassing
  the parity check.
- Provenance: top-cord summation follows attested khipu scholarship
  (Locke, Ascher, Urton); the carryless Fibonacci rewrite and the fault
  localization model are modern formal models, labeled as such.

### C08 Sona & Oware-Ayo (Lusona mirror billiards and Z/12Z sowing)

- Exhaustive `10x10` census (`100/100` grids): the number of closed Lusona
  mirror-billiard curves on an `m x n` dot grid equals `C(m,n) = gcd(m,n)` with
  exactly `4mn` unit segments; `63/100` grids are monolinear (`gcd = 1`).
- Bridge surgery: placing exactly `g - 1` internal mirrors merges the `g`
  disjoint loops into a single Eulerian curve (verified on `4x6`, `6x9`, `4x8`).
- Oware-Ayo sowing on `Z/12Z` with origin-pit skip: 48-seed conservation,
  the 13-seed origin-skip landing exactly on pit 2, Grand-Slam protection
  (a capture that would empty the opponent side is forfeited), and the
  mandatory-feeding 2-seed chase has labeled period exactly `12`.
- Trap `T07`: non-coprime grids split (`4x6` gives 2 loops, `6x9` gives 3);
  omitting the origin-pit skip misplaces a 12-seed sow (lands on pit 0 instead
  of pit 1).

### C09 Quadrivium / Mathematike (anthyphairesis, means, Archytas, commas)

- Eudoxan anthyphairesis: exact continued fractions of `sqrt(2)`, `sqrt(3)`,
  `sqrt(7)` with alternating convergent bracketing and unimodularity
  `p_k q_{k-1} - p_{k-1} q_k = (-1)^(k-1)` verified.
- Pythagorean means: `190/190` pairs `1 <= a < b <= 20` satisfy
  `AM >= GM >= HM` with exact gap identities and the musical proportion
  `AM * HM = GM^2`.
- Archytas's theorem: the superparticular ratio `(n+1)/n` is never a rational
  square for `n = 1..500` (`500/500`).
- Exact musical commas: Pythagorean `3^12 / 2^19 = 531441/524288`, syntonic
  `81/80`; the 53-TET fifth approximation error `2.0903e-03` is more than `6`x
  tighter than the 12-TET Pythagorean comma error `1.3643e-02`.
- Trap `T08`: bisecting the Pythagorean whole tone `9/8` would require
  `sqrt(72)`, which is not rational (`72` is not a perfect square); the
  12-fifths-vs-7-octaves excess is exactly `7153/524288 != 0`.

### C10 Unified Issue #43 scoreboard and guard audit

Aggregates C01..C09 into a per-tradition matrix recording, for each tradition,
whether the exact algebraic core survives, the measured algorithmic residual,
the representational residual, and the historiographical status
(`ATTESTED_PROCEDURE`, `ATTESTED_WITH_MODERN_MODEL`,
`ATTESTED_FOLKLORE_EXCLUDED`, `ATTESTED_WITH_CONTESTED_PEDAGOGY_NOTED`).
All `9/9` tradition blocks preserve their core invariants (`core ratio = 1`),
and the Issue #43 non-overclaim guards are recorded explicitly in the output.

## Provenance boundaries

- Attested procedures: Chakravala/Bhavana and Madhava tail corrections (C01),
  al-Tusi/al-Kashi/al-Karaji procedures (C02), Fangcheng elimination and Seki
  resultants (C03), Dai Viet units and mensuration (C04), the Rhind `2/n` table
  and false position (C05), Plimpton 322 row arithmetic (C06), Lusona drawing
  grammar and Oware sowing rules (C08), anthyphairesis, means, Archytas, and
  comma arithmetic (C09).
- Modern formal models (labeled as such in the output): the carryless
  Zeckendorf stone-rewrite addition and khipu fault-localization parity model
  (C07), the complex `Q(i)` Descartes configuration (C03), and the
  mirror-billiard component census formalization (C08).
- Excluded folklore: the elephant-weighing boat-displacement anecdote (C04) is
  explicitly excluded as unattested.

## Issue #43 non-overclaim guards

This benchmark establishes only exact-arithmetic facts about the operators it
executes. It explicitly does not establish:

1. No universal natural-language representation: nothing here shows that any
   single representation captures all mathematically relevant distinctions
   across traditions.
2. No comparative superiority of any language or notation: residual measurements
   (step counts, bit widths, termination censuses) are properties of the
   specified algorithms and encodings, not rankings of languages.
3. No neural compute claim: no statement about model inference cost or quality
   is made; any such claim would require a matched downstream evaluation,
   which this benchmark does not perform.

## License and dependencies

Pure Python 3 standard library only; no third-party packages, no network
access, no floats, no randomness. Deterministic and byte-reproducible across
the three verification modes listed above.
