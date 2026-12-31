# Historical operator C trace and six unopened doors

Two deterministic C11 verification engines plus an exact-rational study of six
historical operators. Everything rebuilds from source with a C11 compiler and
a stock Python 3. No network access, no external data, no binaries checked in.

## Contents

- `hist_op_matcher.c` - tier 1 coarse tag matcher
- `hist_alg_sieve.c` - tier 2 exact algebraic sieve
- `HISTORICAL_OPERATOR_CATALOG.json` - 59 historical operators, 18 modern frontier classes, 24 tags
- `ALGEBRAIC_OBJECTS_PURE_MATH.json` - 22 historical and 14 modern algebraic objects
- `verify_unopened_historical_doors.py` - exact-rational six-door verifier
- `UNOPENED_DOORS_STUDY.md` - full derivations for the six doors

## Tier 1: coarse pattern matching (hist_op_matcher.c)

Each operator carries a 24-tag bitmask, and a chronological dependency DAG
records which operators build on which. Significance is calibrated against a
bipartite degree-preserving edge-swap null over the target-by-tag matrix.
At B = 100,000 and B = 1,000,000 null iterations the Holm-Bonferroni family of
1062 pairs yields 0 significant pairs at alpha = 1/20; the adjustment floor
shows alpha is not attainable below 21,239 iterations. Coarse tags are a
candidate sieve only. They cannot establish a match on their own.

## Tier 2: exact algebraic sieve (hist_alg_sieve.c)

Exact-integer Faddeev-LeVerrier characteristic polynomials, 12-prime modular
distinct-degree Frobenius cycle types, primitive-PRS Sturm sequences,
Berlekamp-Massey reconstructions and a finite-difference engine. Of 308 pairs,
17 are Holm-significant pooled and 7 kind-stratified at alpha = 1/20, including
al-Buzjani heptagon cubic = C_7 spectral minimal cubic, Nasir al-Din al-Tusi
H_4 = rank-4 axial 2+2 Gram, and the Khayyam / al-Kashi tangency cusp = 3D Gram
envelope. The same engine cleanly rejects al-Kashi's trisection cubic C_3
against C_7 as distinct fields (only 4 of 12 Frobenius primes comparable).

## Six unopened doors

`verify_unopened_historical_doors.py` runs 10,390 exact checks over Q and F_p
with 19 tamper reasons. Verdicts: 4 OPENED_EXACT_THEOREM and 2
PARTIAL_WITH_EXACT_OBSTRUCTION.

| Door | Content | Verdict |
|---|---|---|
| 1 | 4D trace-one simplex weighted-SOS identity 1/256 - ABCD = ((U-V)^2/4)(m^2+UV) + ((A-B)^2/4)V^2 + AB(C-D)^2/4, with 3+1 vs 2+2 collision separation | OPENED_EXACT_THEOREM |
| 2 | al-Farisi rainbow fold (C2, S3, S6), Ibn al-Haytham mirror quartic (S4) and point-charge caustic (S6, S4, S6) separated by Galois group | PARTIAL_WITH_EXACT_OBSTRUCTION |
| 3 | Madhava-Nilakantha rational end-correction lifted to symmetric PSD matrix resolvents C_j = 2B sum (-T)^l, exact spectral norm rho^(N+j)/((1+rho)(2+rho)^j), damped crossover lambda_max(H)-1 < a(1-h_bar) | OPENED_EXACT_THEOREM |
| 4 | Shen Kuo stacked binomial sums vs monomial power sums mod p (p = 3, 5, 7, 11): first lost monomial t^p - t, binomial reading takes the next base-p digit | OPENED_EXACT_THEOREM |
| 5 | al-Kashi independent gap stability (bit-loss schedule 4, 12, 22, 54, 64) plus an honest disanalogy: Tusi planar symmetrization is not isotropic H_a damping (LAW5_REJECTED_DISANALOGY) | PARTIAL_WITH_EXACT_OBSTRUCTION |
| 6 | Wasan cyclic inradius theorem relaxed to quadrilaterals: inradius defects rectangle 0, trapezoid 0, rhombus -1/3, kite 8/5, parallelogram -2, scalene 3/2; al-Kindi's Gromov 4-point defect does not determine the inradius defect | OPENED_EXACT_THEOREM |

## Build and reproduce

```sh
gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o hist_op_matcher hist_op_matcher.c -lm
gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o hist_alg_sieve hist_alg_sieve.c

./hist_op_matcher --self-test
./hist_alg_sieve --self-test
./hist_op_matcher HISTORICAL_OPERATOR_CATALOG.json --null-iters 10000
./hist_alg_sieve ALGEBRAIC_OBJECTS_PURE_MATH.json sieve_results.json

python3 -I -B verify_unopened_historical_doors.py
python3 -I -O -B verify_unopened_historical_doors.py
python3 -I -B -W error verify_unopened_historical_doors.py
```

Both self-tests pass, all runs exit 0 with empty stderr, and the three Python
modes produce bit-identical stdout (10,390 checks, 19 tamper reasons).
