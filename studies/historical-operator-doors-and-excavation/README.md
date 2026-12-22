# Historical Operator Doors and Excavation

Three independent studies of exact algebraic structure in historical mathematical texts, each with machine-checkable verification.

## Part 1: Bare-Metal C++20 Madhava-Nilakantha Matrix Resolvent Benchmark

Directory: `madhava_cpp/`

A from-scratch C++20 benchmark of the matrix end-correction identity behind the Madhava and Nilakantha alternating series, applied to dense symmetric positive-definite linear solves. The exact spectral law for the corrected geometric residual is verified against 216 spectral records and 204 solver records.

Honest kill-gate results:

- Damped convergence: Cayley resolved all 12 damped systems to 1e-10. Plain Neumann failed on 6 of 12.
- Peak-2.5 prefix rescue: reusing 8 prefix terms plus 4 additional solves reached residual 0.207, versus 0.443 for restarting Cayley cold for 4 terms. This is a fixed-budget accuracy gain only. Neither met the solve target.
- No dense batch speed win: direct Cholesky beat cached Cayley in all 12 batch comparisons including setup. CG or direct Cholesky won every batch.
- FP32 near-singular limit: at condition number escalation the direct method missed tolerance while cached Cayley stalled at the iteration budget. The FP32 accuracy advantage is rejected on these inputs.

Files:

| Path | Role |
|---|---|
| `madhava_cpp/madhava_resolvent_bench.cpp` | C++20 benchmark source with `--self-test` and `--json` modes |
| `madhava_cpp/verify_madhava_bench.py` | Exact rational witness verifier for the benchmark grid |
| `madhava_cpp/bench_results.json` | Raw benchmark output (216 spectral + 204 solver records) |
| `madhava_cpp/MADHAVA_RESOLVENT_BENCH_REPORT.md` | Full benchmark report with spectral tables and analysis |

## Part 2: Primary-Source Manuscript Excavation

Files: `MANUSCRIPT_EXCAVATION_REPORT.md`, `NEW_MANUSCRIPT_CANDIDATES.json`, `MERGED_ALGEBRAIC_OBJECTS.json`, `MERGED_SIEVE_RESULTS_TIER3.json`

A primary-source sweep of 403 heritage files in the classical Arabic scientific corpus. Ten primary works were read in full and 66 Arabic quotations were verified verbatim against on-disk sources. Fourteen new exact-integer candidates were extracted and piped through a Tier-3 C11 exact algebraic-DNA sieve at B=100,000 permutations.

Highlight results:

- Thabit ibn Qurra's 9th-century square pyramidal sequence (1, 5, 14, 30, 55, 91, 140, 204, ...) shares Shen Kuo's F_3 non-collapse signature: finite-difference order fdZ=4, fd3=4 over the integers and mod 3, versus the monomial n^3 which drops to fd3=2 mod 3. They share the difference order, not the sequence.
- Ibn Turk's quadratic (x-3)^2 = x^2 - 6x + 9 lifts in one step to the K_{1,4} apex Gram matrix (3x3 scalar spectrum 1,1,1, triple root). Sieve class B_one_step_lift, Holm-adjusted p = 0.019598.
- Al-Biruni's conductor-9 nonagon cubic (x^3 - 3x - 1 = 0) cleanly separates from the 7-cycle spectral minimal cubic at conductor 7. Same cyclic group C_3, different abelian conductor.

## Part 3: Five-Layer Structural Peel and Bounded-Height Quantitative Null Audit

Files: `SIX_DOORS_STRUCTURAL_WHY_PEEL.md`, `verify_6doors_why_peel.py`, `ALGEBRAIC_OBJECTS_PURE_MATH.json`, `ALG_SIEVE_RESULTS.json`, `MATCHER_RESULTS_FULL_59x18.json`

A five-layer structural analysis of why historical calculations recur at modern mathematical boundaries, with a bounded-height quantitative null audit over 514 irreducible monic cubics with coefficients in [-4,4].

Key census results:

- 514 irreducible cubics from 729 total: 18/514 cyclic C_3, 496/514 symmetric S_3.
- Fixed 7-cycle target: exactly 1/514 match, 8/514 share conductor 7, 6/18 cyclic cubics share the affine shape.
- Cusp collapse proof with 4 distinct marked ratios among 7 double-root contacts.
- 3,881 finite-difference shift checks across primes 2, 3, 5, 7, 11.
- At condition number kappa=4, step-two residuals: Chebyshev minimax 9/41, unit-shift Cayley 9/25, Neumann 9.
- Stratified algebraic screen: 7 of 308 pairs survive Holm at alpha=1/20. Tag-based screen: 0 of 1,062 pairs survive.

## Reproduction

Compile the C++ benchmark and run the self-test:

```bash
cd studies/historical-operator-doors-and-excavation/madhava_cpp
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic madhava_resolvent_bench.cpp -o /tmp/madhava_bench
/tmp/madhava_bench --self-test
rm -f /tmp/madhava_bench
```

Run both Python verifiers under three isolated interpreter modes and confirm identical output:

```bash
cd studies/historical-operator-doors-and-excavation

for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags madhava_cpp/verify_madhava_bench.py
done

for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_6doors_why_peel.py
done
```

Both verifiers also support `--tamper-test` to confirm they reject corrupted inputs.
