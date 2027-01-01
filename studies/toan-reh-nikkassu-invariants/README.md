# Modern smooth norms, unit fractions and integer polynomial identities

This is an N0 arithmetic formalization study (no novelty or priority claim), not a reconstruction of ancient mathematical practices. Historical references in the original study are unpinned and not established; no primary tablet, papyrus, manuscript or critical edition was checked here.

## What the Lean statements establish

- A modern extra condition on coprime 5-smooth positive generators p>q: p²+q² is also 5-smooth exactly for (2,1), (3,1), (4,3). This is not a condition established for Plimpton 322. The generator interpretation itself is disputed; no tablet finiteness claim or historical reading follows. The S-unit equations lie in classical Diophantine territory; no independent prior-art audit was performed.
- Unit fractions: classical 6n construction, the universal odd-prime <6p arithmetic classification, three-term lower bound and two conditional semiprime lower bounds; the balanced witness attains the bound, but attainment for p²<q is not proved. The nine arithmetic exception witnesses are not verified Rhind rows. Historical 2/n construction literature and novelty have not been audited; no priority claimed.
- Modern integer rectangular-prismoid covariance identities and opposite-taper sign reversal, plus square-section numerical example 56. The geometric description is a rectangular prismoid, not an antiprism or saddle-faced solid. No Babylonian weighting procedure or Vietnamese attribution is certified.
- Integer c,v,R (positive c,v) under the stated circle equation satisfy the cleared 8/13 equivalence. The second statement is an integer polynomial inequality for v>0; its fractional reformulation requires c>0. Neither verifies a true circle-segment area enclosure.
- The modern power-of-two comparison is exactly 2^(2k+2)<2^17 for k≤7 and >2^17 for k≥8. It does not prove interpolation error, rounding, a lookup-table design or historical use of fixed-point arithmetic.

The historical associations with Plimpton 322, Rhind and Moscow papyri, BM 85194/VAT 8521, Đại Thành and Lập Thành, and Huygens are not verified. Vietnamese manuscript attribution is disputed and no claims about the texts, authors, Chinese antecedents, procedures or priority are made here. Names in theorem identifiers are legacy labels only.

## Evidence boundaries

25 public and 32 private Lean theorems; the independent reviewer at the original head compiled and ran fresh kernel/25-theorem axiom checks. The uncached transitive audit was author-reported; its script and log are absent. The Python script checks finite samples only (smooth pairs bounded by 10^10, prime checks bounded by 89, three-term search on 14 odd primes 3–47 bounded by the greedy value, and small integer grids). Its semiprime branch enumerates only the candidate list assumed by the theorem, not all divisors, and is **not independent evidence of divisor-list completeness**. This blocker remains open. No repository-wide CI compile or mutation testing is established.

## Files

| File | Role |
| --- | --- |
| `ToanRehNikkassuInvariantsCore.lean` | Standalone Lean 4.37.1 proofs (`Init` only, 25 public theorems, 57 total) |
| `check_axioms.lean` | Prints axioms for all 25 public theorems |
| `verify_toan_reh_nikkassu.py` | Finite exact arithmetic witness checker; semiprime candidate-list limitation above |
| `SHA256SUMS.txt` | SHA-256 digests for the study files |

## How to verify locally

Requires Lean 4.37.1 (`lean`, `leanchecker`) and Python 3.11+ (standard library only).

```bash
cd studies/toan-reh-nikkassu-invariants

# 1. Compile with warnings as errors, replay in leanchecker, and inspect axioms
lean -DwarningAsError=true -M 2048 -j 1 --root=. -o ToanRehNikkassuInvariantsCore.olean ToanRehNikkassuInvariantsCore.lean
LEAN_PATH=. leanchecker --fresh ToanRehNikkassuInvariantsCore
LEAN_PATH=. lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f ToanRehNikkassuInvariantsCore.olean

# 2. Run the exact Python verifier in three isolated modes and check byte-identical output
python3 -I -B verify_toan_reh_nikkassu.py > /tmp/trn_m1.json
python3 -I -O -B verify_toan_reh_nikkassu.py > /tmp/trn_m2.json
python3 -I -B -W error verify_toan_reh_nikkassu.py > /tmp/trn_m3.json
cmp -s /tmp/trn_m1.json /tmp/trn_m2.json && cmp -s /tmp/trn_m1.json /tmp/trn_m3.json && echo "3-mode parity OK"
rm -f /tmp/trn_m1.json /tmp/trn_m2.json /tmp/trn_m3.json

# 3. Check file digests
sha256sum -c SHA256SUMS.txt
```
