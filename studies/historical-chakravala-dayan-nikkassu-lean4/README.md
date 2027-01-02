# Historical operators in Lean

This study formalizes five historical methods in Lean 4.37.1. It contains 75 public theorems and checks them with exact integer and rational arithmetic.

The units cover Chakravala and Pell equations, Madhava's correction identities, Qin Jiushao's Dayan method, Nikkassu regular numbers, and Egyptian unit fractions.

The Lean module imports only `Init`. It uses no external mathematics library. The Python verifier is independent of the Lean proofs and rejects 18 deliberate mutations.

## Files

- `lean/HistoricalChakravalaDayanNikkassuCore.lean` contains the definitions and 75 public theorems.
- `lean/check_axioms.lean` prints the axiom dependencies of every public theorem.

- `lean-toolchain` pins Lean 4.37.1.
- `verify_historical_chakravala_dayan_nikkassu.py` checks all five units with exact arithmetic.
- `SHA256SUMS.txt` records hashes for those four files and this README.

## Validation

Strict Lean compilation passed with no warnings. A fresh kernel check passed. The uncached audit reported zero policy violations, zero cache underreports, and zero kernel closure extras. The axiom report covers all 75 public theorems.

The Python verifier passed 12,902 checks in each of three modes. Every mode met the 10-second limit. Their output bytes were identical, with SHA256 `f4dc264bf0ea78b8e3548e751665c47ca76429242c4411aa98ac8cc6ed9ac4c4`.

## Python verification

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_historical_chakravala_dayan_nikkassu.py
done
sha256sum -c SHA256SUMS.txt
```
