# Oware-inspired first-capture game, modular arithmetic, and Tchoukaillon

A standalone Lean 4.37.1 package with 90 public theorems and an exact Python verifier. The 12-pit game is a first-capture variant, not full tournament Oware. No separate Ayo rules are defined; legacy filenames and identifiers retain the old labels for compatibility.

## Sources and scope

- [The Oware Society, Abapa rules](https://www.oware.org/abapa.asp) describes origin-skipping sowing, backward captures of two or three seeds, feeding, and forfeiture when a capture empties the opponent's side. The modeled variant uses these move mechanics but does not implement official score and repetition/end rules. The 22-pit threshold concerns the specific opponent arrangement below, not a general grand-slam law.
- John W. Romein and Henri E. Bal, [*Solving Awari with parallel retrograde analysis*](https://doi.org/10.1109/MC.2003.1236468), *Computer* 36(10), 26–33 (2003), as confirmed from [publisher-deposited Crossref metadata](https://api.crossref.org/works/10.1109/MC.2003.1236468). This is antecedent work on retrograde analysis; the present game outcomes do not reproduce that database.
- David M. Broline and Daniel E. Loeb, [*The Combinatorics of Mancala-Type Games: Ayo, Tchoukaillon, and 1/pi*](https://arxiv.org/abs/math/9502225), 1995, antecedent for the solitaire sieve; Pierre Rosenstiehl and Ronald C. Read, [*On the Principal Edge Tripartition of a Graph*](https://doi.org/10.1016/S0167-5060(08)70508-9), 1978, antecedent for binary bicycle spaces. The source texts were not independently replayed. No priority claim for these classical results.

## Results

### 1. First-capture variant

A mover with seeds wins if there is an available capture or no legal feeding move. An empty mover side is terminal loss. Noncapturing moves pass to the other player; draw is the residual label of the finite reachability game. Captured-score history and repetition/end-of-match rules are absent. W/L/D labels below are not tournament game outcomes.

- Sowing conservation and noncommutativity witnesses; opponent survival with capture forfeiture. Against the fixed opponent board (0,0,0,0,0,1), the minimum raw six-pit sweep for starting pit p=0..5 is 22−p; a separate specified board (0,0,0,0,0,3) with 21−p seeds gives the ten-seed capture check.
- Abstract uniqueness and infinite-draw trajectory theorems assume ValidRetrogradeCert; no Lean bridge from the finite Boolean checker to this predicate (or successor closure) is supplied.
- Finite certificate partitions: S=1, 12 states (5 W,7 L,0 D); S=2, 78 states (24 W,41 L,13 D); S=3, 364 states (121 W,179 L,64 D). Explicit S=2 cycle/transient checks and finite S=3 successor-label checks are separate from the abstract theorem.
- Immediate wins number 5,14,35 and empty-mover losses 6,21,56 for S=1,2,3 respectively, as noted by independent reviewer.

### 2. Independent graph and modular calculations

The K2,K binary bicycle calculation, modular stride counts, and cycle-matrix results have no formal connection to the sowing game. No stride-s game moves are defined. Lean proves list soundness and length (32 for K=6), not completeness, distinctness or bicycle-space cardinality/dimension. The Python verifier checks the dimension for K=1..8 (five at K=6); the modular census yields 4/11 full orbits mod 12, 10/10 mod 11, and 6/8 mod 9. The C12 reduced matrix identity P L' Q = diag(1^10,12) holds with the specified matrices; no quotient isomorphism to Z/12Z is formalized.

### 3. Tchoukaillon and stars-and-bars

Constructed W(n) has n seeds and clears in n moves; uniqueness is not established. The finite simulation matches the Broline–Loeb sieve for m=1..27, b(m) is even for m≥2, and the exact m=200 ratio 10000/3183 lies in (3141/1000,3142/1000). In Lean, both rank/unrank directions are checked for S=1..3; S=4 checks rank(unrank(r))=r, length and sum, not the converse. The separate Python verifier tests both directions for S=1..5. Binomial identities at 48 seeds are arithmetic counts.

## Verification record

Independent review at original head f51dcea2 reproduced Lean compile/fresh checker, the 90 axiom outputs, three Python modes (22,064 checks; identical JSON 04321343c876…), and 4/4 manifest. The root unit test passed; root verify_all_standalone.py failed 6/8 (HERITAGE-ATLAS, ARABIC-MESH), with identical failures at base a8eb180. This documentation-only correction does not claim a fresh full replay. Legacy Python output keys mentioning Ayo or endgames describe modular counts or the first-capture variant only.

## Files

| File | Role |
| --- | --- |
| `OwareAyoTchoukaillonGu5Core.lean` | Standalone Lean 4.37.1 proofs (`Init` only, 90 public theorems) |
| `check_axioms.lean` | Prints axioms for all 90 public theorems |
| `verify_oware_ayo_tchoukaillon_gu5.py` | Independent exact integer and rational Python verifier (`22,064` checks) |
| `SHA256SUMS.txt` | SHA-256 digests for the four study files |

## How to verify locally

Requires Lean 4.37.1 (`lean`, `leanchecker`) and Python 3.11+ (standard library only).

```bash
cd studies/oware-ayo-tchoukaillon-gu5

# 1. Compile with warnings as errors, replay in leanchecker, and inspect axioms
lean -DwarningAsError=true -M 2048 -j 1 -o OwareAyoTchoukaillonGu5Core.olean OwareAyoTchoukaillonGu5Core.lean
LEAN_PATH=. leanchecker --fresh OwareAyoTchoukaillonGu5Core
LEAN_PATH=. lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -f OwareAyoTchoukaillonGu5Core.olean

# 2. Run the integer Python verifier in three isolated modes and check byte-identical output
python3 -I -B verify_oware_ayo_tchoukaillon_gu5.py > /tmp/oware_m1.json
python3 -I -O -B verify_oware_ayo_tchoukaillon_gu5.py > /tmp/oware_m2.json
python3 -I -B -W error verify_oware_ayo_tchoukaillon_gu5.py > /tmp/oware_m3.json
cmp -s /tmp/oware_m1.json /tmp/oware_m2.json && cmp -s /tmp/oware_m1.json /tmp/oware_m3.json && echo "3-mode parity OK"
rm -f /tmp/oware_m1.json /tmp/oware_m2.json /tmp/oware_m3.json

# 3. Check file digests
sha256sum -c SHA256SUMS.txt
```
