# Stage-1 Verification Report: `EXP-HOROLOGY-OPERATORS-V1`

- **Experiment ID:** `EXP-HOROLOGY-OPERATORS-V1`
- **Honest Preregistered Verdict:** **`PARTIAL`** (`5/6` kill gates PASS; `integrity_ok = True`)
- **Novelty Tier (`Law 4`):** `N0` (prior-art classical horology operators + Bayt al-Hikma heritage unified into Pure-`Init` Lean `4.36.0` + falsifiable cross-pillar transfer benchmarks)
- **Preregistration Lock SHA-256:** `019f9a881e7aa4be61fb0f7c40b2ded1a9cd89468a1d9f0961431aec1e51981b` (immutable; zero post-hoc threshold edits)
- **Axiom Verification Mode:** `LIVE_LEAN_LITERAL_EMPTY`
- **Energy / Compute Scope (`Law 4`):** `CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS` (`$0.00` cloud spend, `0` legacy `Qwen2.5`/`SmolLM2`)
- **Verdict Payload SHA-256:** `5caf485b1bac1686cd4f215aa9e77a683e21469d215a904a01295f0063102653` (`3324` canonical JSON bytes)

---

## 1. Kill-Gate Verdicts (Verbatim Preregistration Binding)

| Kill Gate | Status | Key Observed Metrics vs Locked Thresholds |
|---|---|---|
| **`KG-HO-1`** (Pure-`Init` Lean `4.36.0`) | **PASS** | **LIVE KERNEL PASS**: `lake build` `RC=0` (`0` warnings), `VerifyAxioms.lean` `240/240` literal `[]` axioms (`144` domain O1-O6 theorems + `96` axiom-free core theorems), `leanchecker --fresh HorologyOperators` `RC=0`, `leanchecker VerifyAxioms` `RC=0`, `packages=0`. |
| **`KG-HO-2`** (Bench `H1` Tourbillon) | **PASS** | `N=8` non-resonant max residual `1e-15` (`<=1e-12`), 4-bit quant bias ratio `0.0` (`<=0.20`), DC `k=0` retention `1.0`, resonant `k=N` retention `0.999999999999995`, `2N` rescue `1e-15` |
| **`KG-HO-3`** (Bench `H2` Brocot Exact-Q) | **PASS** | Dominance `32/32` (`100%`), geomean gain vs Dyadic/Uniform `Q=256`: `52.519938x` (`>=10x`), `Q=1024`: `197.791677x` (`>=10x`), Cayley unit-norm exact `0/1`: `True`, prime-smoothness inflated targets at `T_max=64`: `7` |
| **`KG-HO-4`** (Bench `H3` Airy `S^(d-1)`) | **PASS** | Symmetric drift `0.0` (`<=1e-11`), asym/sym ratio `35230633682800.0x` (`>=100x`), sphere norm drift `0.0` (`<=1e-11`), early/late opposite signs `True`, small-`eps` Airy rel err `0.01400883` (`<=0.02`), `60/40` mismatch drift `0.000341292741` (`>=1e-4`) |
| **`KG-HO-5`** (Bench `H4` Harrison + `PC-WSC`) | **FAIL** | 2-term linear `0/1`, span `1/1`, quadratic MTE `51/8000000000` (`>0/1`), 3-term exact `0/1` across all `T`, `PC-WSC` quadratic witness `True`; **HONEST MAGNITUDE FAIL**: 2-term vs steel gain `43.921569x` (`< 100.0x` prereg), 5% miscal degradation `4.165686x` (`< 10.0x` prereg) |
| **`KG-HO-6`** (Oracle AST, `R5`, `3x -I`) | **PASS** | `oracle_audited=True`, `zero_floats_ast=True`, oracle `3x -I` exact `True` (`9dbeed474899`), bench `3x -I` exact `True` (`2436a5b06c98`), `R5` unittests `16` (`all_3x_passed=True`) |

---

## 2. Scientific Diagnosis of Honest `PARTIAL` Verdict (`KG-HO-5` Middle Temperature Error Finding)

No preregistered threshold in `prereg_horology_operators_v1.json` was altered after viewing results (`Law 1`).
In Bench `H4`, exact-`Q` arithmetic (`horology_oracle.py` & `horology_benchmarks.py`) proved:
- Realistic Steel (`a1 = 11e-6`, `b1 = 5e-9`) and Brass (`a2 = 19e-6`, `b2 = 4e-9`) Harrison 2-material gridiron (`L1 = 19/8`, `L2 = 11/8`, exact net span `1/1`, exact first-order coefficient `0/1`) incurs an exact quadratic Middle Temperature Error coefficient `51/8000000000` (`6.375e-9 / K^2`).
- Across `T in [-20, +40] K`, this quadratic obstruction grows to `51/5000000` (`1.02e-5`), capping 2-material gain over uncompensated Steel (`14/31250 = 4.48e-4`) at exact **`2240/51 = 43.921569x`** (below our a-priori `100.0x` guess) and capping 5% rod-length miscalibration degradation at exact **`4249/1020 = 4.165686x`** (below our a-priori `10.0x` guess).
- Crucially, the **3-material Cramer nullspace** (`L1 + L2 + L3 = 1/1`) annihilates BOTH linear and quadratic terms identically (`0/1` drift at every temperature), and the **isomorphic `PC-WSC` quadratic-curvature check** proves that first-order benign-nullspace projection (`0/1` linear safety drift) still suffers strictly positive second-order curvature drift (`4087/128 > 0`) unless curvature-aware compensation is added.
- Thus the honest failure of `KG-HO-5`'s 2-term magnitude threshold **strengthens** the core scientific obstruction: 2-term linear nullspace cancellation alone is insufficient over wide perturbation ranges (`Delta T = 40 K` in `OptiFab` or large `||Delta W||` in `PC-WSC`).

---

## 3. Verification & Reproducibility Receipts

- **Exact-Q Oracle (`horology_oracle.py`):** `payload_sha256 = 9dbeed474899b1c883772600fc367ddf2e03d77902a88a511f740f07a8135a53` (`2274 B`, `3x -I` bit-exact: `True`).
- **Benchmarks (`horology_benchmarks.py`):** `payload_sha256 = 2436a5b06c984d311ab6247221eb208c10756092c6396a200152971e3c21cf1b` (`22262 B`, `3x -I` bit-exact: `True`).
- **Workspace Hygiene:** `ok = True`, files audited = `14`, violations = `[]`.
