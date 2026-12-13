-- SPDX-License-Identifier: Apache-2.0
import SharafCubics
import Lean.Meta.Transform
import Lean.Util.CollectAxioms

open Lean Meta

/-- Syntactic use of top-level proof parameters after β and ζ reduction.
Counts occurrences in the proof term. Logical necessity is a separate question. -/
private def auditBinders (thm : TheoremVal) : MetaM Nat :=
  forallTelescope thm.type fun xs _ => do
    let props ← xs.filterM fun x => do isProp (← inferType x)
    if props.isEmpty then return 0
    let proof ← Core.betaReduce (← zetaReduce (thm.value.betaRev xs.reverse true))
    for h in props do
      unless proof.containsFVar h.fvarId! do
        throwError "{thm.name} has unused Prop binder {h} : {← inferType h}"
    return props.size

-- Work from the imported module so that adding a theorem requires no manifest change.
set_option maxHeartbeats 2000000 in
run_meta do
  let env ← getEnv
  let some i := env.getModuleIdx? `SharafCubics | throwError "missing SharafCubics"
  let mut count : Nat := 0
  let mut props : Nat := 0
  for name in env.header.moduleData[i]!.constNames.qsort Name.lt do
    let .thmInfo thm ← getConstInfo name | continue
    if name.isInternal then continue
    let axioms ← collectAxioms name
    unless axioms.isEmpty do throwError "{name} depends on {axioms.toList}"
    let n ← auditBinders thm
    logInfo m!"{name}  axioms=[]  Prop={n}"
    count := count + 1
    props := props + n
  if count == 0 then throwError "no public theorems to audit"
  logInfo m!"theorems={count}  axioms=[]  Prop={props}  unused=0"
