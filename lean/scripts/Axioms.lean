import Ausweg
import Lean

/-!
Audit every declaration in every `Ausweg.*` module, with no hand-kept list:
each must depend only on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). A `sorry` shows up as `sorryAx`, a new `axiom` as itself, and
`native_decide` as `Lean.ofReduceBool`; any of them fails the audit.
-/

open Lean Elab Command

elab "#audit_ausweg" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array String := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Ausweg).isPrefixOf mod do continue
    if name.isInternal then continue
    let axioms ← liftCoreM <| collectAxioms name
    checked := checked + 1
    let extra := axioms.filter (fun a => !allowed.contains a)
    if !extra.isEmpty then
      bad := bad.push s!"{name}: {extra.toList}"
  if checked == 0 then
    throwError "audited no declarations: is the Ausweg library imported?"
  if !bad.isEmpty then
    throwError m!"non-standard axioms:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"audited {checked} declarations in Ausweg.*: standard axioms only"

#audit_ausweg
