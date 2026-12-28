module

public import IsolationMonitoring
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Axiom audit

The command `#assert_permitted_axioms` examines each declaration of the framework. It gives an
error if a declaration uses an axiom that is not `propext`, `Classical.choice`, or `Quot.sound`.
Thus a `sorry`, a new `axiom`, or a use of `native_decide` in the framework makes `lake test`
fail.
-/

namespace IsolationMonitoring

open Lean Elab Command

meta section

/-- The axioms that the framework can use. -/
def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/--
Examine each declaration from a module with the name prefix `IsolationMonitoring`. Give an error
if a declaration uses an axiom that is not permitted. Give the number of examined declarations.
-/
elab "#assert_permitted_axioms" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`IsolationMonitoring).isPrefixOf mod do continue
    count := count + 1
    let axs ← collectAxioms c
    let notPermitted := axs.filter fun a => !permittedAxioms.contains a
    unless notPermitted.isEmpty do
      bad := bad.push (c, notPermitted)
  unless bad.isEmpty do
    throwError "declarations with axioms that are not permitted: {bad}"
  if count < 500 then
    throwError "the audit found only {count} declarations; the module filter is not correct"
  logInfo m!"axiom audit: {count} declarations examined, all axioms are permitted"

end

end IsolationMonitoring

#assert_permitted_axioms
