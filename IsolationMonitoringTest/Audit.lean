module

public import IsolationMonitoring
import all IsolationMonitoring
import all IsolationMonitoring.Foundations.Rel
import all IsolationMonitoring.Foundations.LinearExtension
import all IsolationMonitoring.Foundations.FinRel
import all IsolationMonitoring.Foundations.Chain
import all IsolationMonitoring.Foundations.ListOrder
import all IsolationMonitoring.Foundations.RestrictedClosure
import all IsolationMonitoring.Foundations.Counting
import all IsolationMonitoring.Model.Op
import all IsolationMonitoring.Model.Txn
import all IsolationMonitoring.Model.History
import all IsolationMonitoring.Model.AbsHistory
import all IsolationMonitoring.Model.Abstraction
import all IsolationMonitoring.Model.Stream
import all IsolationMonitoring.Isolation.Axioms
import all IsolationMonitoring.Isolation.Level
import all IsolationMonitoring.Isolation.Hierarchy
import all IsolationMonitoring.Isolation.Restrict
import all IsolationMonitoring.Isolation.Finite
import all IsolationMonitoring.Isolation.Saturation
import all IsolationMonitoring.Database.Store
import all IsolationMonitoring.Database.Serial
import all IsolationMonitoring.Database.System
import all IsolationMonitoring.Checker.Offline
import all IsolationMonitoring.Checker.Online
import all IsolationMonitoring.Checker.Convert
import all IsolationMonitoring.Checker.Reference
import all IsolationMonitoring.Examples.Anomalies
import all IsolationMonitoring.Examples.Strictness
import all IsolationMonitoring.Machine.Cost
import all IsolationMonitoring.Machine.OnlineAlg
import all IsolationMonitoring.Machine.Rerun
import all IsolationMonitoring.Machine.Query
import all IsolationMonitoring.Machine.Space
import all IsolationMonitoring.Complexity.Params
import all IsolationMonitoring.Complexity.Bound
import all IsolationMonitoring.Targets
import all IsolationMonitoring.Monitoring.WriterFirst
import all IsolationMonitoring.Monitoring.Trace
import all IsolationMonitoring.Monitoring.Bits
import all IsolationMonitoring.Monitoring.Prefix
import all IsolationMonitoring.Monitoring.ArrivalOrder
import all IsolationMonitoring.Monitoring.Arrival
import all IsolationMonitoring.Monitoring.GoodArrival
import all IsolationMonitoring.Monitoring.TwoKeys.Family
import all IsolationMonitoring.Monitoring.TwoKeys.LowerBound
import all IsolationMonitoring.Monitoring.TwoKeys.BitBounds
import all IsolationMonitoring.Monitoring.NotFinal
import all IsolationMonitoring.Monitoring.SingleSession.Basic
import all IsolationMonitoring.Monitoring.SingleSession.ReadCommitted
import all IsolationMonitoring.Monitoring.SingleSession.StoreChecker
import all IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound
import all IsolationMonitoring.Monitoring.SingleSession.FewKeys
import all IsolationMonitoring.Monitoring.SingleSession.SharedState
import all IsolationMonitoring.Monitoring.SingleSession.Dichotomy
import all IsolationMonitoring.Monitoring.OneKey.Family
import all IsolationMonitoring.Monitoring.OneKey.Bound
import all IsolationMonitoring.Monitoring.Incremental.Program
import all IsolationMonitoring.Monitoring.Incremental.Checker
import all IsolationMonitoring.Monitoring.Incremental.Count
import all IsolationMonitoring.Monitoring.Incremental.LastWriter
import all IsolationMonitoring.Monitoring.Incremental.Total
import all IsolationMonitoring.Monitoring.Incremental.Families
import all IsolationMonitoring.Monitoring.Incremental.Reverse
import all IsolationMonitoring.Monitoring.Incremental.Examples
import all IsolationMonitoring.Monitoring.Forget.Insert
import all IsolationMonitoring.Monitoring.Forget.Push
import all IsolationMonitoring.Monitoring.Forget.NewReader
import all IsolationMonitoring.Monitoring.Forget.Dead
import all IsolationMonitoring.Monitoring.Forget.StateMap
import all IsolationMonitoring.Monitoring.Forget.Versions
import all IsolationMonitoring.Monitoring.Pending.Verdict
import all IsolationMonitoring.Monitoring.Pending.Embedding
import all IsolationMonitoring.Monitoring.Pending.Completion
import all IsolationMonitoring.Monitoring.Pending.Clean
import all IsolationMonitoring.Monitoring.Pending.Examples
import all IsolationMonitoring.Monitoring.Pending.Lateness
import all IsolationMonitoring.Monitoring.Staleness.Basic
import all IsolationMonitoring.Monitoring.Staleness.Checker
import all IsolationMonitoring.Monitoring.Staleness.Invariant
import all IsolationMonitoring.Monitoring.Staleness.Step
import all IsolationMonitoring.Monitoring.Staleness.Correct
import all IsolationMonitoring.Monitoring.Staleness.Size
import all IsolationMonitoring.Monitoring.Staleness.Serial
import all IsolationMonitoring.Monitoring.Staleness.Limits
import all IsolationMonitoring.Monitoring.Staleness.LowerBound
import all IsolationMonitoring.Monitoring.Staleness.LowerBoundCausal
import all IsolationMonitoring.Monitoring.Staleness.LowerBoundSessions
import all IsolationMonitoring.Monitoring.VectorTime.Basic
import all IsolationMonitoring.Monitoring.VectorTime.Family
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Axiom audit

The command `#assert_permitted_axioms` examines each declaration of the library, public or private.
The library is the root module `IsolationMonitoring` and the modules that it imports with a name
that starts with `IsolationMonitoring.`. The audit does not examine the test modules.

The command gives an error in each of these cases:

* A declaration uses an axiom that is not `propext`, `Classical.choice`, or `Quot.sound`. A `sorry`,
  a new `axiom`, or a use of `native_decide` causes this error.
* This file does not import a library module with `import all`. A plain import does not give the
  private declarations of the module. Thus this file must have one `import all` line for each
  library module.
* The number of declarations is less than a fixed lower limit. Then the module filter is not
  correct.

An error makes `lake test` fail.
-/

namespace IsolationMonitoring

open Lean Elab Command

meta section

/-- The axioms that the library can use. -/
def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The lower limit for the number of examined declarations. The public declarations alone are fewer
than this number. -/
def minDeclarations : Nat := 3500

/--
Examine each declaration, public or private, of each imported module with the name prefix
`IsolationMonitoring`. Give an error if this file does not import one of these modules with
`import all`, if a declaration uses an axiom that is not permitted, or if the number of declarations
is less than `minDeclarations`. Otherwise give the number of examined declarations and the number of
private declarations among them.
-/
elab "#assert_permitted_axioms" : command => do
  let env ← getEnv
  let library := env.header.modules.filter fun m => (`IsolationMonitoring).isPrefixOf m.module
  let partialImports := (library.filter fun m => !m.importAll).map (·.module)
  unless partialImports.isEmpty do
    throwError "the audit needs an `import all` line for each of these modules: {partialImports}"
  let mut count : Nat := 0
  let mut privateCount : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`IsolationMonitoring).isPrefixOf mod do continue
    count := count + 1
    if isPrivateName c then privateCount := privateCount + 1
    let axs ← collectAxioms c
    let notPermitted := axs.filter fun a => !permittedAxioms.contains a
    unless notPermitted.isEmpty do
      bad := bad.push (c, notPermitted)
  unless bad.isEmpty do
    throwError "declarations with axioms that are not permitted: {bad}"
  if count < minDeclarations then
    throwError "the audit found only {count} declarations; the module filter is not correct"
  logInfo m!"axiom audit: {count} declarations examined in {library.size} modules, \
    {privateCount} of them private, all axioms are permitted"

end

end IsolationMonitoring

#assert_permitted_axioms
