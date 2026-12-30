module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Checks of the lag-state counterexample

The examples check the two admissible inputs, their equal future classes, the lag-state
difference and the failure of relative exactness.
-/

namespace IsolationMonitoring.Optimal.Blind.ExactLimit

open IsolationMonitoring
open IsolationMonitoring.History
open IsolationMonitoring.OnlineChecker

#guard decide (Admissible.stale 2 mid)
#guard decide (Admissible.stale 2 right)

#guard (Optimal.Blind.Lag.checker 1 .si).run mid !=
  (Optimal.Blind.Lag.checker 1 .si).run right
#guard (Optimal.Blind.Lag.checker 1 .ser).run mid !=
  (Optimal.Blind.Lag.checker 1 .ser).run right
#guard (Optimal.Blind.Lag.checker 2 .si).run mid !=
  (Optimal.Blind.Lag.checker 2 .si).run right
#guard (Optimal.Blind.Lag.checker 2 .ser).run mid !=
  (Optimal.Blind.Lag.checker 2 .ser).run right

/-- Arrivals for the short continuation check. -/
def continuationArrivals : List (Arrival ℕ ℕ) :=
  (List.range 2).flatMap fun s =>
    ⟨s, Txn.nil⟩ :: (List.range 3).flatMap fun v =>
      [⟨s, ⟨[.read 0 v]⟩⟩, ⟨s, ⟨[.write 0 v]⟩⟩]

/-- Continuations with at most two arrivals. -/
def continuations : List (List (Arrival ℕ ℕ)) :=
  [[]] ++ continuationArrivals.map (· :: []) ++
    continuationArrivals.flatMap fun a => continuationArrivals.map fun b => [a, b]

/-- The reference search gives equal results on admissible extensions. -/
def referenceEqualOnContinuations : Bool :=
  continuations.all fun w =>
    let hm := decide (Admissible.stale 2 (mid ++ w))
    let hr := decide (Admissible.stale 2 (right ++ w))
    !hm || !hr ||
      (Reference.search .si (ofTrace (mid ++ w)) ==
        Reference.search .si (ofTrace (right ++ w)) &&
        Reference.search .ser (ofTrace (mid ++ w)) ==
          Reference.search .ser (ofTrace (right ++ w)))

#guard continuations.length == 211 && referenceEqualOnContinuations

example : Admissible.stale 2 mid := mid_stale 2

example : Admissible.stale 2 right := right_stale (by decide)

example : SameFutures (Admissible.stale 1) mid right := same_futures (by decide)

example :
    (Optimal.Blind.Lag.checker 1 .si).run mid ≠
      (Optimal.Blind.Lag.checker 1 .si).run right := lag_run_ne (by decide) .si

example : ¬ Distinguishable .si (Admissible.stale 2) mid right :=
  not_distinguishable (by decide)

example :
    ¬ (Optimal.Blind.Lag.checker 2 .si).ExactRel .si (Admissible.stale 2)
      (Admissible.stale 2) := not_exactRel (by decide) (by decide)

example :
    ¬ (Optimal.Blind.Lag.checker 1 .si).ExactRel .si (Admissible.stale 1)
      (Admissible.stale 1) := not_exactRel (by decide) (by decide)

example :
    ¬ (Optimal.Blind.Lag.checker 1 .ser).Exact .ser (Admissible.stale 1)
      (Admissible.stale 1) := not_exact (by decide) (by decide)

end IsolationMonitoring.Optimal.Blind.ExactLimit
