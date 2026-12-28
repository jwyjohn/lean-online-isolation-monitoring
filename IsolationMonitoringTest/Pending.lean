module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for verdicts with three values

The checks run the reference checkers and the checkers with three verdict values on the inputs of
`Monitoring/Pending/Examples.lean` and `Monitoring/Pending/Lateness.lean`. A search through small
clean extensions examines the exact rule.

## Main definitions

* `levelVerdicts`, `simpleVerdicts`, `exactVerdicts`: the verdicts of the search checker, of the
  simple checker, and of the exact checker for the six levels.
* `smallArrivals`, `smallExtensions`: arrivals with one or two operations on key 0, and the clean
  extensions of an input by one of these arrivals.
* `smallInputs`: the inputs of the comparison with the exact rule.
* `writerExtensions`: the extensions by at most two writers of the comparison.
* `searchVerdicts`: the levels that some clean extension from `writerExtensions` satisfies.
-/

namespace IsolationMonitoring.Pending

open History

/-- The verdicts of the search checker for the six levels, from RC to SER. -/
def levelVerdicts (H : History ℕ ℕ) : List Bool := Level.all.map fun I => Reference.search I H

/-- The verdicts of the simple checker for the six levels. -/
def simpleVerdicts (l : List (Arrival ℕ ℕ)) : List Verdict :=
  Level.all.map fun I => (simpleChecker I).verdictAfter l

/-- The verdicts of the exact checker for the six levels. -/
def exactVerdicts (l : List (Arrival ℕ ℕ)) : List Verdict :=
  Level.all.map fun I => (exactChecker I).verdictAfter l

/-! ### Two values are not sufficient -/

#guard decide (Targets.Clean (lateRead ++ [⟨1, lateWriter⟩]))
#guard decide (Targets.Clean (lateRead ++ [⟨0, lateWriter⟩]))
#guard levelVerdicts (ofTrace (lateRead ++ [⟨1, lateWriter⟩])) = List.replicate 6 true
#guard levelVerdicts (ofTrace (lateRead ++ [⟨0, lateWriter⟩])) = List.replicate 6 false
#guard exactVerdicts lateRead = List.replicate 6 .pending
#guard exactVerdicts (lateRead ++ [⟨1, lateWriter⟩]) = List.replicate 6 .satisfied
#guard exactVerdicts (lateRead ++ [⟨0, lateWriter⟩]) = List.replicate 6 .violated

/-! ### The simple rule is not complete -/

#guard levelVerdicts (ofTrace hiddenRa) = List.replicate 6 true
#guard levelVerdicts (completion (ofTrace hiddenRa)) = [true, false, false, false, false, false]
#guard simpleVerdicts hiddenRa = List.replicate 6 .pending
#guard exactVerdicts hiddenRa =
  [.pending, .violated, .violated, .violated, .violated, .violated]

#guard levelVerdicts (ofTrace hiddenRc) = List.replicate 6 true
#guard levelVerdicts (completion (ofTrace hiddenRc)) = List.replicate 6 false
#guard simpleVerdicts hiddenRc = List.replicate 6 .pending
#guard exactVerdicts hiddenRc = List.replicate 6 .violated

#guard simpleVerdicts openSession = List.replicate 6 .violated

/-! ### Conditions that are necessary -/

-- The input has no clean extension. The search accepts its completion.
#guard exactVerdicts inconsistentRead = List.replicate 6 .violated
#guard levelVerdicts (completion (ofTrace inconsistentRead)) = List.replicate 6 true
-- An overwritten write does not resolve a read of a different transaction.
#guard missing (ofTrace overwrittenWrite) = [(0, 1)]
-- A read after a write of the same key is not external.
#guard missing (ofTrace [⟨0, ⟨[.write 0 1, .read 0 1, .write 0 2]⟩⟩]) = []

/-! ### Small clean extensions of one input -/

/-- The arrivals with one or two operations on key 0 and the values 1, 2, and 3, in the sessions
0, 1, and 2. -/
def smallArrivals : List (Arrival ℕ ℕ) :=
  let ops : List (Op ℕ ℕ) := [1, 2, 3].flatMap fun v => [.read 0 v, .write 0 v]
  let txns : List (Txn ℕ ℕ) :=
    (ops.map fun a => ⟨[a]⟩) ++ ops.flatMap fun a => ops.map fun b => ⟨[a, b]⟩
  [0, 1, 2].flatMap fun s => txns.map fun T => ⟨s, T⟩

/-- The clean extensions of `l` by one small arrival. -/
def smallExtensions (l : List (Arrival ℕ ℕ)) : List (List (Arrival ℕ ℕ)) :=
  (smallArrivals.map fun a => l ++ [a]).filter fun m => Targets.Clean m

#guard (smallExtensions hiddenRa).length = 21
-- Each small clean extension violates RA and the stronger levels.
#guard (smallExtensions hiddenRa).all fun m =>
  (levelVerdicts (ofTrace m)).drop 1 = List.replicate 5 false
-- Some small clean extension satisfies RC, and some small clean extension violates RC.
#guard (smallExtensions hiddenRa).any fun m => Reference.search .rc (ofTrace m)
#guard (smallExtensions hiddenRa).any fun m => !Reference.search .rc (ofTrace m)

/-! ### The exact rule agrees with a search through small extensions -/

/-- The inputs with at most two arrivals from a list of five transactions, in the sessions 0
and 1. The transactions use key 0 and the values 1 and 2. -/
def smallInputs : List (List (Arrival ℕ ℕ)) :=
  let txns : List (Txn ℕ ℕ) := [⟨[.read 0 1]⟩, ⟨[.read 0 1, .read 0 2]⟩,
    ⟨[.read 0 2, .read 0 1]⟩, ⟨[.read 0 1, .write 0 2]⟩, ⟨[.write 0 1]⟩]
  let arrivals : List (Arrival ℕ ℕ) := [0, 1].flatMap fun s => txns.map fun T => ⟨s, T⟩
  [] :: (arrivals.map fun a => [a]) ++ arrivals.flatMap fun a => arrivals.map fun b => [a, b]

/-- The extensions of the comparison. The first is the empty extension. Then the list has each
extension by one writer of the value 1 or 2 of key 0. The last extensions have one writer of each
value, in the two orders. The writers are in the sessions from 0 to 3. The list does not depend on
the function `missing`. -/
def writerExtensions : List (List (Arrival ℕ ℕ)) :=
  let writers (v : ℕ) : List (Arrival ℕ ℕ) :=
    (List.range 4).map fun s => ⟨s, ⟨[.write 0 v]⟩⟩
  let pairs (v v' : ℕ) : List (List (Arrival ℕ ℕ)) :=
    (writers v).flatMap fun a => (writers v').map fun b => [a, b]
  [] :: ((writers 1 ++ writers 2).map fun a => [a]) ++ pairs 1 2 ++ pairs 2 1

/-- For each level: `true` if some clean extension of `l` from `writerExtensions` satisfies the
level. -/
def searchVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  let clean := (writerExtensions.map fun w => l ++ w).filter fun m => Targets.Clean m
  Level.all.map fun I => clean.any fun m => Reference.search I (ofTrace m)

#guard smallInputs.length = 111
-- The exact checker gives `violated` if and only if no small clean extension satisfies the level.
#guard smallInputs.all fun l => (exactVerdicts l).map (· != .violated) = searchVerdicts l
-- The comparison is not empty: the exact checker and the simple checker differ on some input.
#guard smallInputs.any fun l => exactVerdicts l ≠ simpleVerdicts l

/-! ### Violating extensions and arrival orders -/

-- The reader is the writer. The extension satisfies `prefixResolved` but is not writer-first.
#guard
  let l : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 7, .write 0 7]⟩⟩] ++ staleArrivals 1 2
  decide (Admissible.prefixResolved l) && !decide (Admissible.writerFirst l) &&
    exactVerdicts l = List.replicate 6 .violated
-- The writer arrives first. The input satisfies all six levels, and the extension violates them.
#guard
  let l : List (Arrival ℕ ℕ) := [⟨0, lateWriter⟩] ++ lateRead
  decide (Admissible.writerFirst (l ++ staleArrivals 2 3)) &&
    exactVerdicts l = List.replicate 6 .satisfied &&
      exactVerdicts (l ++ staleArrivals 2 3) = List.replicate 6 .violated
-- The exact checker gives `satisfied` for a clean input that is not in an arrival order.
#guard !decide (Admissible.prefixResolved (lateRead ++ [⟨1, lateWriter⟩]))

/-! ### A lateness bound -/

#guard decide (Expired 1 expiredRead)
#guard decide (¬ Expired 2 expiredRead)
#guard decide (LatenessBound 1 (lateRead ++ [⟨1, lateWriter⟩]))
#guard decide (¬ LatenessBound 0 (lateRead ++ [⟨1, lateWriter⟩]))
#guard (boundedChecker 1 .ser).verdictAfter expiredRead = .violated
#guard (boundedChecker 1 .ser).defer.verdictAfter expiredRead = .pending
#guard (boundedChecker 2 .ser).verdictAfter expiredRead = .pending
#guard (boundedChecker 1 .ser).verdictAfter lateRead = .pending
#guard (boundedChecker 1 .ser).verdictAfter (lateRead ++ [⟨1, lateWriter⟩]) = .satisfied
#guard (exactChecker .ser).verdictAfter expiredRead = .pending
-- The bound 0 does not say that the input is clean.
#guard decide (LatenessBound 0 lateRead) && !decide (Targets.Clean lateRead)
-- With the bound 0, the reader can be the writer. The input is not writer-first.
#guard decide (CleanWithin 0 [⟨0, ⟨[.read 0 7, .write 0 7]⟩⟩])
#guard decide (¬ Admissible.writerFirst [(⟨0, ⟨[.read 0 7, .write 0 7]⟩⟩ : Arrival ℕ ℕ)])

end IsolationMonitoring.Pending
