module

public import IsolationMonitoring.Examples.Anomalies
public import IsolationMonitoring.Monitoring.Incremental.LastWriter

/-!
# Examples for the conditions of the theorems

This file gives small closed inputs. For each input, one condition of a theorem is false, and the
conclusion of the theorem is also false.

## Main definitions

The complete inputs:

* `Incremental.duplicateInput`: a third arrival writes the same value as the first arrival.
* `Incremental.lateWriterInput`: a writer (`Incremental.lateWriter`) arrives after its reader.
* `Incremental.selfReaderInput`: the only transaction (`Incremental.selfReader`) reads the value of
  its own last write.
* `Incremental.selfReaderOutInput`: the last transaction (`Incremental.selfReaderOut`) reads from
  itself, and an inferred edge goes from it to the first transaction.
* `Incremental.lateSessionInput`: a transaction reads a value that a later transaction of the same
  session writes.
* `Incremental.crossedReadsInput`: two sessions write one key, and each session then reads the
  value of the other session.

The file also contains `Decidable` instances for the relations `rel`, `inferred`, and
`saturation` of a concrete history.

## Main statements

Growth and locality:

* `Incremental.growth_needs_differentiated`: an edge can disappear if the longer input is not
  differentiated.
* `Incremental.lateWriter_not_local`: an example in which locality fails. The input is clean, but
  it does not satisfy `prefixResolved`.
* `Incremental.selfReader_edge`, `Incremental.selfReaderOut_edge`: an edge can leave the new
  transaction if the input satisfies only `prefixResolved`.
* `Incremental.selfReader_no_reachability_query`: only the local test `selfRead` finds the
  violation of `selfReaderInput`.

The scope of the checkers. All these statements are for a correct implementation (`M.Correct`):

* `Incremental.checker_accepts_ser_violation`: at the level SER, the two checkers accept the
  writer-first input `crossedReadsInput`, which violates SER.
* `Incremental.checker_monitors_iff`, `Incremental.lastWriterChecker_monitors_iff`: let `M` be
  correct. On writer-first inputs, each checker monitors `I` if and only if `I ≤ cc`. The keys and
  the values are natural numbers.
* `Incremental.checker_not_monitors_clean`, `Incremental.lastWriterChecker_not_monitors_clean`: the
  checkers do not monitor a weak level on the set of all clean inputs. The input `lateSessionInput`
  shows this. The theorems do not give the largest set of inputs with correct verdicts.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History

/-! ### General lemmas -/

section General

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- The relation `so ∪ wr` of a concrete history is decidable. -/
instance (H : History κ ν) : DecidableRel H.toAbs.rel :=
  fun u v => decidable_of_iff ((u, v) ∈ H.toAbs.edges H.ids)
    (AbsHistory.mem_edges (toAbs_support H) u v)

/-- The inferred edges of a concrete history are decidable. -/
instance (H : History κ ν) (I : Level) : DecidableRel (H.toAbs.inferred I.premise) :=
  fun u v => decidable_of_iff ((u, v) ∈ H.toAbs.inferredEdges H.ids I)
    (iff_of_eq (congrFun (congrFun (AbsHistory.toRel_inferredEdges (toAbs_support H)) u) v))

/-- The saturation relation of a concrete history is decidable. -/
instance (H : History κ ν) (I : Level) : DecidableRel (H.toAbs.saturation I) :=
  fun u v => inferInstanceAs (Decidable (H.toAbs.rel u v ∨ H.toAbs.inferred I.premise u v))

end General

/-! ### Growth needs a differentiated input -/

/-- Session 1 writes `x := 1`, and session 2 reads `x = 1`. Key `x` is `0`. -/
def beforeDuplicate : List (Arrival ℕ ℕ) := [⟨1, ⟨[.write 0 1]⟩⟩, ⟨2, ⟨[.read 0 1]⟩⟩]

/-- The arrivals `beforeDuplicate`, and then session 0 also writes `x := 1`. -/
def duplicateInput : List (Arrival ℕ ℕ) := beforeDuplicate ++ [⟨0, ⟨[.write 0 1]⟩⟩]

/--
**Growth needs a differentiated input.** The third arrival of `duplicateInput` writes a value a
second time. The writer of the old read changes, and the edge from the first writer to the reader
disappears.
-/
theorem growth_needs_differentiated :
    beforeDuplicate <+: duplicateInput ∧ ¬ (ofTrace duplicateInput).Differentiated ∧
      ∀ I ∈ [Level.rc, Level.ra, Level.cc],
        (ofTrace beforeDuplicate).toAbs.saturation I ⟨1, 0⟩ ⟨2, 0⟩ ∧
          ¬ (ofTrace duplicateInput).toAbs.saturation I ⟨1, 0⟩ ⟨2, 0⟩ := by
  decide +kernel

/-! ### A writer that arrives after its reader -/

/-- The arrivals before the late writer. `A` writes `x := 1`. `R` reads `x = 1` from `A`, and it
reads `y = 7`, which has no writer at this time. Key `x` is `0`, and key `y` is `1`. -/
def beforeLateWriter : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨2, ⟨[.read 0 1, .read 1 7]⟩⟩]

/-- The late writer `B`. It writes `x := 2` and `y := 7`, and it reads nothing. -/
def lateWriter : Arrival ℕ ℕ := ⟨1, ⟨[.write 0 2, .write 1 7]⟩⟩

/-- The complete input: `A` and `R` arrive, and then the late writer `B` arrives. -/
def lateWriterInput : List (Arrival ℕ ℕ) := beforeLateWriter ++ [lateWriter]

/-- The complete input is clean, but it does not satisfy `prefixResolved`. -/
theorem lateWriterInput_not_prefixResolved :
    Targets.Clean lateWriterInput ∧ ¬ Admissible.prefixResolved lateWriterInput := by
  decide +kernel

/--
**An example in which locality fails.** The arrival of the late writer `B` adds the inferred edge
from `B` to `A` for the old reader `R`, for RA and for CC. The transaction `B` reads nothing. Thus
the edge is not an edge that the new transaction gives, and it leaves the new transaction.
-/
theorem lateWriter_not_local :
    ∀ I ∈ [Level.ra, Level.cc],
      (ofTrace lateWriterInput).toAbs.inferred I.premise
          (newId beforeLateWriter lateWriter) ⟨0, 0⟩ ∧
        ¬ (ofTrace beforeLateWriter).toAbs.saturation I
          (newId beforeLateWriter lateWriter) ⟨0, 0⟩ ∧
        (ofTrace lateWriterInput).toAbs.reads (newId beforeLateWriter lateWriter) = [] := by
  decide +kernel

/-! ### A transaction that reads the value of its own last write -/

/-- A transaction that reads `x = 1` and then writes `x := 1`. -/
def selfReader : Arrival ℕ ℕ := ⟨0, ⟨[.read 0 1, .write 0 1]⟩⟩

/-- The complete input with the one arrival `selfReader`. -/
def selfReaderInput : List (Arrival ℕ ℕ) := [selfReader]

/-- The input `selfReaderInput` satisfies `prefixResolved`, but it is not writer-first. The
write-read edge of the new transaction goes from the transaction to itself. The input violates each
weak level. -/
theorem selfReader_edge :
    Admissible.prefixResolved selfReaderInput ∧ ¬ Admissible.writerFirst selfReaderInput ∧
      ∀ I ∈ [Level.rc, Level.ra, Level.cc],
        (ofTrace selfReaderInput).toAbs.saturation I (newId [] selfReader) (newId [] selfReader) ∧
          ¬ ofTrace selfReaderInput ⊨ I := by
  decide +kernel

/-- The step for `selfReader` has one base edge and no inferred edge. Thus it makes no
`reachable` query, and only the local test finds the violation. -/
theorem selfReader_no_reachability_query :
    baseEdges ∅ selfReader = [(newId [] selfReader, newId [] selfReader)] ∧
      (∀ I ∈ [Level.rc, Level.ra, Level.cc],
        newEdges (fullRule I) ⟨∅, [], true⟩ selfReader = []) ∧
      selfRead ∅ selfReader = true := by
  decide +kernel

/-- A transaction that reads `y = 5` from itself and `x = 1` from an old transaction. It also
writes `x := 2`. -/
def selfReaderOut : Arrival ℕ ℕ :=
  ⟨1, ⟨[.read 1 5, .read 0 1, .write 0 2, .write 1 5]⟩⟩

/-- The one arrival before `selfReaderOut`: it writes `x := 1`. -/
def beforeSelfReaderOut : List (Arrival ℕ ℕ) := [⟨0, ⟨[.write 0 1]⟩⟩]

/-- The complete input: a writer of `x := 1` arrives, and then `selfReaderOut` arrives. -/
def selfReaderOutInput : List (Arrival ℕ ℕ) := beforeSelfReaderOut ++ [selfReaderOut]

/-- In `selfReaderOutInput`, an inferred edge goes from the new transaction to an old transaction.
The input satisfies `prefixResolved`, but it is not writer-first. -/
theorem selfReaderOut_edge :
    Admissible.prefixResolved selfReaderOutInput ∧ ¬ Admissible.writerFirst selfReaderOutInput ∧
      ∀ I ∈ [Level.rc, Level.ra, Level.cc],
        (ofTrace selfReaderOutInput).toAbs.inferred I.premise
          (newId beforeSelfReaderOut selfReaderOut) ⟨0, 0⟩ := by
  decide +kernel

/-! ### The scope of the checkers: the level -/

variable {I : Level} {M : ReachImpl TxnId}

/-- Session 0 writes `x := 1`, and session 1 writes `x := 2`. Then session 1 reads `x = 1`, and
session 0 reads `x = 2`. -/
def crossedReadsInput : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.write 0 2]⟩⟩, ⟨1, ⟨[.read 0 1]⟩⟩, ⟨0, ⟨[.read 0 2]⟩⟩]

/-- **The checkers are not correct at SER.** The input `crossedReadsInput` is writer-first, and it
violates SER. The two checkers accept it, for each correct implementation of the queries. -/
theorem checker_accepts_ser_violation (hM : M.Correct) :
    Admissible.writerFirst crossedReadsInput ∧ ¬ ofTrace crossedReadsInput ⊨ .ser ∧
      (checker .ser M).verdictAfter crossedReadsInput = true ∧
      (lastWriterChecker .ser M).verdictAfter crossedReadsInput = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [checker_verdictAfter_eq hM (ReachImpl.naive_correct TxnId)]
    decide +kernel
  · rw [lastWriterChecker, checkerOf_verdictAfter_eq hM (ReachImpl.naive_correct TxnId)]
    decide +kernel

/-- The arrivals of the anomaly history `Examples.longFork` are a writer-first input. The history
violates PC, SI, and SER. For these levels the two checkers accept the input, for each correct
implementation of the queries. -/
theorem checker_accepts_longFork (hM : M.Correct) (hI : ¬ I ≤ .cc) :
    Admissible.writerFirst Examples.longFork.arrivals ∧
      ¬ ofTrace Examples.longFork.arrivals ⊨ I ∧
      (checker I M).verdictAfter Examples.longFork.arrivals = true ∧
      (lastWriterChecker I M).verdictAfter Examples.longFork.arrivals = true := by
  have hpc : Level.pc ≤ I := by revert hI; cases I <;> decide
  refine ⟨by decide +kernel, fun hs => Examples.longFork_not_pc ?_, ?_, ?_⟩
  · exact (sat_ofTrace_arrivals Examples.longFork_ok.1).mp (hs.mono hpc)
  · rw [checker_verdictAfter_eq hM (ReachImpl.naive_correct TxnId)]
    revert hI
    cases I <;> decide +kernel
  · rw [lastWriterChecker, checkerOf_verdictAfter_eq hM (ReachImpl.naive_correct TxnId)]
    revert hI
    cases I <;> decide +kernel

/-- **The levels of the incremental checker.** Let the keys and the values be natural numbers, and
let `M` be correct. On writer-first inputs, the checker monitors the level `I` if and only if
`I ≤ cc`. -/
theorem checker_monitors_iff (hM : M.Correct) :
    (checker I M : OnlineChecker ℕ ℕ).Monitors I Admissible.writerFirst ↔ I ≤ .cc := by
  refine ⟨fun h => ?_, fun hI => checker_monitors_of_writerFirst hI hM⟩
  by_contra hI
  obtain ⟨hw, hv, hc, -⟩ := checker_accepts_longFork hM hI
  exact hv ((h _ hw).mp hc)

/-- **The levels of the checker with the last eligible writers.** The statement is the same as
`checker_monitors_iff`, also for a correct `M` and for natural numbers as keys and values. -/
theorem lastWriterChecker_monitors_iff (hM : M.Correct) :
    (lastWriterChecker I M : OnlineChecker ℕ ℕ).Monitors I Admissible.writerFirst ↔ I ≤ .cc := by
  refine ⟨fun h => ?_, fun hI => lastWriterChecker_monitors_of_writerFirst hI hM⟩
  by_contra hI
  obtain ⟨hw, hv, -, hc⟩ := checker_accepts_longFork hM hI
  exact hv ((h _ hw).mp hc)

/-! ### The scope of the checkers: the input -/

/-- A transaction reads `x = 1`, and then a later transaction of the same session writes
`x := 1`. -/
def lateSessionInput : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 1]⟩⟩, ⟨0, ⟨[.write 0 1]⟩⟩]

/-- The input `lateSessionInput` is clean, but it does not satisfy `prefixResolved`. It violates
each weak level, because the session edge and the write-read edge make a cycle. At each weak level,
the two checkers accept it, for each correct implementation of the queries. -/
theorem checker_accepts_lateSession (hM : M.Correct) (hI : I ≤ .cc) :
    Targets.Clean lateSessionInput ∧ ¬ Admissible.prefixResolved lateSessionInput ∧
      ¬ ofTrace lateSessionInput ⊨ I ∧
      (checker I M).verdictAfter lateSessionInput = true ∧
      (lastWriterChecker I M).verdictAfter lateSessionInput = true := by
  have hrc : Level.rc ≤ I := by cases I <;> decide
  have hv : ¬ ofTrace lateSessionInput ⊨ .rc := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun hs => hv (hs.mono hrc), ?_, ?_⟩
  · rw [checker_verdictAfter_eq hM (ReachImpl.naive_correct TxnId)]
    revert hI
    cases I <;> decide +kernel
  · rw [lastWriterChecker, checkerOf_verdictAfter_eq hM (ReachImpl.naive_correct TxnId)]
    revert hI
    cases I <;> decide +kernel

/-- **The set of all clean inputs is too large.** With a correct implementation, the incremental
checker does not monitor a weak level on this set. The theorem does not give the largest set of
inputs with correct verdicts. -/
theorem checker_not_monitors_clean (hM : M.Correct) (hI : I ≤ .cc) :
    ¬ (checker I M).Monitors I Targets.Clean := by
  intro h
  obtain ⟨hw, -, hv, hc, -⟩ := checker_accepts_lateSession hM hI
  exact hv ((h _ hw).mp hc)

/-- **The set of all clean inputs is too large** for the checker with the last eligible writers.
With a correct implementation, this checker does not monitor a weak level on this set. The theorem
does not give the largest set of inputs with correct verdicts. -/
theorem lastWriterChecker_not_monitors_clean (hM : M.Correct) (hI : I ≤ .cc) :
    ¬ (lastWriterChecker I M).Monitors I Targets.Clean := by
  intro h
  obtain ⟨hw, -, hv, -, hc⟩ := checker_accepts_lateSession hM hI
  exact hv ((h _ hw).mp hc)

end IsolationMonitoring.Incremental
