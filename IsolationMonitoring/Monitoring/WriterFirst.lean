module

public import IsolationMonitoring.Checker.Online

/-!
# Writer-first inputs

This file defines two assumptions about the arrival order of an online checker. Each assumption
speaks about the writer of each external read. The file `Monitoring/Trace.lean` contains the
lemmas about the two assumptions.

## Main definitions

* `Admissible.prefixResolved`: after each arrival, each external read has a writer. The writer
  can be the reader itself.
* `Admissible.writerFirst`: each external read has a writer among the earlier arrivals. Thus each
  writer arrives before its readers.

In the two definitions, the history is also differentiated, and each transaction is internally
consistent.
-/

@[expose] public section

namespace IsolationMonitoring.Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/--
The inputs with resolved reads in each prefix. The history is differentiated, and each
transaction is internally consistent. After each arrival, each external read has a writer. The
writer can be the reader itself: a transaction can read a value and then write the same value.
-/
def prefixResolved (l : List (Arrival κ ν)) : Prop :=
  (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    ∀ p : List (Arrival κ ν), p <+: l → (ofTrace p).ReadsResolved

/--
The writer-first inputs. The history is differentiated, and each transaction is internally
consistent. Each external read of an arrival has a writer among the earlier arrivals.
-/
def writerFirst (l : List (Arrival κ ν)) : Prop :=
  (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    ∀ (p : List (Arrival κ ν)) (a : Arrival κ ν), p ++ [a] <+: l →
      ∀ kv ∈ a.txn.extReads, ((ofTrace p).writer? kv.1 kv.2).isSome

end IsolationMonitoring.Admissible
