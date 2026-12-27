module

public import IsolationMonitoring.Checker.Online

/-!
# Writer-first inputs

This file defines the writer-first inputs of an online checker. In a writer-first input, each
writer arrives before its readers.

## Main definitions

* `Admissible.writerFirst`: the history of the input is differentiated, each transaction is
  internally consistent, and after each arrival each external read has a writer.
-/

@[expose] public section

namespace IsolationMonitoring.Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/--
The writer-first inputs: the history is differentiated, each transaction is internally
consistent, and after each arrival each external read has a writer.
-/
def writerFirst (l : List (Arrival κ ν)) : Prop :=
  (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    ∀ p : List (Arrival κ ν), p <+: l → (ofTrace p).ReadsResolved

end IsolationMonitoring.Admissible
