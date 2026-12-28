module

public import IsolationMonitoring.Monitoring.Trace

/-!
# General lemmas

This file contains the general lemmas that the modules in `Monitoring/Pending` use and that
`Monitoring/Trace.lean` does not contain. The lemmas do not speak about verdicts.

## Main statements

* `differentiated_iff`: a history is differentiated if and only if two transactions with the same
  last write of a key are equal.
* `writer?_eq_none_iff`: a value has no writer if and only if it is not the last write of the key
  in any transaction.
* `clean_readsResolved`: each external read of a clean input has a writer.
* `rc_le`, `le_ser`: RC is the weakest level, and SER is the strongest level.
-/

@[expose] public section

namespace IsolationMonitoring.Pending

open History

/-! ### General lemmas -/

variable {κ ν : Type} [DecidableEq κ] {H : History κ ν}

/-- A history is differentiated if and only if two transactions with the same last write of a key
are equal. -/
theorem differentiated_iff : H.Differentiated ↔
    ∀ a ∈ H, ∀ b ∈ H, ∀ k v, (H.txn a).lastWrite k = some v → (H.txn b).lastWrite k = some v →
      a = b := by
  classical
  constructor
  · intro h a ha b hb k v hav hbv
    exact h.eq ha hb hav hbv
  · intro h a ha b hb hne k hk heq
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
    exact hne (h a (mem_ids.mp ha) b (mem_ids.mp hb) k v hv (heq ▸ hv))

/-- A value has no writer if and only if it is not the last write of the key in any
transaction. -/
theorem writer?_eq_none_iff [DecidableEq ν] {k : κ} {v : ν} :
    H.writer? k v = none ↔ ∀ t ∈ H, (H.txn t).lastWrite k ≠ some v := by
  simp [writer?, List.find?_eq_none]

/-- Each external read of a clean input has a writer. -/
theorem clean_readsResolved {l : List (Arrival ℕ ℕ)} (h : Targets.Clean l) :
    (ofTrace l).ReadsResolved := (Targets.clean_iff.mp h).2.2

/-- RC is the weakest level. -/
theorem rc_le (I : Level) : Level.rc ≤ I := by cases I <;> decide

/-- SER is the strongest level. -/
theorem le_ser (I : Level) : I ≤ Level.ser := by cases I <;> decide

end IsolationMonitoring.Pending
