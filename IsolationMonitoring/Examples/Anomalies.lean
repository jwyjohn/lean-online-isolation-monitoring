module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Database.Serial

/-!
# Anomaly histories

This file contains the standard anomaly histories. Each history has an initial transaction that
writes the value `0` to the keys `x` and `y`. For each history, the reference checker gives the
strongest level that the history satisfies. The proofs use `decide`: the kernel runs the search
through all commit orders.

## Main definitions

* `nonMonotonicRead`: violates Read Committed.
* `fracturedRead`: satisfies Read Committed, violates Read Atomic.
* `causalityViolation`: satisfies Read Atomic, violates Causal Consistency.
* `longFork`: satisfies Causal Consistency, violates Prefix Consistency.
* `lostUpdate`: satisfies Prefix Consistency, violates Snapshot Isolation.
* `writeSkew`: satisfies Snapshot Isolation, violates Serializability.
* `serialHistory`: satisfies Serializability.
-/

@[expose] public section

namespace IsolationMonitoring.Examples

open History

/-- The key `x`. -/
abbrev x : ℕ := 0

/-- The key `y`. -/
abbrev y : ℕ := 1

/-- A read operation. -/
abbrev rd (k v : ℕ) : Op ℕ ℕ := .read k v

/-- A write operation. -/
abbrev wt (k v : ℕ) : Op ℕ ℕ := .write k v

/-- The initial transaction: it writes `0` to `x` and `y`. -/
abbrev init : Txn ℕ ℕ := ⟨[wt x 0, wt y 0]⟩

/--
The second session writes `x` and `y` in one transaction. The third session reads the new `y`
and then the old `x`.
-/
def nonMonotonicRead : History ℕ ℕ :=
  ⟨[[init], [⟨[rd x 0, wt x 1, wt y 1]⟩], [⟨[rd y 1, rd x 0]⟩]]⟩

/--
The second session writes `x` and `y` in one transaction. The third session reads the old `x`
and then the new `y`: it sees a part of the transaction.
-/
def fracturedRead : History ℕ ℕ :=
  ⟨[[init], [⟨[rd x 0, wt x 1, wt y 1]⟩], [⟨[rd x 0, rd y 1]⟩]]⟩

/--
The third session reads the new `x` and writes `y`. The fourth session reads the new `y`, but
the old `x`: it sees an effect without its cause.
-/
def causalityViolation : History ℕ ℕ :=
  ⟨[[init], [⟨[rd x 0, wt x 1]⟩], [⟨[rd x 1, wt y 1]⟩], [⟨[rd y 1, rd x 0]⟩]]⟩

/--
Two sessions write `x` and `y`. One reader sees only the new `x`. A second reader sees only the
new `y`. The two readers see the two writes in different orders.
-/
def longFork : History ℕ ℕ :=
  ⟨[[init], [⟨[wt x 1]⟩], [⟨[wt y 1]⟩], [⟨[rd x 1, rd y 0]⟩], [⟨[rd y 1, rd x 0]⟩]]⟩

/-- Two sessions read the old `x` and write a new `x`. One update is lost. -/
def lostUpdate : History ℕ ℕ :=
  ⟨[[init], [⟨[rd x 0, wt x 1]⟩], [⟨[rd x 0, wt x 2]⟩]]⟩

/-- Two sessions read the old `x` and the old `y`. One writes `x`, and the other writes `y`. -/
def writeSkew : History ℕ ℕ :=
  ⟨[[init], [⟨[rd x 0, rd y 0, wt x 1]⟩], [⟨[rd x 0, rd y 0, wt y 1]⟩]]⟩

/-- A history that a serial database can make. -/
def serialHistory : History ℕ ℕ :=
  ⟨[[init], [⟨[rd x 0, wt x 1]⟩, ⟨[rd y 2, wt y 3]⟩], [⟨[rd x 1, rd y 0, wt y 2]⟩]]⟩

/-! ### The inputs are differentiated and well-formed -/

theorem nonMonotonicRead_ok : nonMonotonicRead.Differentiated ∧ nonMonotonicRead.WellFormed := by
  decide +kernel

theorem fracturedRead_ok : fracturedRead.Differentiated ∧ fracturedRead.WellFormed := by
  decide +kernel

theorem causalityViolation_ok :
    causalityViolation.Differentiated ∧ causalityViolation.WellFormed := by
  decide +kernel

theorem longFork_ok : longFork.Differentiated ∧ longFork.WellFormed := by decide +kernel

theorem lostUpdate_ok : lostUpdate.Differentiated ∧ lostUpdate.WellFormed := by decide +kernel

theorem writeSkew_ok : writeSkew.Differentiated ∧ writeSkew.WellFormed := by decide +kernel

theorem serialHistory_ok : serialHistory.Differentiated ∧ serialHistory.WellFormed := by
  decide +kernel

/-! ### The classification of each history -/

theorem nonMonotonicRead_not_rc : ¬ nonMonotonicRead ⊨ .rc := by decide +kernel

theorem fracturedRead_rc : fracturedRead ⊨ .rc := by decide +kernel

theorem fracturedRead_not_ra : ¬ fracturedRead ⊨ .ra := by decide +kernel

theorem causalityViolation_ra : causalityViolation ⊨ .ra := by decide +kernel

theorem causalityViolation_not_cc : ¬ causalityViolation ⊨ .cc := by decide +kernel

theorem longFork_cc : longFork ⊨ .cc := by decide +kernel

theorem longFork_not_pc : ¬ longFork ⊨ .pc := by decide +kernel

theorem lostUpdate_pc : lostUpdate ⊨ .pc := by decide +kernel

theorem lostUpdate_not_si : ¬ lostUpdate ⊨ .si := by decide +kernel

theorem writeSkew_si : writeSkew ⊨ .si := by decide +kernel

theorem writeSkew_not_ser : ¬ writeSkew ⊨ .ser := by decide +kernel

theorem serialHistory_ser : serialHistory ⊨ .ser := by decide +kernel

/-- The history `serialHistory` has a serial schedule. The proof uses the adequacy theorem. -/
theorem serialHistory_serializable : serialHistory.Serializable :=
  (serializable_iff serialHistory_ok.1).mpr ⟨serialHistory_ok.2, serialHistory_ser⟩

/-- The history `writeSkew` has no serial schedule. -/
theorem writeSkew_not_serializable : ¬ writeSkew.Serializable :=
  fun h => writeSkew_not_ser ((serializable_iff writeSkew_ok.1).mp h).2

/-! ### The saturation checker gives the same verdicts for the weak levels -/

theorem saturation_nonMonotonicRead : Reference.saturation .rc nonMonotonicRead = false := by
  decide +kernel

theorem saturation_fracturedRead :
    Reference.saturation .rc fracturedRead = true ∧
      Reference.saturation .ra fracturedRead = false := by
  decide +kernel

theorem saturation_causalityViolation :
    Reference.saturation .ra causalityViolation = true ∧
      Reference.saturation .cc causalityViolation = false := by
  decide +kernel

theorem saturation_longFork : Reference.saturation .cc longFork = true := by decide +kernel

end IsolationMonitoring.Examples
