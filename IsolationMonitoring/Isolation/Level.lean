module

public import IsolationMonitoring.Isolation.Axioms
public import IsolationMonitoring.Model.Abstraction
public import Mathlib.Order.Basic

/-!
# Isolation levels

## Main definitions

* `Level`: the six isolation levels `rc` (Read Committed), `ra` (Read Atomic), `cc` (Causal
  Consistency), `pc` (Prefix Consistency), `si` (Snapshot Isolation), `ser` (Serializability).
  The order `I ≤ J` means that `J` is the stronger level.
* `Level.all`: the list of the six levels, from RC to SER.
* `Level.premise I`: the premise of the axiom of level `I`.
* `IsCommitOrder I H co`: `co` is a strict total order, contains `so ∪ wr`, and satisfies the
  axiom of level `I`.
* `AbsHistory.Sat H I`: the abstract history `H` satisfies level `I`: a commit order exists.
* `History.Sat H I`, notation `H ⊨ I`: the abstract history of the concrete history `H`
  satisfies level `I`. This statement speaks about the reads that have a writer in `H`.
* `History.Consistent H I`: `H` is well-formed and `H ⊨ I`.

## Main statements

* `Level.rc_le`, `Level.le_ser`: RC is the weakest level, and SER is the strongest level.
* `Level.premise_static`: for `I ≤ cc`, the premise does not depend on the commit order.
* `Level.ra_le_of_ne_rc` gives the lower bound RA for each level other than RC.
-/

@[expose] public section

namespace IsolationMonitoring

/-- The isolation levels. -/
inductive Level where
  /-- Read Committed. -/
  | rc
  /-- Read Atomic. -/
  | ra
  /-- Causal Consistency. -/
  | cc
  /-- Prefix Consistency. -/
  | pc
  /-- Snapshot Isolation. -/
  | si
  /-- Serializability. -/
  | ser
deriving DecidableEq, Repr

namespace Level

/-- The position of a level in the order of strength. -/
def rank : Level → ℕ
  | rc => 0
  | ra => 1
  | cc => 2
  | pc => 3
  | si => 4
  | ser => 5

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [rank] at h

/-- `I ≤ J`: the level `J` is stronger than the level `I`, or the two levels are equal. -/
instance : LinearOrder Level := LinearOrder.lift' rank rank_injective

theorem le_def {I J : Level} : I ≤ J ↔ I.rank ≤ J.rank := Iff.rfl

/-- Read Committed is the weakest level. -/
theorem rc_le (I : Level) : rc ≤ I := by cases I <;> decide

/-- Serializability is the strongest level. -/
theorem le_ser (I : Level) : I ≤ ser := by cases I <;> decide

/-- All levels of the framework. -/
def all : List Level := [rc, ra, cc, pc, si, ser]

variable {τ κ : Type*}

/-- The premise of the axiom of a level. Snapshot Isolation has the axioms Prefix and Conflict. -/
def premise : Level → Premise τ κ
  | rc => Premise.rc
  | ra => Premise.ra
  | cc => Premise.cc
  | pc => Premise.pc
  | si => Premise.pc ⊔ Premise.conflict
  | ser => Premise.ser

/-- The premises of Read Committed, Read Atomic, and Causal Consistency are static. -/
theorem premise_static {I : Level} (h : I ≤ cc) : (I.premise : Premise τ κ).Static := by
  cases I
  · exact Premise.static_rc
  · exact Premise.static_ra
  · exact Premise.static_cc
  all_goals exact absurd h (by decide)

end Level

variable {τ κ : Type*}

/-- `co` is a commit order that shows that `H` satisfies level `I`. -/
structure IsCommitOrder (I : Level) (H : AbsHistory τ κ) (co : τ → τ → Prop) : Prop where
  /-- The commit order is a strict total order. -/
  strictTotal : IsStrictTotalOrder τ co
  /-- The commit order contains `so ∪ wr`. -/
  rel_le : H.rel ≤ co
  /-- The commit order satisfies the axiom of the level. -/
  ax : AxiomHolds H co I.premise

/-- The abstract history `H` satisfies level `I`. -/
def AbsHistory.Sat (H : AbsHistory τ κ) (I : Level) : Prop := ∃ co, IsCommitOrder I H co

namespace History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- The concrete history `H` satisfies level `I`. -/
def Sat (H : History κ ν) (I : Level) : Prop := H.toAbs.Sat I

@[inherit_doc] scoped infix:50 " ⊨ " => History.Sat

/-- The concrete history `H` is well-formed and satisfies level `I`. -/
def Consistent (H : History κ ν) (I : Level) : Prop := H.WellFormed ∧ H ⊨ I

theorem sat_def {H : History κ ν} {I : Level} : H ⊨ I ↔ H.toAbs.Sat I := Iff.rfl

end History

/-! ### The levels above RC -/

/-- Each level other than RC implies RA. -/
theorem Level.ra_le_of_ne_rc {I : Level} (h : I ≠ .rc) : .ra ≤ I := by
  cases I <;> simp_all [Level.le_def, Level.rank]

end IsolationMonitoring
