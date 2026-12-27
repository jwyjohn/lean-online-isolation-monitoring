module

public import IsolationMonitoring.Model.Txn

/-!
# Key-value stores

This file gives the operational model of a database state: a key-value store, and the atomic
execution of one transaction on a store.

## Main definitions

* `Store κ ν`: a store. A key has a value or no value.
* `runOps σ ops`: run the operations on the store `σ`. A write changes the store. A read must
  return the value that the store has. If a read returns a different value, the result is
  `none`.
* `Txn.exec T σ`: run the transaction `T` on the store `σ`.
* `Txn.apply T σ`: the store `σ` after the last writes of `T`.

## Main statements

* `Txn.exec_eq_some_iff`: the execution of `T` on `σ` is possible if and only if `T` is
  internally consistent and each external read of `T` returns the value of `σ`. The result is
  `T.apply σ`. This statement connects the operational model and the history model.
-/

@[expose] public section

namespace IsolationMonitoring

/-- A key-value store. -/
abbrev Store (κ ν : Type) := κ → Option ν

/-- The store with no value. -/
def Store.empty {κ ν : Type} : Store κ ν := fun _ => none

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- Run operations on a store. A read must return the value that the store has. -/
def runOps (σ : Store κ ν) : List (Op κ ν) → Option (Store κ ν)
  | [] => some σ
  | .read k v :: os => if σ k = some v then runOps σ os else none
  | .write k v :: os => runOps (Function.update σ k (some v)) os

/-- Run a transaction on a store. -/
def Txn.exec (T : Txn κ ν) (σ : Store κ ν) : Option (Store κ ν) := runOps σ T.ops

omit [DecidableEq ν] in
/-- The store after the last writes of a transaction. -/
def Txn.apply (T : Txn κ ν) (σ : Store κ ν) : Store κ ν := fun k => (T.lastWrite k).or (σ k)

/--
The run of `ops` on the store `σ` with the write buffer `w` on top. This is the general form of
`Txn.exec_eq_some_iff`.
-/
theorem runOps_overlay (w σ : Store κ ν) (ops : List (Op κ ν)) (σ' : Store κ ν) :
    runOps (fun k => (w k).or (σ k)) ops = some σ' ↔
      Txn.intConsAux w ops = true ∧ (∀ kv ∈ Txn.extReadsAux w ops, σ kv.1 = some kv.2) ∧
        σ' = fun k => (Txn.bufAux w ops k).or (σ k) := by
  induction ops generalizing w with
  | nil => simp [runOps, Txn.intConsAux, Txn.extReadsAux, Txn.bufAux, eq_comm]
  | cons o os ih =>
    cases o with
    | read k v =>
      cases hw : w k with
      | none =>
        by_cases hσ : σ k = some v
        · simp [runOps, Txn.intConsAux, Txn.extReadsAux, Txn.bufAux, hw, hσ, ih]
        · simp [runOps, Txn.intConsAux, Txn.extReadsAux, Txn.bufAux, hw, hσ]
      | some v' =>
        by_cases hv : v' = v
        · subst hv
          simp [runOps, Txn.intConsAux, Txn.extReadsAux, Txn.bufAux, hw, ih]
        · have hv' : ¬ v = v' := fun e => hv e.symm
          simp [runOps, Txn.intConsAux, Txn.extReadsAux, Txn.bufAux, hw, hv, hv']
    | write k v =>
      have hupd : Function.update (fun k' => (w k').or (σ k')) k (some v) =
          fun k' => ((Function.update w k (some v)) k').or (σ k') := by
        funext k'
        by_cases h : k' = k
        · subst h
          simp
        · simp [Function.update_of_ne h]
      simp only [runOps, Txn.intConsAux, Txn.extReadsAux, Txn.bufAux, hupd]
      exact ih _

namespace Txn

variable {T : Txn κ ν} {σ σ' : Store κ ν}

/--
The execution of `T` on `σ` is possible if and only if `T` is internally consistent and each
external read of `T` returns the value of `σ`. The result is `T.apply σ`.
-/
theorem exec_eq_some_iff :
    T.exec σ = some σ' ↔
      T.IntConsistent ∧ (∀ kv ∈ T.extReads, σ kv.1 = some kv.2) ∧ σ' = T.apply σ := by
  have h := runOps_overlay (fun _ => none) σ T.ops σ'
  simp only [Option.none_or] at h
  exact h

theorem exec_isSome_iff :
    (T.exec σ).isSome ↔ T.IntConsistent ∧ ∀ kv ∈ T.extReads, σ kv.1 = some kv.2 := by
  constructor
  · intro h
    obtain ⟨σ', hσ'⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨h₁, h₂, -⟩ := exec_eq_some_iff.mp hσ'
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [exec_eq_some_iff.mpr ⟨h₁, h₂, rfl⟩]
    rfl

theorem exec_eq_apply (h : T.exec σ = some σ') : σ' = T.apply σ := (exec_eq_some_iff.mp h).2.2

omit [DecidableEq ν] in
@[simp] theorem apply_nil (σ : Store κ ν) : (nil : Txn κ ν).apply σ = σ := by
  funext k
  simp [apply]

end Txn

end IsolationMonitoring
