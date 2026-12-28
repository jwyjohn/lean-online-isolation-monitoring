module

public import IsolationMonitoring.Machine.Cost
public import IsolationMonitoring.Foundations.FinRel
public import Cslib.Foundations.Control.Monad.Free

/-!
# Query programs for incremental reachability

The checkers for the weak levels add edges to a graph and ask if one node reaches a different
node. A data structure (a vector clock, a Tree Clock, a CSST) gives these two operations.
This file separates the algorithm from the data structure. The algorithm is a program that
makes queries. A data structure is an implementation of the queries with costs.

## Main definitions

* `ReachQuery α`: the two queries `addEdge u v` and `reachable u v`.
* `ReachProg α β`: a program that makes queries and returns a value of type `β`. It uses the
  free monad `Cslib.FreeM`.
* `ReachImpl α`: an implementation: a state type, the two operations with costs, and the
  relation that a state represents.
* `ReachImpl.Correct M`: the operations of `M` agree with the relation.
* `ReachImpl.run M p s`: run the program `p` on the implementation `M` from the state `s`.
* `ReachImpl.numQueries M p s`: the number of queries of this run.
* `ReachImpl.naive`: the implementation with an edge list and the reference reachability test.

## Main statements

* `ReachImpl.run_eq`: let two correct implementations run the same program from states that
  represent the same relation. Then they return the same value, and their last states represent
  the same relation. Thus the correctness of a checker does not depend on the data structure.
* `ReachImpl.numQueries_eq`: under the same conditions, the two runs have the same number of
  queries.
* `ReachImpl.run_time_le`: if each operation uses at most `c` time units, the run uses at most
  `c * numQueries` time units.
* `ReachImpl.run_bind`, `ReachImpl.numQueries_bind`: the run and the number of queries of a
  sequence of two programs.
* `ReachImpl.naive_correct`: the naive implementation is correct.
-/

@[expose] public section

namespace IsolationMonitoring

open Cslib Cslib.Algorithms.Lean Relation

/-- The queries of incremental reachability. -/
inductive ReachQuery (α : Type) : Type → Type where
  /-- Add the edge `(u, v)`. -/
  | addEdge (u v : α) : ReachQuery α PUnit
  /-- Does `u` reach `v` in zero or more steps? -/
  | reachable (u v : α) : ReachQuery α Bool

/-- A program that makes reachability queries. -/
abbrev ReachProg (α β : Type) := FreeM (ReachQuery α) β

namespace ReachProg

variable {α : Type}

/-- The program that adds one edge. -/
def addEdge (u v : α) : ReachProg α PUnit := FreeM.lift (ReachQuery.addEdge u v)

/-- The program that makes one reachability query. -/
def reachable (u v : α) : ReachProg α Bool := FreeM.lift (ReachQuery.reachable u v)

end ReachProg

/-- An implementation of incremental reachability with costs. -/
structure ReachImpl (α : Type) where
  /-- The states of the data structure. -/
  State : Type
  /-- The state with no edge. -/
  empty : State
  /-- Add an edge. -/
  addEdge : State → α → α → TimeM ℕ State
  /-- Answer a reachability query. -/
  reachable : State → α → α → TimeM ℕ Bool
  /-- The relation that a state represents. -/
  rel : State → α → α → Prop

namespace ReachImpl

variable {α β : Type}

/-- The operations agree with the relation that the state represents. -/
structure Correct (M : ReachImpl α) : Prop where
  /-- The empty state represents the empty relation. -/
  rel_empty : M.rel M.empty = fun _ _ => False
  /-- `addEdge` adds one edge to the relation. -/
  rel_addEdge : ∀ s u v, M.rel (M.addEdge s u v).ret = M.rel s ⊔ Rel.edge u v
  /-- `reachable` answers reachability in the relation. -/
  reachable_iff : ∀ s u v, (M.reachable s u v).ret = true ↔ ReflTransGen (M.rel s) u v

/-- Run a program on an implementation. The result contains the value and the last state. -/
def run (M : ReachImpl α) : ReachProg α β → M.State → TimeM ℕ (β × M.State)
  | .pure b, s => pure (b, s)
  | .liftBind (.addEdge u v) k, s => M.addEdge s u v >>= fun s' => run M (k PUnit.unit) s'
  | .liftBind (.reachable u v) k, s => M.reachable s u v >>= fun b => run M (k b) s

/-- The number of queries of a run. -/
def numQueries (M : ReachImpl α) : ReachProg α β → M.State → ℕ
  | .pure _, _ => 0
  | .liftBind (.addEdge u v) k, s => 1 + numQueries M (k PUnit.unit) (M.addEdge s u v).ret
  | .liftBind (.reachable u v) k, s => 1 + numQueries M (k (M.reachable s u v).ret) s

variable {M M₁ M₂ : ReachImpl α}

/--
**Independence of the data structure.** Let two correct implementations run the same program from
states that represent the same relation. Then they return the same value, and the last states
represent the same relation.
-/
theorem run_eq (h₁ : M₁.Correct) (h₂ : M₂.Correct) (p : ReachProg α β) (s₁ : M₁.State)
    (s₂ : M₂.State) (hrel : M₁.rel s₁ = M₂.rel s₂) :
    (M₁.run p s₁).ret.1 = (M₂.run p s₂).ret.1 ∧
      M₁.rel (M₁.run p s₁).ret.2 = M₂.rel (M₂.run p s₂).ret.2 := by
  induction p generalizing s₁ s₂ with
  | pure b => exact ⟨rfl, hrel⟩
  | liftBind op k ih =>
    cases op with
    | addEdge u v =>
      simp only [run, TimeM.ret_bind]
      exact ih _ _ _ (by rw [h₁.rel_addEdge, h₂.rel_addEdge, hrel])
    | reachable u v =>
      have hb : (M₁.reachable s₁ u v).ret = (M₂.reachable s₂ u v).ret := by
        rw [Bool.eq_iff_iff, h₁.reachable_iff, h₂.reachable_iff, hrel]
      simp only [run, TimeM.ret_bind, hb]
      exact ih _ _ _ hrel

/-- From states that represent the same relation, two correct implementations of the same program
use the same number of queries. -/
theorem numQueries_eq (h₁ : M₁.Correct) (h₂ : M₂.Correct) (p : ReachProg α β) (s₁ : M₁.State)
    (s₂ : M₂.State) (hrel : M₁.rel s₁ = M₂.rel s₂) :
    M₁.numQueries p s₁ = M₂.numQueries p s₂ := by
  induction p generalizing s₁ s₂ with
  | pure b => rfl
  | liftBind op k ih =>
    cases op with
    | addEdge u v =>
      simp only [numQueries]
      rw [ih _ _ _ (by rw [h₁.rel_addEdge, h₂.rel_addEdge, hrel])]
    | reachable u v =>
      have hb : (M₁.reachable s₁ u v).ret = (M₂.reachable s₂ u v).ret := by
        rw [Bool.eq_iff_iff, h₁.reachable_iff, h₂.reachable_iff, hrel]
      simp only [numQueries, hb]
      rw [ih _ _ _ hrel]

/-- If each operation uses at most `c` time units, the run uses at most `c * numQueries`. -/
theorem run_time_le (c : ℕ) (hadd : ∀ s u v, (M.addEdge s u v).time ≤ c)
    (hreach : ∀ s u v, (M.reachable s u v).time ≤ c) (p : ReachProg α β) (s : M.State) :
    (M.run p s).time ≤ c * M.numQueries p s := by
  induction p generalizing s with
  | pure b => simp [run]
  | liftBind op k ih =>
    cases op with
    | addEdge u v =>
      simp only [run, numQueries, TimeM.time_bind]
      have h₁ := hadd s u v
      have h₂ := ih PUnit.unit (M.addEdge s u v).ret
      rw [Nat.mul_add, Nat.mul_one]
      omega
    | reachable u v =>
      simp only [run, numQueries, TimeM.time_bind]
      have h₁ := hreach s u v
      have h₂ := ih (M.reachable s u v).ret s
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- The run of a sequence: run the first program, then run the second program on its result. -/
theorem run_bind {γ : Type} (M : ReachImpl α) (p : ReachProg α β) (f : β → ReachProg α γ)
    (s : M.State) : M.run (p >>= f) s = M.run p s >>= fun x => M.run (f x.1) x.2 := by
  induction p generalizing s with
  | pure b => simp [ReachImpl.run]
  | liftBind op k ih =>
    cases op with
    | addEdge u v =>
      change (M.addEdge s u v >>= fun s' => M.run (k PUnit.unit >>= f) s') = _
      simp only [ih, ReachImpl.run, bind_assoc]
    | reachable u v =>
      change (M.reachable s u v >>= fun b => M.run (k b >>= f) s) = _
      simp only [ih, ReachImpl.run, bind_assoc]

/-- The number of queries of a sequence is the sum of the numbers of the two parts. -/
theorem numQueries_bind {γ : Type} (M : ReachImpl α) (p : ReachProg α β) (f : β → ReachProg α γ)
    (s : M.State) :
    M.numQueries (p >>= f) s =
      M.numQueries p s + M.numQueries (f (M.run p s).ret.1) (M.run p s).ret.2 := by
  induction p generalizing s with
  | pure b => simp [ReachImpl.numQueries, ReachImpl.run]
  | liftBind op k ih =>
    cases op with
    | addEdge u v =>
      change 1 + M.numQueries (k PUnit.unit >>= f) (M.addEdge s u v).ret = _
      simp only [ih, ReachImpl.numQueries, ReachImpl.run, TimeM.ret_bind, Nat.add_assoc]
    | reachable u v =>
      change 1 + M.numQueries (k (M.reachable s u v).ret >>= f) s = _
      simp only [ih, ReachImpl.numQueries, ReachImpl.run, TimeM.ret_bind, Nat.add_assoc]

/-- The naive implementation: an edge list and the reference reachability test. -/
def naive (α : Type) [DecidableEq α] : ReachImpl α where
  State := FinRel α
  empty := []
  addEdge E u v := TimeM.tick 1 >>= fun _ => pure ((u, v) :: E)
  reachable E u v := TimeM.tick (E.length * E.length + 1) >>= fun _ => pure (E.reachable u v)
  rel := FinRel.toRel

/-- The naive implementation is correct. -/
theorem naive_correct (α : Type) [DecidableEq α] : (naive α).Correct where
  rel_empty := by
    funext a b
    simp [naive, FinRel.toRel]
  rel_addEdge := fun (E : FinRel α) u v => by
    funext a b
    apply propext
    change (a, b) ∈ (u, v) :: E ↔ (a, b) ∈ E ∨ (a = u ∧ b = v)
    rw [List.mem_cons, Prod.mk.injEq]
    exact or_comm
  reachable_iff := fun (E : FinRel α) u v => FinRel.reachable_iff E

end ReachImpl

end IsolationMonitoring
