module

public import IsolationMonitoring.Model.Stream
public import IsolationMonitoring.Monitoring.Bits
public import Mathlib.Basic.Finite.Prod

/-!
# Finite sets of traces

A bit bound has a meaning only for a set of inputs on which a checker can use a finite number of
bits. This file gives a sufficient condition for a finite set of traces.

## Main statements

* `OneKey.finite_setOf_trace`: the traces with a bound on the size are a finite set. The bound
  limits the arrivals, the session indices, the transaction sizes, the keys, and the values.
-/

@[expose] public section

namespace IsolationMonitoring.OneKey

variable {κ ν : Type}

/-! ### General lemmas -/

/--
Let `K` be a finite set of keys and `V` a finite set of values. Consider the traces with at most
`n` arrivals, session indices less than `k`, and at most `m` operations in each transaction. If
the operations use only `K` and `V`, then these traces are a finite set.
-/
theorem finite_setOf_trace {K : Set κ} {V : Set ν} (hK : K.Finite) (hV : V.Finite) (n k m : ℕ) :
    {l : List (Arrival κ ν) | l.length ≤ n ∧ ∀ a ∈ l, a.sid < k ∧ a.txn.ops.length ≤ m ∧
      ∀ o ∈ a.txn.ops, o.key ∈ K ∧ o.val ∈ V}.Finite := by
  refine finite_setOf_list_of_forall_mem (s := {a : Arrival κ ν | a.sid < k ∧
    a.txn.ops.length ≤ m ∧ ∀ o ∈ a.txn.ops, o.key ∈ K ∧ o.val ∈ V}) ?_ n
  have hop : {o : Op κ ν | o.key ∈ K ∧ o.val ∈ V}.Finite := by
    refine (((hK.prod hV).image fun x => Op.read x.1 x.2).union
      ((hK.prod hV).image fun x => Op.write x.1 x.2)).subset ?_
    rintro (⟨x, v⟩ | ⟨x, v⟩) ⟨hx, hv⟩
    · exact Or.inl ⟨(x, v), ⟨hx, hv⟩, rfl⟩
    · exact Or.inr ⟨(x, v), ⟨hx, hv⟩, rfl⟩
  refine (((Set.finite_lt_nat k).prod (finite_setOf_list_of_forall_mem hop m)).image
    fun x => (⟨x.1, ⟨x.2⟩⟩ : Arrival κ ν)).subset ?_
  rintro ⟨s, ⟨ops⟩⟩ ⟨hs, hlen, hops⟩
  exact ⟨(s, ops), ⟨hs, hlen, hops⟩, rfl⟩

end IsolationMonitoring.OneKey
