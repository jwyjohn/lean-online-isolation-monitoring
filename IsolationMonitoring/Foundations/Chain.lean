module

public import IsolationMonitoring.Foundations.LinearExtension

/-!
# Chain decompositions

In a history, each session is a chain: the session order is a total order on the transactions
of one session. Data structures such as vector clocks, Tree Clocks, and CSSTs use this structure.
This file gives the basic definitions.

## Main definitions

* `ChainDecomp α ι`: each element of `α` has a chain in `ι` and a position in that chain.
* `ChainDecomp.lt`: the chain order. Two elements are related if they are on the same chain and
  the first element has the smaller position.
* `ChainDecomp.rel cross`: a chain DAG. It is the chain order together with the cross edges.

## Main statements

* `ChainDecomp.acyclic_lt`: the chain order is acyclic.
* `ChainDecomp.reflTransGen_rel_iff_of_chain_eq`: in an acyclic chain DAG, reachability between
  two elements of one chain is the comparison of their positions. Thus a data structure must
  store reachability only between different chains.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

/-- A chain decomposition: each element has a chain and a position, and the pair identifies it. -/
structure ChainDecomp (α ι : Type*) where
  /-- The chain of an element. -/
  chain : α → ι
  /-- The position of an element in its chain. -/
  pos : α → ℕ
  /-- The chain and the position identify the element. -/
  inj : ∀ a b, chain a = chain b → pos a = pos b → a = b

namespace ChainDecomp

variable {α ι : Type*} (D : ChainDecomp α ι) {cross : α → α → Prop} {a b : α}

/-- The chain order: same chain and smaller position. -/
def lt (a b : α) : Prop := D.chain a = D.chain b ∧ D.pos a < D.pos b

instance : IsStrictOrder α D.lt where
  irrefl := fun _ h => Nat.lt_irrefl _ h.2
  trans := fun _ _ _ hab hbc => ⟨hab.1.trans hbc.1, Nat.lt_trans hab.2 hbc.2⟩

/-- The chain order is acyclic. -/
theorem acyclic_lt : Acyclic D.lt := acyclic_of_le_strictOrder le_rfl

/-- A chain DAG: the chain order together with the cross edges. -/
def rel (cross : α → α → Prop) : α → α → Prop := D.lt ⊔ cross

/--
In an acyclic chain DAG, reachability between two elements of one chain is the comparison of
their positions.
-/
theorem reflTransGen_rel_iff_of_chain_eq (h : Acyclic (D.rel cross))
    (hc : D.chain a = D.chain b) : ReflTransGen (D.rel cross) a b ↔ D.pos a ≤ D.pos b := by
  constructor
  · intro hab
    by_contra hlt
    exact h.irrefl b (TransGen.head' (Or.inl ⟨hc.symm, Nat.lt_of_not_le hlt⟩) hab)
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact ReflTransGen.single (Or.inl ⟨hc, hlt⟩)
    · rw [D.inj a b hc heq]

end ChainDecomp

end IsolationMonitoring
