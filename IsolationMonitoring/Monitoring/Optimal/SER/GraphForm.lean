module

public import IsolationMonitoring.Monitoring.Optimal.NoBlindOverwrite

/-!
# Serializability as a condition on a graph

With blind overwrites, an acyclic `serGraph` can occur in a history that violates SER.
On `resolvedUpdate` and `noBlindOverwrite`, the writers of each key form a chain if the
graph is acyclic. Then each strict total order that contains the graph is a commit order.

* `IsCommitOrder.serGraph_le` and `AbsHistory.Sat.acyclic_serGraph` give the necessary
  condition for each abstract history.
* `Admissible.resolvedUpdate.sat_ser_iff` and `Admissible.noBlindOverwrite.sat_ser_iff`
  give the equivalence for the two input sets.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {τ κ' : Type*} {H : AbsHistory τ κ'} {co : τ → τ → Prop}

/-- A commit order for Serializability contains the dependency graph. If a child precedes
another reader of the same version, the axiom puts the child before its parent. -/
theorem IsCommitOrder.serGraph_le (hco : IsCommitOrder .ser H co) : H.serGraph ≤ co := by
  have := hco.strictTotal
  rintro t₃ t₂ (h | ⟨k, t₁, hr, hc, hne⟩)
  · exact hco.rel_le _ _ h
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    have h₁₂ : co t₁ t₂ := hco.rel_le _ _ hc.rel
    have hne₁ : t₂ ≠ t₁ := fun e => Std.Irrefl.irrefl (r := co) t₁ (e ▸ h₁₂)
    by_contra hn
    have h₂₃ : co t₂ t₃ := by
      by_contra h'
      exact hne (Std.Trichotomous.trichotomous (r := co) t₂ t₃ h' hn)
    have h₂₁ : co t₂ t₁ := hco.ax t₃ j k t₁ t₂ hj hne₁ hc.2 h₂₃
    exact Std.Irrefl.irrefl (r := co) t₁ (IsTrans.trans _ _ _ h₁₂ h₂₁)

/-- If a history satisfies Serializability, its dependency graph is acyclic. -/
theorem AbsHistory.Sat.acyclic_serGraph (h : H.Sat .ser) : Acyclic H.serGraph := by
  obtain ⟨co, hco⟩ := h
  have := hco.strictTotal
  exact acyclic_of_le_strictOrder (s := co) hco.serGraph_le

namespace Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}

/-- On `resolvedUpdate`, an acyclic graph suffices for Serializability. In the commit order,
no other writer of the same key can occur between the writer of a read and its reader. -/
theorem resolvedUpdate.sat_ser_of_acyclic (h : resolvedUpdate l)
    (hac : Acyclic (ofTrace l).toAbs.serGraph) : ofTrace l ⊨ .ser := by
  have hf := AbsHistory.noFork_of_acyclic_serGraph hac
  obtain ⟨co, hst, hle⟩ := Acyclic.exists_strictTotalOrder hac
  have hrel : (ofTrace l).toAbs.rel ≤ co := le_trans AbsHistory.rel_le_serGraph hle
  have hirr : ∀ a, ¬ co a a := fun a => Std.Irrefl.irrefl (r := co) a
  have htr : ∀ {a b c}, co a b → co b c → co a c := fun hab hbc => IsTrans.trans _ _ _ hab hbc
  have hchild : ∀ {k a b}, ReflTransGen ((ofTrace l).toAbs.Child k) a b → a = b ∨ co a b := by
    intro k a b hab
    rcases reflTransGen_iff_eq_or_transGen.mp
      (AbsHistory.reflTransGen_child_le_rel _ _ hab) with e | hab'
    · exact Or.inl e.symm
    · have := TransGen.mono hrel _ _ hab'
      rw [transGen_eq_self] at this
      exact Or.inr this
  refine ⟨co, hst, hrel, ?_⟩
  intro t₃ j k t₁ t₂ hr hne hw hp
  have hp' : co t₂ t₃ := hp
  have hr' : (ofTrace l).toAbs.wrK k t₁ t₃ := List.mem_of_getElem? hr
  rcases h.chain hf hw (toAbs_writes_of_wrK hr') with hc | hc
  · exact (hchild hc).resolve_left hne
  · exfalso
    rcases reflTransGen_iff_eq_or_transGen.mp hc with e | hc'
    · exact hne e
    · obtain ⟨c, hc₁, hc₂⟩ := TransGen.head'_iff.mp hc'
      have hc₃ : co c t₃ := by
        rcases hchild hc₂ with e | h'
        · exact e.symm ▸ hp'
        · exact htr h' hp'
      have hne' : c ≠ t₃ := fun e => hirr t₃ (e ▸ hc₃)
      exact hirr t₃ (htr (hle _ _ (Or.inr ⟨k, t₁, hr', hc₁, hne'⟩)) hc₃)

/-- On `resolvedUpdate`, Serializability is equivalent to acyclicity of the graph. -/
theorem resolvedUpdate.sat_ser_iff (h : resolvedUpdate l) :
    ofTrace l ⊨ .ser ↔ Acyclic (ofTrace l).toAbs.serGraph :=
  ⟨AbsHistory.Sat.acyclic_serGraph, h.sat_ser_of_acyclic⟩

/-- On `noBlindOverwrite`, Serializability is equivalent to acyclicity of the graph. -/
theorem noBlindOverwrite.sat_ser_iff (h : noBlindOverwrite l) :
    ofTrace l ⊨ .ser ↔ Acyclic (ofTrace l).toAbs.serGraph :=
  h.resolvedUpdate.sat_ser_iff

end Admissible

end IsolationMonitoring
