module

public import IsolationMonitoring.Monitoring.Optimal.NoBlindOverwrite

/-!
# Snapshot Isolation as a condition on a graph

Let an input have no blind overwrite. Then the history satisfies Snapshot Isolation if and only
if no transaction has two children for one key, and the graph `AbsHistory.siGraph` is acyclic.
The graph contains `so ∪ wr`, and each edge of `so ∪ wr` followed by one anti-dependency. Thus a
checker for these inputs does not search for a commit order.

The direction from Snapshot Isolation to the two conditions holds for each abstract history.
The other direction uses the chain of the writers of each key
(`Admissible.resolvedUpdate.chain`).

## Main statements

* `IsCommitOrder.noFork_of_si`: a history with a commit order for Snapshot Isolation has no
  fork.
* `IsCommitOrder.siGraph_le`: a commit order for Snapshot Isolation contains the graph.
* `AbsHistory.Sat.noFork_of_si`, `AbsHistory.Sat.acyclic_siGraph`: the two conditions are
  necessary for each abstract history.
* `Admissible.resolvedUpdate.sat_si_of_acyclic`: the two conditions are sufficient for an input
  of the set `resolvedUpdate`. Each strict total order that contains the graph is a commit
  order.
* `Admissible.resolvedUpdate.sat_si_iff`, `Admissible.noBlindOverwrite.sat_si_iff`: the
  equivalence.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {τ κ' : Type*} {H : AbsHistory τ κ'} {co : τ → τ → Prop}

/-- A history with a commit order for Snapshot Isolation has no fork. The later child of two
children satisfies the premise of the axiom Conflict for the earlier child. -/
theorem IsCommitOrder.noFork_of_si (hco : IsCommitOrder .si H co) : H.NoFork := by
  have := hco.strictTotal
  have key : ∀ k t₁ t₂ t₂', H.Child k t₁ t₂ → H.Child k t₁ t₂' → ¬ co t₂ t₂' := by
    intro k t₁ t₂ t₂' h₂ h₂' hlt
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h₂'.1
    have h₁₂ : co t₁ t₂ := hco.rel_le _ _ h₂.rel
    have hne : t₂ ≠ t₁ := fun e => Std.Irrefl.irrefl (r := co) t₁ (e ▸ h₁₂)
    have h₂₁ : co t₂ t₁ := hco.ax t₂' j k t₁ t₂ hj hne h₂.2
      (Or.inr ⟨t₂, k, ReflTransGen.refl, hlt, h₂.2, h₂'.2⟩)
    exact Std.Irrefl.irrefl (r := co) t₁ (IsTrans.trans _ _ _ h₁₂ h₂₁)
  intro k t₁ t₂ t₂' h₂ h₂'
  exact Std.Trichotomous.trichotomous (r := co) t₂ t₂' (key k t₁ t₂ t₂' h₂ h₂')
    (key k t₁ t₂' t₂ h₂' h₂)

/-- A commit order for Snapshot Isolation contains the graph. Let `x` be a predecessor of a
reader `t₃` in `so ∪ wr`, and let `t₂ ≠ t₃` be a child of the writer of the read. If `t₂` is not
after `x`, then `t₂` satisfies the premise of the axiom Prefix. -/
theorem IsCommitOrder.siGraph_le (hco : IsCommitOrder .si H co) : H.siGraph ≤ co := by
  have := hco.strictTotal
  rintro x t₂ (h | ⟨t₃, hx, k, t₁, hr, hc, -⟩)
  · exact hco.rel_le _ _ h
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    have h₁₂ : co t₁ t₂ := hco.rel_le _ _ hc.rel
    have hne : t₂ ≠ t₁ := fun e => Std.Irrefl.irrefl (r := co) t₁ (e ▸ h₁₂)
    by_contra hn
    have hstar : ReflTransGen co t₂ x := by
      by_cases e : t₂ = x
      · exact e ▸ ReflTransGen.refl
      · refine ReflTransGen.single ?_
        by_contra h'
        exact e (Std.Trichotomous.trichotomous (r := co) t₂ x h' hn)
    have h₂₁ : co t₂ t₁ := hco.ax t₃ j k t₁ t₂ hj hne hc.2 (Or.inl ⟨x, hstar, hx⟩)
    exact Std.Irrefl.irrefl (r := co) t₁ (IsTrans.trans _ _ _ h₁₂ h₂₁)

/-- A history that satisfies Snapshot Isolation has no fork. -/
theorem AbsHistory.Sat.noFork_of_si (h : H.Sat .si) : H.NoFork := by
  obtain ⟨co, hco⟩ := h
  exact hco.noFork_of_si

/-- If a history satisfies Snapshot Isolation, its graph is acyclic. -/
theorem AbsHistory.Sat.acyclic_siGraph (h : H.Sat .si) : Acyclic H.siGraph := by
  obtain ⟨co, hco⟩ := h
  have := hco.strictTotal
  exact acyclic_of_le_strictOrder (s := co) hco.siGraph_le

namespace Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}

/--
**The two conditions are sufficient.** Let the input be in the set `resolvedUpdate`. Let the
history have no fork, and let its graph be acyclic. Then the history satisfies Snapshot
Isolation: each strict total order that contains the graph is a commit order.

Let `t₃` read key `k` from `t₁`, and let `t₂ ≠ t₁` write `k`. The writers of `k` are one chain.
If `t₂` is before `t₁` in the chain, then `t₂` commits before `t₁`. If `t₂` is after `t₁`, then
each of the two premises gives a path of the graph from the child of `t₁` back to this child.
-/
theorem resolvedUpdate.sat_si_of_acyclic (h : resolvedUpdate l)
    (hf : (ofTrace l).toAbs.NoFork) (hac : Acyclic (ofTrace l).toAbs.siGraph) :
    ofTrace l ⊨ .si := by
  obtain ⟨co, hst, hle⟩ := Acyclic.exists_strictTotalOrder hac
  have hrel : (ofTrace l).toAbs.rel ≤ co := le_trans AbsHistory.rel_le_siGraph hle
  have hirr : ∀ a, ¬ co a a := fun a => Std.Irrefl.irrefl (r := co) a
  have htr : ∀ {a b c}, co a b → co b c → co a c := fun hab hbc => IsTrans.trans _ _ _ hab hbc
  have hpath : ∀ {a b}, TransGen (ofTrace l).toAbs.rel a b → co a b := fun hab => by
    have := TransGen.mono hrel _ _ hab
    rwa [transGen_eq_self] at this
  have hpath' : ∀ {a b}, ReflTransGen (ofTrace l).toAbs.rel a b → a = b ∨ co a b := by
    intro a b hab
    rcases reflTransGen_iff_eq_or_transGen.mp hab with e | hab'
    · exact Or.inl e.symm
    · exact Or.inr (hpath hab')
  have hchild : ∀ {k a b}, ReflTransGen ((ofTrace l).toAbs.Child k) a b → a = b ∨ co a b :=
    fun hab => hpath' (AbsHistory.reflTransGen_child_le_rel _ _ hab)
  have hstar : ∀ {a b}, ReflTransGen co a b → a = b ∨ co a b := by
    intro a b hab
    rcases reflTransGen_iff_eq_or_transGen.mp hab with e | hab'
    · exact Or.inl e.symm
    · rw [transGen_eq_self] at hab'
      exact Or.inr hab'
  refine ⟨co, hst, hrel, ?_⟩
  intro t₃ j k t₁ t₂ hr hne hw hp
  have hr' : (ofTrace l).toAbs.wrK k t₁ t₃ := List.mem_of_getElem? hr
  have hw₁ : (ofTrace l).toAbs.Writes t₁ k := toAbs_writes_of_wrK hr'
  -- Each premise gives a transaction `x` that is not before `t₂`, with a path to `t₃`.
  obtain ⟨x, hx₂, hx₃⟩ : ∃ x, (t₂ = x ∨ co t₂ x) ∧ TransGen (ofTrace l).toAbs.rel x t₃ := by
    rcases hp with ⟨t', h₁, h₂⟩ | ⟨t', y, h₁, h₂, h₃, h₄⟩
    · exact ⟨t', hstar h₁, TransGen.single h₂⟩
    · refine ⟨t', hstar h₁, ?_⟩
      rcases h.chain hf h₃ h₄ with hc | hc
      · rcases reflTransGen_iff_eq_or_transGen.mp hc with e | hc'
        · exact absurd (e ▸ h₂) (hirr _)
        · exact AbsHistory.transGen_child_le_rel _ _ hc'
      · rcases hchild hc with e | hc'
        · exact absurd (e ▸ h₂) (hirr _)
        · exact absurd (htr h₂ hc') (hirr _)
  rcases h.chain hf hw hw₁ with hc | hc
  · rcases hchild hc with e | hc'
    · exact absurd e hne
    · exact hc'
  · exfalso
    rcases reflTransGen_iff_eq_or_transGen.mp hc with e | hc'
    · exact hne e
    · obtain ⟨c, hc₁, hc₂⟩ := TransGen.head'_iff.mp hc'
      have hxc : co x c := by
        by_cases e : c = t₃
        · rw [e]
          exact hpath hx₃
        · obtain ⟨x', hxx', hx't⟩ := TransGen.tail'_iff.mp hx₃
          have hx'c : co x' c := hle _ _ (Or.inr ⟨t₃, hx't, k, t₁, hr', hc₁, e⟩)
          rcases hpath' hxx' with e' | h'
          · exact e' ▸ hx'c
          · exact htr h' hx'c
      have hxt₂ : co x t₂ := by
        rcases hchild hc₂ with e | h'
        · exact e ▸ hxc
        · exact htr hxc h'
      rcases hx₂ with e | h'
      · exact hirr x (e ▸ hxt₂)
      · exact hirr x (htr hxt₂ h')

/--
**Snapshot Isolation as a condition on a graph.** Let the input be in the set `resolvedUpdate`.
Then the history satisfies Snapshot Isolation if and only if it has no fork and its graph is
acyclic.
-/
theorem resolvedUpdate.sat_si_iff (h : resolvedUpdate l) :
    ofTrace l ⊨ .si ↔ (ofTrace l).toAbs.NoFork ∧ Acyclic (ofTrace l).toAbs.siGraph :=
  ⟨fun hs => ⟨AbsHistory.Sat.noFork_of_si hs, AbsHistory.Sat.acyclic_siGraph hs⟩,
    fun hs => h.sat_si_of_acyclic hs.1 hs.2⟩

/--
**Snapshot Isolation as a condition on a graph.** Let the input have no blind overwrite. Then
the history satisfies Snapshot Isolation if and only if it has no fork and its graph is acyclic.
-/
theorem noBlindOverwrite.sat_si_iff (h : noBlindOverwrite l) :
    ofTrace l ⊨ .si ↔ (ofTrace l).toAbs.NoFork ∧ Acyclic (ofTrace l).toAbs.siGraph :=
  h.resolvedUpdate.sat_si_iff

end Admissible

end IsolationMonitoring
