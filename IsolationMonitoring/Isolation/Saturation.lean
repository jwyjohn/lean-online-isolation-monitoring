module

public import IsolationMonitoring.Isolation.Level

/-!
# Saturation for the weak levels

For Read Committed, Read Atomic, and Causal Consistency, the premise of the axiom does not
depend on the commit order. Thus the axiom gives a fixed set of edges that each commit order
must contain. A commit order exists if and only if these edges, together with `so ∪ wr`, have
no cycle. The algorithm AWDIT and the online checkers use this statement.

## Main definitions

* `AbsHistory.inferred H φ`: the edges `(t₂, t₁)` that the axiom with the static premise `φ`
  gives.
* `AbsHistory.saturation H I`: the relation `so ∪ wr ∪ inferred`.

## Main statements

* `exists_commitOrder_iff_acyclic`: for a static premise, a commit order exists if and only if
  the saturated relation is acyclic.
* `AbsHistory.sat_iff_acyclic`, `History.sat_iff_acyclic`: for `I ≤ cc`, the history satisfies
  `I` if and only if `H.saturation I` is acyclic.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {τ κ : Type*} {H : AbsHistory τ κ} {φ : Premise τ κ} {I : Level}

/-- The edges `(t₂, t₁)` that the axiom with the static premise `φ` gives. -/
def AbsHistory.inferred (H : AbsHistory τ κ) (φ : Premise τ κ) : τ → τ → Prop :=
  fun t₂ t₁ => ∃ t₃ j k, (H.reads t₃)[j]? = some (k, t₁) ∧ t₂ ≠ t₁ ∧ H.Writes t₂ k ∧
    φ H (fun _ _ => False) t₂ t₃ j

/-- The saturated relation of level `I`: `so ∪ wr` and the inferred edges. -/
def AbsHistory.saturation (H : AbsHistory τ κ) (I : Level) : τ → τ → Prop :=
  H.rel ⊔ H.inferred I.premise

theorem axiomHolds_iff_inferred_le (hφ : φ.Static) {co : τ → τ → Prop} :
    AxiomHolds H co φ ↔ H.inferred φ ≤ co := by
  constructor
  · rintro h t₂ t₁ ⟨t₃, j, k, hr, hne, hw, hp⟩
    exact h t₃ j k t₁ t₂ hr hne hw (hφ _ _ _ _ _ _ hp)
  · intro h t₃ j k t₁ t₂ hr hne hw hp
    exact h _ _ ⟨t₃, j, k, hr, hne, hw, hφ _ _ _ _ _ _ hp⟩

/--
**Saturation.** For a static premise, a commit order exists if and only if the saturated
relation is acyclic.
-/
theorem exists_commitOrder_iff_acyclic (hφ : φ.Static) :
    (∃ co, IsStrictTotalOrder τ co ∧ H.rel ≤ co ∧ AxiomHolds H co φ) ↔
      Acyclic (H.rel ⊔ H.inferred φ) := by
  constructor
  · rintro ⟨co, hco, hrel, hax⟩
    exact acyclic_of_le_strictOrder (s := co)
      (sup_le hrel ((axiomHolds_iff_inferred_le hφ).mp hax))
  · intro h
    obtain ⟨co, hco, hle⟩ := Acyclic.exists_strictTotalOrder h
    exact ⟨co, hco, le_trans le_sup_left hle,
      (axiomHolds_iff_inferred_le hφ).mpr (le_trans le_sup_right hle)⟩

/-- For `I ≤ cc`, the history satisfies `I` if and only if the saturated relation is acyclic. -/
theorem AbsHistory.sat_iff_acyclic (h : I ≤ .cc) : H.Sat I ↔ Acyclic (H.saturation I) := by
  rw [AbsHistory.saturation, ← exists_commitOrder_iff_acyclic (Level.premise_static h)]
  constructor
  · rintro ⟨co, hco⟩
    exact ⟨co, hco.strictTotal, hco.rel_le, hco.ax⟩
  · rintro ⟨co, h₁, h₂, h₃⟩
    exact ⟨co, h₁, h₂, h₃⟩

/-- For `I ≤ cc`, a commit order contains the saturated relation. -/
theorem IsCommitOrder.saturation_le (h : I ≤ .cc) {co : τ → τ → Prop}
    (hco : IsCommitOrder I H co) : H.saturation I ≤ co :=
  sup_le hco.rel_le ((axiomHolds_iff_inferred_le (Level.premise_static h)).mp hco.ax)

namespace History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H : History κ ν}

/-- For `I ≤ cc`, the history satisfies `I` if and only if the saturated relation is acyclic. -/
theorem sat_iff_acyclic (h : I ≤ .cc) : H ⊨ I ↔ Acyclic (H.toAbs.saturation I) :=
  AbsHistory.sat_iff_acyclic h

end History

end IsolationMonitoring
