module

public import IsolationMonitoring.Isolation.Hierarchy
public import Mathlib.Data.List.NodupEquivFin

/-!
# Sub-histories and prefixes

A sub-history of an abstract history that satisfies a level also satisfies the level. For
concrete histories, this theorem applies if the longer history is differentiated. Then a
violation in a prefix stays a violation in the longer history. Thus an online checker can
report a violation at the time when it finds the violation.

## Main statements

* `Level.premise_mono_history`: the premise of each level is monotone in the history.
* `AbsHistory.Sat.of_le`: if `H₁ ≤ H₂` and `H₂` satisfies `I`, then `H₁` satisfies `I`.
* `History.Sat.of_le`: the same statement for a prefix of a differentiated concrete history.
* `History.not_sat_of_le`: a violation in a prefix is a violation of the full history if the full
  history is differentiated.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {τ κ : Type*} {H₁ H₂ : AbsHistory τ κ} {co : τ → τ → Prop} {t₂ t₃ : τ} {j : ℕ}
  {I : Level}

/-- The premise of each level is monotone in the history. The map `f` moves the read index. -/
theorem Level.premise_mono_history (h : H₁ ≤ H₂) (f : ℕ ↪o ℕ)
    (hf : ∀ i, (H₁.reads t₃)[i]? = (H₂.reads t₃)[f i]?) (hp : I.premise H₁ co t₂ t₃ j) :
    I.premise H₂ co t₂ t₃ (f j) := by
  have hpc : Premise.pc H₁ co t₂ t₃ j → Premise.pc H₂ co t₂ t₃ (f j) := by
    rintro ⟨t', h₁, h₂⟩
    exact ⟨t', h₁, AbsHistory.rel_mono h _ _ h₂⟩
  cases I with
  | rc =>
    obtain ⟨i, hij, hi⟩ := hp
    exact ⟨f i, f.lt_iff_lt.mpr hij, by rw [← hf i]; exact hi⟩
  | ra => exact AbsHistory.rel_mono h _ _ hp
  | cc => exact TransGen.mono (AbsHistory.rel_mono h) _ _ hp
  | pc => exact hpc hp
  | si =>
    rcases hp with hp | ⟨t', y, h₁, h₂, h₃, h₄⟩
    · exact Or.inl (hpc hp)
    · exact Or.inr ⟨t', y, h₁, h₂, h₃.mono h, h₄.mono h⟩
  | ser => exact hp

/-- A commit order of a history is a commit order of each sub-history. -/
theorem IsCommitOrder.of_le (h : H₁ ≤ H₂) (hco : IsCommitOrder I H₂ co) :
    IsCommitOrder I H₁ co := by
  refine ⟨hco.strictTotal, le_trans (AbsHistory.rel_mono h) hco.rel_le, ?_⟩
  intro t₃ j k t₁ t₂ hr hne hw hp
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp (h.2.2 t₃)
  exact hco.ax t₃ (f j) k t₁ t₂ (by rw [← hf j]; exact hr) hne (hw.mono h)
    (Level.premise_mono_history h f hf hp)

/-- A sub-history of a history that satisfies a level satisfies the level. -/
theorem AbsHistory.Sat.of_le (h : H₁ ≤ H₂) (hs : H₂.Sat I) : H₁.Sat I := by
  obtain ⟨co, hco⟩ := hs
  exact ⟨co, hco.of_le h⟩

namespace History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H₁ H₂ : History κ ν}

/-- A prefix of a differentiated history that satisfies a level satisfies the level. -/
theorem Sat.of_le (h : H₁ ≤ H₂) (hd : H₂.Differentiated) (hs : H₂ ⊨ I) : H₁ ⊨ I :=
  AbsHistory.Sat.of_le (toAbs_mono h hd) hs

/-- A violation in a prefix is a violation of the full history if the full history is
differentiated. -/
theorem not_sat_of_le (h : H₁ ≤ H₂) (hd : H₂.Differentiated) (hv : ¬ H₁ ⊨ I) : ¬ H₂ ⊨ I :=
  fun hs => hv (hs.of_le h hd)

end History

end IsolationMonitoring
