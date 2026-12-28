module

public import IsolationMonitoring.Isolation.Restrict
public import IsolationMonitoring.Isolation.Saturation
public import IsolationMonitoring.Model.Stream

/-!
# Growth of the saturation relation

If the history after the new arrivals is differentiated, the saturation relation only grows. Then
an online checker can keep each edge that it added. If the history is not differentiated, a second
writer of the same value can change the writer of an old read. The theorem
`Incremental.growth_needs_differentiated` in `Monitoring/Incremental/Examples.lean` gives an
example.

## Main definitions

* `Incremental.inferredBy I H t₃`: the inferred edges that the reader `t₃` gives.

## Main statements

* `Incremental.inferred_mono`, `Incremental.saturation_mono`: for abstract histories `H₁ ≤ H₂`,
  each inferred edge and each saturation edge of `H₁` is an edge of `H₂`.
* `Incremental.saturation_ofTrace_mono`: **growth.** Let `l₁` be a prefix of `l₂`, and let the
  history of `l₂` be differentiated. Then each saturation edge of `ofTrace l₁` is a saturation
  edge of `ofTrace l₂`.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation

/-! ### General lemmas -/

section General

variable {τ κ : Type*} {H H₁ H₂ : AbsHistory τ κ} {I : Level} {t₁ t₂ t₃ : τ}

/--
The inferred edges `(t₂, t₁)` that the reader `t₃` gives. Such an edge has three conditions:

* `t₃` reads a key from `t₁`;
* the transaction `t₂ ≠ t₁` writes the key;
* the premise of the level holds for `t₂` and this read.
-/
def inferredBy (I : Level) (H : AbsHistory τ κ) (t₃ t₂ t₁ : τ) : Prop :=
  ∃ j k, (H.reads t₃)[j]? = some (k, t₁) ∧ t₂ ≠ t₁ ∧ H.Writes t₂ k ∧
    I.premise H (fun _ _ => False) t₂ t₃ j

/-- An inferred edge is an edge that some reader gives. -/
theorem inferred_iff : H.inferred I.premise t₂ t₁ ↔ ∃ t₃, inferredBy I H t₃ t₂ t₁ := Iff.rfl

/-- An edge that a reader gives is an edge of the saturation relation. -/
theorem inferredBy.saturation (h : inferredBy I H t₃ t₂ t₁) : H.saturation I t₂ t₁ :=
  Or.inr ⟨t₃, h⟩

/-- The target of an edge that a reader gives is a writer that the reader reads. -/
theorem inferredBy.wr (h : inferredBy I H t₃ t₂ t₁) : H.wr t₁ t₃ := by
  obtain ⟨j, k, hr, -⟩ := h
  exact AbsHistory.wr_of_getElem? hr

/-- The edges that a reader gives are monotone in the history. -/
theorem inferredBy.mono (h : H₁ ≤ H₂) (hi : inferredBy I H₁ t₃ t₂ t₁) :
    inferredBy I H₂ t₃ t₂ t₁ := by
  obtain ⟨j, k, hr, hne, hw, hp⟩ := hi
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp (h.2.2 t₃)
  exact ⟨f j, k, by rw [← hf j]; exact hr, hne, hw.mono h,
    Level.premise_mono_history h f hf hp⟩

/-- The inferred edges are monotone in the abstract history. -/
theorem inferred_mono (h : H₁ ≤ H₂) : H₁.inferred I.premise ≤ H₂.inferred I.premise :=
  fun _ _ ⟨t₃, hi⟩ => ⟨t₃, inferredBy.mono h hi⟩

/-- The saturation relation is monotone in the abstract history. -/
theorem saturation_mono (h : H₁ ≤ H₂) : H₁.saturation I ≤ H₂.saturation I :=
  sup_le_sup (AbsHistory.rel_mono h) (inferred_mono h)

end General

/-! ### Growth for the arrivals of an input -/

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l₁ l₂ : List (Arrival κ ν)} {I : Level}

/--
**Growth.** Let `l₁` be a prefix of `l₂`, and let the history of `l₂` be differentiated. Then
each saturation edge of `ofTrace l₁` is a saturation edge of `ofTrace l₂`.
-/
theorem saturation_ofTrace_mono (hpre : l₁ <+: l₂) (hd : (ofTrace l₂).Differentiated) :
    (ofTrace l₁).toAbs.saturation I ≤ (ofTrace l₂).toAbs.saturation I :=
  saturation_mono (toAbs_mono (ofTrace_le_of_prefix hpre) hd)

end IsolationMonitoring.Incremental
