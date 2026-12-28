module

public import IsolationMonitoring.Isolation.Finite
public import IsolationMonitoring.Isolation.Restrict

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
* `AbsHistory.inferred_mono`, `AbsHistory.saturation_mono`: for abstract histories `H₁ ≤ H₂`, each
  inferred edge and each edge of the saturated relation of `H₁` is an edge of `H₂`.
* `AbsHistory.saturation_mono_level`: for `I ≤ J ≤ cc`, the saturated relation of `J` contains the
  saturated relation of `I`.
* `AbsHistory.inferred_ra_iff`, `AbsHistory.inferred_cc_iff`: the inferred edges of RA and CC do not
  depend on the index of the read.
* `Level.transGen_of_premise`: for `I ≤ cc`, the premise gives a path of `so ∪ wr` to the reader.
* `IsCommitOrder.saturation_le`: for `I ≤ cc`, a commit order contains the saturated relation.
* `History.so_le_saturation`: the saturated relation contains the session order.
* `History.mem_of_saturation`, `History.mem_of_inferred`: the two ends of an edge of the saturated
  relation, and of an inferred edge, are in the history.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

/-- The source of a premise of a weak level is a predecessor of the reader by `so ∪ wr`. -/
theorem Level.transGen_of_premise {κ : Type} {I : Level} (hI : I ≤ .cc) {τ : Type*}
    {G : AbsHistory τ κ} {co : τ → τ → Prop} {u₂ u₃ : τ} {j : ℕ}
    (hp : I.premise G co u₂ u₃ j) : TransGen G.rel u₂ u₃ :=
  Level.premise_mono (co := TransGen G.rel) (j := j) (J := .cc)
    (fun _ _ h => TransGen.single h) hI (Level.premise_static hI G co _ u₂ u₃ j hp)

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

/-! ### Monotonicity -/

/-- The inferred edges are monotone in the abstract history. -/
theorem AbsHistory.inferred_mono {H₁ H₂ : AbsHistory τ κ} {I : Level} (h : H₁ ≤ H₂) :
    H₁.inferred I.premise ≤ H₂.inferred I.premise := by
  rintro t₂ t₁ ⟨t₃, j, k, hr, hne, hw, hp⟩
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp (h.2.2 t₃)
  exact ⟨t₃, f j, k, by rw [← hf j]; exact hr, hne, hw.mono h,
    Level.premise_mono_history h f hf hp⟩

/-- The saturated relation is monotone in the abstract history. -/
theorem AbsHistory.saturation_mono {H₁ H₂ : AbsHistory τ κ} {I : Level} (h : H₁ ≤ H₂) :
    H₁.saturation I ≤ H₂.saturation I :=
  sup_le_sup (AbsHistory.rel_mono h) (AbsHistory.inferred_mono h)

/-- Let `I ≤ J` and `J ≤ .cc`. The saturated relation of `J` contains the saturated relation
of `I`. -/
theorem AbsHistory.saturation_mono_level {I J : Level} (h : I ≤ J) (hJ : J ≤ .cc) :
    H.saturation I ≤ H.saturation J := by
  refine sup_le_sup (_root_.le_refl _) ?_
  rintro t₂ t₁ ⟨t₃, j, k, hr, hne, hw, hp⟩
  refine ⟨t₃, j, k, hr, hne, hw, ?_⟩
  have : IsTrans τ fun _ _ => True := ⟨fun _ _ _ _ _ => trivial⟩
  exact Level.premise_static hJ _ (fun _ _ => True) _ _ _ _
    (Level.premise_mono (fun _ _ _ => trivial) h
      (Level.premise_static (_root_.le_trans h hJ) _ _ _ _ _ _ hp))

/-! ### The inferred edges of RA and CC -/

section Inferred

variable {t₁ t₂ : τ}

/-- The inferred edges of RA do not depend on the index of the read. -/
theorem AbsHistory.inferred_ra_iff : H.inferred Level.ra.premise t₂ t₁ ↔
    ∃ t₃ k, H.wrK k t₁ t₃ ∧ t₂ ≠ t₁ ∧ H.Writes t₂ k ∧ H.rel t₂ t₃ := by
  constructor
  · rintro ⟨t₃, j, k, hj, hne, hw, hp⟩
    exact ⟨t₃, k, List.mem_of_getElem? hj, hne, hw, hp⟩
  · rintro ⟨t₃, k, hk, hne, hw, hp⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
    exact ⟨t₃, j, k, hj, hne, hw, hp⟩

/-- The inferred edges of CC do not depend on the index of the read. -/
theorem AbsHistory.inferred_cc_iff : H.inferred Level.cc.premise t₂ t₁ ↔
    ∃ t₃ k, H.wrK k t₁ t₃ ∧ t₂ ≠ t₁ ∧ H.Writes t₂ k ∧ TransGen H.rel t₂ t₃ := by
  constructor
  · rintro ⟨t₃, j, k, hj, hne, hw, hp⟩
    exact ⟨t₃, k, List.mem_of_getElem? hj, hne, hw, hp⟩
  · rintro ⟨t₃, k, hk, hne, hw, hp⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
    exact ⟨t₃, j, k, hj, hne, hw, hp⟩

end Inferred

namespace History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H : History κ ν}

/-- For `I ≤ cc`, the history satisfies `I` if and only if the saturated relation is acyclic. -/
theorem sat_iff_acyclic (h : I ≤ .cc) : H ⊨ I ↔ Acyclic (H.toAbs.saturation I) :=
  AbsHistory.sat_iff_acyclic h

/-- The saturated relation contains the session order. -/
theorem so_le_saturation (H : History κ ν) (I : Level) : H.so ≤ H.toAbs.saturation I :=
  fun _ _ h => Or.inl (Or.inl h)

/-- The two ends of an edge of the saturated relation are in the history. -/
theorem mem_of_saturation {I : Level} {H : History κ ν} {a b : TxnId}
    (h : H.toAbs.saturation I a b) : a ∈ H ∧ b ∈ H := by
  rcases h with h | ⟨t₃, j, k, hj, -, hw, -⟩
  · exact mem_of_rel h
  · exact ⟨mem_of_toAbs_writes hw, writer_mem_of_mem_reads (List.mem_of_getElem? hj)⟩

/-- The two ends of an inferred edge are in the history. -/
theorem mem_of_inferred {I : Level} {u v : TxnId}
    (h : H.toAbs.inferred I.premise u v) : u ∈ H ∧ v ∈ H :=
  mem_of_saturation (I := I) (Or.inr h)

end History

end IsolationMonitoring
