module

public import IsolationMonitoring.Model.AbsHistory
public import IsolationMonitoring.Foundations.LinearExtension

/-!
# The isolation axioms

This file gives the axioms of Biswas and Enea (OOPSLA 2019). Each axiom has the same form.
Let `t₃` read key `k` from `t₁`. Let `t₂` be a different transaction that writes `k`.
If the premise of the axiom holds for `t₂` and the read, then `t₂` must commit before `t₁`.
The axioms are different only in the premise.

## Main definitions

* `Premise τ κ`: a premise. `φ H co t₂ t₃ j` speaks about the history `H`, the commit order
  `co`, the writer `t₂`, and the read with index `j` in the reads of `t₃`.
* `AxiomHolds H co φ`: the axiom with premise `φ` holds for the commit order `co`.
* `Premise.rc`: Read Committed. An earlier read of `t₃` reads from `t₂`.
* `Premise.ra`: Read Atomic. `(t₂, t₃) ∈ so ∪ wr`.
* `Premise.cc`: Causal Consistency. `(t₂, t₃) ∈ (so ∪ wr)⁺`.
* `Premise.pc`: Prefix. `(t₂, t₃) ∈ co* ; (so ∪ wr)`.
* `Premise.conflict`: Conflict. `(t₂, t₃) ∈ co* ; co` through a transaction that writes a key
  that `t₃` also writes.
* `Premise.ser`: Serializability. `(t₂, t₃) ∈ co`.

## Main statements

* `axiomHolds_sup`: the axiom with the premise `φ ⊔ ψ` is the conjunction of the two axioms.
  Thus one premise is sufficient for each isolation level.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {τ κ : Type*} {H : AbsHistory τ κ} {co : τ → τ → Prop} {t₂ t₃ : τ} {j : ℕ}

/--
The premise of an isolation axiom. `φ H co t₂ t₃ j` speaks about the history `H`, the commit
order `co`, the writer `t₂`, and the read with index `j` in the reads of `t₃`.
-/
abbrev Premise (τ κ : Type*) := AbsHistory τ κ → (τ → τ → Prop) → τ → τ → ℕ → Prop

/--
The axiom with premise `φ`. Let the read with index `j` of `t₃` read key `k` from `t₁`.
Let `t₂ ≠ t₁` write `k`. If the premise holds, then `t₂` commits before `t₁`.
-/
def AxiomHolds (H : AbsHistory τ κ) (co : τ → τ → Prop) (φ : Premise τ κ) : Prop :=
  ∀ t₃ j k t₁ t₂, (H.reads t₃)[j]? = some (k, t₁) → t₂ ≠ t₁ → H.Writes t₂ k →
    φ H co t₂ t₃ j → co t₂ t₁

namespace Premise

/-- Read Committed: a read of `t₃` before the read with index `j` reads from `t₂`. -/
def rc : Premise τ κ :=
  fun H _ t₂ t₃ j => ∃ i < j, ((H.reads t₃)[i]?).map Prod.snd = some t₂

/-- Read Atomic: `(t₂, t₃) ∈ so ∪ wr`. -/
def ra : Premise τ κ := fun H _ t₂ t₃ _ => H.rel t₂ t₃

/-- Causal Consistency: `(t₂, t₃) ∈ (so ∪ wr)⁺`. -/
def cc : Premise τ κ := fun H _ t₂ t₃ _ => TransGen H.rel t₂ t₃

/-- Prefix: `(t₂, t₃) ∈ co* ; (so ∪ wr)`. -/
def pc : Premise τ κ := fun H co t₂ t₃ _ => ∃ t', ReflTransGen co t₂ t' ∧ H.rel t' t₃

/-- Conflict: `(t₂, t') ∈ co*` and `(t', t₃) ∈ co`, and `t'` and `t₃` write the same key. -/
def conflict : Premise τ κ :=
  fun H co t₂ t₃ _ => ∃ t' y, ReflTransGen co t₂ t' ∧ co t' t₃ ∧ H.Writes t' y ∧ H.Writes t₃ y

/-- Serializability: `(t₂, t₃) ∈ co`. -/
def ser : Premise τ κ := fun _ co t₂ t₃ _ => co t₂ t₃

/-- A premise is static if it does not depend on the commit order. -/
def Static (φ : Premise τ κ) : Prop :=
  ∀ (H : AbsHistory τ κ) (co co' : τ → τ → Prop) (t₂ t₃ : τ) (j : ℕ),
    φ H co t₂ t₃ j → φ H co' t₂ t₃ j

theorem static_rc : (rc : Premise τ κ).Static := fun _ _ _ _ _ _ h => h
theorem static_ra : (ra : Premise τ κ).Static := fun _ _ _ _ _ _ h => h
theorem static_cc : (cc : Premise τ κ).Static := fun _ _ _ _ _ _ h => h

end Premise

variable {φ ψ : Premise τ κ}

/-- An axiom with a weaker premise is a stronger axiom. -/
theorem AxiomHolds.mono (h : ∀ t₂ t₃ j, φ H co t₂ t₃ j → ψ H co t₂ t₃ j)
    (hψ : AxiomHolds H co ψ) : AxiomHolds H co φ :=
  fun t₃ j k t₁ t₂ hr hne hw hφ => hψ t₃ j k t₁ t₂ hr hne hw (h t₂ t₃ j hφ)

/-- The axiom with the premise `φ ⊔ ψ` is the conjunction of the two axioms. -/
theorem axiomHolds_sup :
    AxiomHolds H co (φ ⊔ ψ) ↔ AxiomHolds H co φ ∧ AxiomHolds H co ψ := by
  refine ⟨fun h => ⟨h.mono fun _ _ _ => Or.inl, h.mono fun _ _ _ => Or.inr⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ t₃ j k t₁ t₂ hr hne hw (hφ | hψ)
  · exact h₁ t₃ j k t₁ t₂ hr hne hw hφ
  · exact h₂ t₃ j k t₁ t₂ hr hne hw hψ

/-! ### Implications between the premises -/

namespace Premise

theorem rc_ra (h : rc H co t₂ t₃ j) : ra H co t₂ t₃ j := by
  obtain ⟨i, -, hi⟩ := h
  obtain ⟨⟨y, t⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact Or.inr (AbsHistory.wr_of_getElem? hy)

theorem ra_cc (h : ra H co t₂ t₃ j) : cc H co t₂ t₃ j := TransGen.single h

theorem cc_pc (hrel : H.rel ≤ co) (h : cc H co t₂ t₃ j) : pc H co t₂ t₃ j := by
  obtain ⟨t', h₁, h₂⟩ := TransGen.tail'_iff.mp h
  exact ⟨t', ReflTransGen.mono hrel _ _ h₁, h₂⟩

theorem pc_ser [IsTrans τ co] (hrel : H.rel ≤ co) (h : pc H co t₂ t₃ j) : ser H co t₂ t₃ j := by
  obtain ⟨t', h₁, h₂⟩ := h
  have h₃ : TransGen co t₂ t₃ := TransGen.tail' h₁ (hrel _ _ h₂)
  rwa [transGen_eq_self] at h₃

theorem conflict_ser [IsTrans τ co] (h : conflict H co t₂ t₃ j) : ser H co t₂ t₃ j := by
  obtain ⟨t', y, h₁, h₂, -, -⟩ := h
  have h₃ : TransGen co t₂ t₃ := TransGen.tail' h₁ h₂
  rwa [transGen_eq_self] at h₃

end Premise

end IsolationMonitoring
