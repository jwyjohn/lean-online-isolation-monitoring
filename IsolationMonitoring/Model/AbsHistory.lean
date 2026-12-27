module

public import IsolationMonitoring.Foundations.Rel
public import Mathlib.Data.List.Basic

/-!
# Abstract histories

An abstract history contains only the data that the isolation axioms use: the session order,
the keys that each transaction writes, and the external reads of each transaction together with
the transactions that wrote the values. The proofs about isolation levels use this layer.
The function `History.toAbs` (file `Model/Abstraction.lean`) gives the abstract history of a
concrete history.

## Main definitions

* `AbsHistory τ κ`: an abstract history with transactions of type `τ` and keys of type `κ`.
  Each element of `τ` is a transaction. A transaction with no read, no write, and no session
  order edge has no effect on the isolation axioms.
* `AbsHistory.reads H t`: the external reads of `t` in program order. The entry `(k, w)` means
  that `t` read key `k` and that the transaction `w` wrote the value. The order of the entries
  is necessary for Read Committed.
* `AbsHistory.wrK`, `AbsHistory.wr`: the write-read relation, with and without the key.
* `AbsHistory.rel`: the relation `so ∪ wr`.
* `H₁ ≤ H₂`: `H₁` is a sub-history of `H₂`.
-/

@[expose] public section

namespace IsolationMonitoring

/-- An abstract history. -/
structure AbsHistory (τ κ : Type*) where
  /-- The session order. -/
  so : τ → τ → Prop
  /-- The keys that a transaction writes. -/
  writeKeys : τ → List κ
  /-- The external reads of a transaction in program order, each with its writer. -/
  reads : τ → List (κ × τ)

namespace AbsHistory

variable {τ κ : Type*} {H H₁ H₂ H₃ : AbsHistory τ κ} {t t₁ t₂ t₃ : τ} {k : κ}

/-- `H.Writes t k`: the transaction `t` writes key `k`. -/
def Writes (H : AbsHistory τ κ) (t : τ) (k : κ) : Prop := k ∈ H.writeKeys t

/-- `H.wrK k t₁ t₃`: the transaction `t₃` reads key `k` from the transaction `t₁`. -/
def wrK (H : AbsHistory τ κ) (k : κ) (t₁ t₃ : τ) : Prop := (k, t₁) ∈ H.reads t₃

/-- `H.wr t₁ t₃`: the transaction `t₃` reads some key from the transaction `t₁`. -/
def wr (H : AbsHistory τ κ) (t₁ t₃ : τ) : Prop := t₁ ∈ (H.reads t₃).map Prod.snd

theorem wr_iff : H.wr t₁ t₃ ↔ ∃ k, H.wrK k t₁ t₃ := by
  simp [wr, wrK]

theorem wrK.wr (h : H.wrK k t₁ t₃) : H.wr t₁ t₃ := wr_iff.mpr ⟨k, h⟩

theorem wr_of_getElem? {j : ℕ} (h : (H.reads t₃)[j]? = some (k, t₁)) : H.wr t₁ t₃ :=
  wrK.wr (List.mem_of_getElem? h)

/-- The relation `so ∪ wr`. -/
def rel (H : AbsHistory τ κ) : τ → τ → Prop := H.so ⊔ H.wr

theorem rel_iff : H.rel t₁ t₂ ↔ H.so t₁ t₂ ∨ H.wr t₁ t₂ := Iff.rfl

/-! ### Sub-histories -/

/--
`H₁ ≤ H₂`: `H₁` is a sub-history of `H₂`. The session order of `H₁` is contained in the session
order of `H₂`. Each transaction writes fewer keys in `H₁`. The reads of each transaction in
`H₁` are a sublist of its reads in `H₂`.
-/
instance : LE (AbsHistory τ κ) :=
  ⟨fun H₁ H₂ => H₁.so ≤ H₂.so ∧ (∀ t, H₁.writeKeys t ⊆ H₂.writeKeys t) ∧
    ∀ t, (H₁.reads t).Sublist (H₂.reads t)⟩

theorem le_def : H₁ ≤ H₂ ↔ H₁.so ≤ H₂.so ∧ (∀ t, H₁.writeKeys t ⊆ H₂.writeKeys t) ∧
    ∀ t, (H₁.reads t).Sublist (H₂.reads t) := Iff.rfl

theorem le_refl (H : AbsHistory τ κ) : H ≤ H :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ => List.Sublist.refl _⟩

theorem le_trans (h₁ : H₁ ≤ H₂) (h₂ : H₂ ≤ H₃) : H₁ ≤ H₃ :=
  ⟨fun _ _ h => h₂.1 _ _ (h₁.1 _ _ h), fun t _ h => h₂.2.1 t (h₁.2.1 t h),
    fun t => (h₁.2.2 t).trans (h₂.2.2 t)⟩

theorem Writes.mono (h : H₁ ≤ H₂) (hw : H₁.Writes t k) : H₂.Writes t k := h.2.1 t hw

theorem wr_mono (h : H₁ ≤ H₂) : H₁.wr ≤ H₂.wr :=
  fun _ t hw => ((h.2.2 t).map Prod.snd).subset hw

theorem rel_mono (h : H₁ ≤ H₂) : H₁.rel ≤ H₂.rel :=
  sup_le_sup h.1 (wr_mono h)

end AbsHistory

end IsolationMonitoring
