module

public import IsolationMonitoring.Isolation.Level

/-!
# The hierarchy of isolation levels

## Main statements

* `Level.premise_mono`: for a commit order, the premise of a weaker level implies the premise of
  a stronger level.
* `IsCommitOrder.mono`: a commit order for a level is a commit order for each weaker level.
* `AbsHistory.Sat.mono`, `History.Sat.mono`: SER ⇒ SI ⇒ PC ⇒ CC ⇒ RA ⇒ RC.

The file `Examples/Strictness.lean` shows that no implication holds in the other direction.
-/

@[expose] public section

namespace IsolationMonitoring

open Premise

variable {τ κ : Type*} {H : AbsHistory τ κ} {co : τ → τ → Prop} {t₂ t₃ : τ} {j : ℕ}
  {I J : Level}

/-- For a commit order, the premise of a weaker level implies the premise of a stronger level. -/
theorem Level.premise_mono [IsTrans τ co] (hrel : H.rel ≤ co) (h : I ≤ J)
    (hp : I.premise H co t₂ t₃ j) : J.premise H co t₂ t₃ j := by
  have a₁ : Premise.rc H co t₂ t₃ j → Premise.ra H co t₂ t₃ j := rc_ra
  have a₂ : Premise.ra H co t₂ t₃ j → Premise.cc H co t₂ t₃ j := ra_cc
  have a₃ : Premise.cc H co t₂ t₃ j → Premise.pc H co t₂ t₃ j := cc_pc hrel
  have a₄ : Premise.pc H co t₂ t₃ j → (Premise.pc ⊔ Premise.conflict) H co t₂ t₃ j :=
    fun h => Or.inl h
  have a₅ : (Premise.pc ⊔ Premise.conflict) H co t₂ t₃ j → Premise.ser H co t₂ t₃ j :=
    fun h => h.elim (pc_ser hrel) conflict_ser
  cases I <;> cases J <;> first
    | exact absurd h (by decide)
    | exact hp
    | exact a₁ hp
    | exact a₂ (a₁ hp)
    | exact a₃ (a₂ (a₁ hp))
    | exact a₄ (a₃ (a₂ (a₁ hp)))
    | exact a₅ (a₄ (a₃ (a₂ (a₁ hp))))
    | exact a₂ hp
    | exact a₃ (a₂ hp)
    | exact a₄ (a₃ (a₂ hp))
    | exact a₅ (a₄ (a₃ (a₂ hp)))
    | exact a₃ hp
    | exact a₄ (a₃ hp)
    | exact a₅ (a₄ (a₃ hp))
    | exact a₄ hp
    | exact a₅ (a₄ hp)
    | exact a₅ hp

/-- A commit order for a level is a commit order for each weaker level. -/
theorem IsCommitOrder.mono (h : I ≤ J) (hco : IsCommitOrder J H co) : IsCommitOrder I H co := by
  have := hco.strictTotal
  exact ⟨hco.strictTotal, hco.rel_le,
    hco.ax.mono fun _ _ _ hp => Level.premise_mono hco.rel_le h hp⟩

/-- A history that satisfies a level satisfies each weaker level. -/
theorem AbsHistory.Sat.mono (h : I ≤ J) (hs : H.Sat J) : H.Sat I := by
  obtain ⟨co, hco⟩ := hs
  exact ⟨co, hco.mono h⟩

namespace History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H : History κ ν}

/-- A history that satisfies a level satisfies each weaker level. -/
theorem Sat.mono (h : I ≤ J) (hs : H ⊨ J) : H ⊨ I := AbsHistory.Sat.mono h hs

theorem Consistent.mono (h : I ≤ J) (hs : H.Consistent J) : H.Consistent I :=
  ⟨hs.1, hs.2.mono h⟩

theorem ra_of_ser (hs : H ⊨ .ser) : H ⊨ .ra := hs.mono (by decide)
theorem si_of_ser (hs : H ⊨ .ser) : H ⊨ .si := hs.mono (by decide)
theorem pc_of_si (hs : H ⊨ .si) : H ⊨ .pc := hs.mono (by decide)
theorem cc_of_pc (hs : H ⊨ .pc) : H ⊨ .cc := hs.mono (by decide)
theorem ra_of_cc (hs : H ⊨ .cc) : H ⊨ .ra := hs.mono (by decide)
theorem rc_of_ra (hs : H ⊨ .ra) : H ⊨ .rc := hs.mono (by decide)

end History

end IsolationMonitoring
