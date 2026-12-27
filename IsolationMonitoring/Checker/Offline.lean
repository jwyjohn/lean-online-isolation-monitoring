module

public import IsolationMonitoring.Isolation.Restrict

/-!
# Offline checkers

An offline checker gets a full history and gives a verdict. The verdict `true` means that the
checker found no violation. The verdict `false` means that the checker reports a violation.

## Main definitions

* `OfflineChecker κ ν`: a function from histories to verdicts.
* `OfflineChecker.Sound C I A`: on the inputs that satisfy the assumption `A`, each reported
  violation is a violation of level `I`.
* `OfflineChecker.Complete C I A`: on these inputs, the checker reports each violation.
* `OfflineChecker.Decides C I A`: on these inputs, the verdict is `true` if and only if the
  history satisfies `I`.

The assumption `A` is, for example, `History.Differentiated`.
-/

@[expose] public section

namespace IsolationMonitoring

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- An offline checker: a function from histories to verdicts. `true` means no violation. -/
abbrev OfflineChecker (κ ν : Type) := History κ ν → Bool

namespace OfflineChecker

variable (C : OfflineChecker κ ν) (I : Level) (A A' : History κ ν → Prop)

/-- Each reported violation is a violation. -/
def Sound : Prop := ∀ H, A H → C H = false → ¬ H ⊨ I

/-- The checker reports each violation. -/
def Complete : Prop := ∀ H, A H → ¬ H ⊨ I → C H = false

/-- The verdict is `true` if and only if the history satisfies the level. -/
def Decides : Prop := ∀ H, A H → (C H = true ↔ H ⊨ I)

variable {C I A A'}

theorem decides_iff : C.Decides I A ↔ C.Sound I A ∧ C.Complete I A := by
  constructor
  · intro h
    refine ⟨fun H hA hf hs => ?_, fun H hA hv => ?_⟩
    · rw [(h H hA).mpr hs] at hf
      exact Bool.noConfusion hf
    · cases hc : C H with
      | false => rfl
      | true => exact absurd ((h H hA).mp hc) hv
  · rintro ⟨hs, hc⟩ H hA
    constructor
    · intro ht
      by_contra hv
      rw [hc H hA hv] at ht
      exact Bool.noConfusion ht
    · intro hsat
      cases hC : C H with
      | false => exact absurd hsat (hs H hA hC)
      | true => rfl

theorem Decides.sound (h : C.Decides I A) : C.Sound I A := (decides_iff.mp h).1

theorem Decides.complete (h : C.Decides I A) : C.Complete I A := (decides_iff.mp h).2

/-- A checker that is correct under an assumption is correct under a stronger assumption. -/
theorem Decides.mono (h : C.Decides I A) (hA : ∀ H, A' H → A H) : C.Decides I A' :=
  fun H hH => h H (hA H hH)

end OfflineChecker

end IsolationMonitoring
