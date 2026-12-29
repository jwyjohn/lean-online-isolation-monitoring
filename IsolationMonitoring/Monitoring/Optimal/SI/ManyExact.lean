module

public import IsolationMonitoring.Monitoring.Optimal.SER.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyUpdates

/-!
# Exact states for Snapshot Isolation with many keys

`Agree.eq` recovers the state of an accepted input from the read and update probes.
All rejected inputs have the same state. Thus `exact_resolvedUpdate` gives exactness
on the larger set `resolvedUpdate`. The theorem `monitors` gives correctness.

`run_eq_iff` characterizes state equality. `ncard_le` and `usesBits_of_monitors`
compare the state count and the number of bits with those of each correct checker.
For writer-first inputs with the same admissible continuations, the bridge gives
`exactRel_noBlindOverwrite` and `run_eq_iff_noBlindOverwrite`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Admissible OnlineChecker

variable {l r : List (Arrival ℕ ℕ)} {c d : Core}

/-- The probes recover both finite sets of the state. The comparison uses checkers
correct on the larger set `resolvedUpdate`. A checker correct only on `noBlindOverwrite`
can reach fewer states. The writer-first result uses `ExactRel`. The property `Exact`
alone does not include correctness. The theorem `monitors` gives it. -/
theorem Agree.eq (h : Agree l r c d) : c = d := by
  refine Core.ext (Finset.ext h.known) (Finset.ext ?_)
  rintro ⟨t, q⟩
  cases q with
  | session s => exact h.session t s
  | writer x => exact h.writer t x
  | group x => exact h.group t x

/-- Different states require a common admissible continuation with different verdicts.
G3 compares with checkers correct on the larger set `resolvedUpdate`. A checker correct
only on `noBlindOverwrite` can reach fewer states. The writer-first result uses `ExactRel`.
The property `Exact` alone does not include correctness. The theorem `monitors` gives it. -/
theorem exact_resolvedUpdate : siChecker.Exact .si resolvedUpdate resolvedUpdate := by
  refine exact_of_run_eq fun l r hl hr hd => ?_
  have hs : ofTrace l ⊨ .si ↔ ofTrace r ⊨ .si :=
    by_contra fun hn => hd ⟨[], by simpa using hl, by simpa using hr, by simpa using hn⟩
  rw [← monitors l hl, ← monitors r hr] at hs
  change (siChecker.run l : Option Core).isSome = true ↔
    (siChecker.run r : Option Core).isSome = true at hs
  cases hc : siChecker.run l <;> cases hd' : siChecker.run r
  · rfl
  · simp [hc, hd'] at hs
  · simp [hc, hd'] at hs
  exact congrArg some (Agree.eq ⟨⟨hl, hc⟩, ⟨hr, hd'⟩, hd⟩)

/-- Two states are equal exactly when no common admissible continuation distinguishes
the inputs. The comparison uses checkers correct on the larger set `resolvedUpdate`.
A checker correct only on `noBlindOverwrite` can reach fewer states. The writer-first
result uses `ExactRel`. The property `Exact` alone does not include correctness.
The theorem `monitors` gives it. -/
theorem run_eq_iff (hl : resolvedUpdate l) (hr : resolvedUpdate r) :
    siChecker.run l = siChecker.run r ↔ ¬ Distinguishable .si resolvedUpdate l r :=
  exact_resolvedUpdate.run_eq_iff monitors hl hr

/-- The SI checker reaches at most as many states as each checker correct on the
larger set `resolvedUpdate` when the latter count is finite. A checker correct only
on `noBlindOverwrite` can reach fewer states. The writer-first result uses `ExactRel`.
The property `Exact` alone does not include correctness. The theorem `monitors` gives it. -/
theorem ncard_le {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .si resolvedUpdate)
    {Q : Set (List (Arrival ℕ ℕ))} (hQ : ∀ l ∈ Q, resolvedUpdate l) (hf : (C.run '' Q).Finite) :
    (siChecker.run '' Q).ncard ≤ (C.run '' Q).ncard :=
  exact_resolvedUpdate.ncard_le hm hQ hf

/-- Each bit bound for a checker correct on the larger set `resolvedUpdate` also holds
for the SI checker. A checker correct only on `noBlindOverwrite` can reach fewer states.
The writer-first result uses `ExactRel`. The property `Exact` alone does not include
correctness. The theorem `monitors` gives it. -/
theorem usesBits_of_monitors {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .si resolvedUpdate)
    {Q : List (Arrival ℕ ℕ) → Prop} (hQ : ∀ l, Q l → resolvedUpdate l)
    {b : ℕ} (hb : C.UsesBits Q b) : siChecker.UsesBits Q b :=
  exact_resolvedUpdate.usesBits hm hQ hb

/-- The comparison with checkers correct on the larger set `resolvedUpdate` gives
`ExactRel` for writer-first inputs with the same admissible continuations. A checker
correct only on `noBlindOverwrite` can reach fewer states. The property `Exact` alone
does not include correctness. The theorem `monitors` gives it. -/
theorem exactRel_noBlindOverwrite : siChecker.ExactRel .si noBlindOverwrite noBlindOverwrite :=
  exact_resolvedUpdate.exactRel_noBlindOverwrite

/-- For writer-first inputs with the same admissible continuations, `ExactRel` gives
the state equality test. The comparison uses checkers correct on the larger set
`resolvedUpdate`. A checker correct only on `noBlindOverwrite` can reach fewer states.
The property `Exact` alone does not include correctness. The theorem `monitors` gives it. -/
theorem run_eq_iff_noBlindOverwrite (hl : noBlindOverwrite l) (hr : noBlindOverwrite r)
    (hs : SameFutures noBlindOverwrite l r) :
    siChecker.run l = siChecker.run r ↔ ¬ Distinguishable .si noBlindOverwrite l r :=
  exactRel_noBlindOverwrite.run_eq_iff monitors_noBlindOverwrite hl hr hs

end IsolationMonitoring.Optimal.SI.Many
