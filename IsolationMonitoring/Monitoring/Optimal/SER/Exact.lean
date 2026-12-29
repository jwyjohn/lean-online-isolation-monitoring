module

public import IsolationMonitoring.Monitoring.Optimal.SER.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SER.Updates

/-!
# Exact states for Serializability without blind overwrites

`exact_resolvedUpdate` compares the port checker with checkers correct on the larger
set `resolvedUpdate`. The probes recover each part of an accepted state.
All violations give the same state. `ncard_le` and `usesBits_of_monitors` give the
minimum state count and the minimum bits.

`exactRel_noBlindOverwrite` gives the comparison on the smaller writer-first set for
inputs with the same admissible continuations.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open History OnlineChecker Admissible

variable {l r : List (Arrival ℕ ℕ)} {c d : Core}

/-- The probes recover each field of the state from the verdicts of common continuations. -/
theorem Agree.eq (h : Agree l r c d) : c = d := by
  refine Core.ext (funext h.known) (funext h.closed) ?_
  funext t q
  cases q with
  | sess s => exact h.session t s
  | ver x => exact h.writer t x
  | rg x => exact h.group t x

/-- G3 compares the checker with all checkers correct on the larger set `resolvedUpdate`.
Different states require a common continuation with different verdicts.
The bridge to writer-first inputs gives `exactRel_noBlindOverwrite`. -/
theorem exact_resolvedUpdate : serChecker.Exact .ser resolvedUpdate resolvedUpdate := by
  refine exact_of_run_eq fun l r hl hr hd => ?_
  have hs : ofTrace l ⊨ .ser ↔ ofTrace r ⊨ .ser :=
    by_contra fun hn => hd ⟨[], by simpa using hl, by simpa using hr, by simpa using hn⟩
  rw [← monitors l hl, ← monitors r hr] at hs
  change (serChecker.run l : Option Core).isSome = true ↔
    (serChecker.run r : Option Core).isSome = true at hs
  cases hc : serChecker.run l <;> cases hd' : serChecker.run r
  · rfl
  · simp [hc, hd'] at hs
  · simp [hc, hd'] at hs
  exact congrArg some (Agree.eq ⟨⟨hl, hc⟩, ⟨hr, hd'⟩, hd⟩)

/-- G3 compares with checkers correct on the larger set `resolvedUpdate`.
The state identifies exactly the inputs that no common continuation distinguishes.
See `exactRel_noBlindOverwrite` for the writer-first set. -/
theorem run_eq_iff (hl : resolvedUpdate l) (hr : resolvedUpdate r) :
    serChecker.run l = serChecker.run r ↔ ¬ Distinguishable .ser resolvedUpdate l r :=
  exact_resolvedUpdate.run_eq_iff monitors hl hr

/-- The port checker reaches at most as many states as each checker correct on the larger
set `resolvedUpdate`, when the latter count is finite. See `exactRel_noBlindOverwrite`
for the writer-first set. -/
theorem ncard_le {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .ser resolvedUpdate)
    {Q : Set (List (Arrival ℕ ℕ))} (hQ : ∀ l ∈ Q, resolvedUpdate l) (hf : (C.run '' Q).Finite) :
    (serChecker.run '' Q).ncard ≤ (C.run '' Q).ncard :=
  exact_resolvedUpdate.ncard_le hm hQ hf

/-- Each bit bound for a checker correct on the larger set `resolvedUpdate` also holds
for the port checker. See `exactRel_noBlindOverwrite` for the writer-first set. -/
theorem usesBits_of_monitors {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .ser resolvedUpdate)
    {Q : List (Arrival ℕ ℕ) → Prop} (hQ : ∀ l, Q l → resolvedUpdate l)
    {b : ℕ} (hb : C.UsesBits Q b) : serChecker.UsesBits Q b :=
  exact_resolvedUpdate.usesBits hm hQ hb

/-- The comparison with checkers correct on the larger set `resolvedUpdate` gives G3
on `noBlindOverwrite` for inputs with the same admissible continuations. -/
theorem exactRel_noBlindOverwrite : serChecker.ExactRel .ser noBlindOverwrite noBlindOverwrite :=
  exact_resolvedUpdate.exactRel_noBlindOverwrite

/-- The bridge from the comparison with checkers correct on the larger set `resolvedUpdate`
gives the state test on `noBlindOverwrite` for inputs with the same admissible continuations. -/
theorem run_eq_iff_noBlindOverwrite (hl : noBlindOverwrite l) (hr : noBlindOverwrite r)
    (hs : SameFutures noBlindOverwrite l r) :
    serChecker.run l = serChecker.run r ↔ ¬ Distinguishable .ser noBlindOverwrite l r :=
  exactRel_noBlindOverwrite.run_eq_iff monitors_noBlindOverwrite hl hr hs

end IsolationMonitoring.Optimal.SER
