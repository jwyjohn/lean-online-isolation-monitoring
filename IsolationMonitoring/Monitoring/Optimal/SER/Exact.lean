module

public import IsolationMonitoring.Monitoring.Optimal.SER.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SER.Updates

/-!
# Exact states for Serializability without blind overwrites

`exact_resolvedUpdate` states that the port checker is exact on `resolvedUpdate`.
The probes recover each part of an accepted state. All violations give the same state.
On each subset of `resolvedUpdate`, `ncard_le` compares finite state counts.
If the port checker reaches finitely many states there, `isLeast_ncard` gives the minimum.
`usesBits_of_monitors` transfers each bit bound from a checker correct on all of
`resolvedUpdate`. A bound of `b` bits gives an injective code for the states that the
checker reaches on the subset. Thus it reaches at most `2 ^ b` states there.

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

/-- The port checker is exact on `resolvedUpdate`. For two inputs in this set, different
states require a common admissible continuation that distinguishes the inputs. -/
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

/-- Let both inputs belong to `resolvedUpdate`. They reach the same state exactly when
no common admissible continuation distinguishes them. -/
theorem run_eq_iff (hl : resolvedUpdate l) (hr : resolvedUpdate r) :
    serChecker.run l = serChecker.run r ↔ ¬ Distinguishable .ser resolvedUpdate l r :=
  exact_resolvedUpdate.run_eq_iff monitors hl hr

/-- Let `Q` contain only inputs in `resolvedUpdate`. Let a checker correct on
`resolvedUpdate` reach finitely many states on `Q`. The port checker reaches at most
that many states on `Q`. -/
theorem ncard_le {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .ser resolvedUpdate)
    {Q : Set (List (Arrival ℕ ℕ))} (hQ : ∀ l ∈ Q, resolvedUpdate l) (hf : (C.run '' Q).Finite) :
    (serChecker.run '' Q).ncard ≤ (C.run '' Q).ncard :=
  exact_resolvedUpdate.ncard_le hm hQ hf

/-- Let `Q` contain only inputs in `resolvedUpdate`. Suppose the port checker reaches
finitely many states on `Q`. Among checkers correct on `resolvedUpdate` that reach
finitely many states on `Q`, the port checker reaches the fewest states on `Q`. -/
theorem isLeast_ncard {Q : Set (List (Arrival ℕ ℕ))} (hQ : ∀ l ∈ Q, resolvedUpdate l)
    (hfin : (serChecker.run '' Q).Finite) :
    IsLeast {n | ∃ D : OnlineChecker ℕ ℕ, D.Monitors .ser resolvedUpdate ∧ (D.run '' Q).Finite ∧
      (D.run '' Q).ncard = n} (serChecker.run '' Q).ncard :=
  exact_resolvedUpdate.isLeast_ncard monitors hQ hfin

/-- Let `Q` contain only inputs in `resolvedUpdate`. Each bit bound on `Q` for a
checker correct on `resolvedUpdate` also holds on `Q` for the port checker. -/
theorem usesBits_of_monitors {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .ser resolvedUpdate)
    {Q : List (Arrival ℕ ℕ) → Prop} (hQ : ∀ l, Q l → resolvedUpdate l)
    {b : ℕ} (hb : C.UsesBits Q b) : serChecker.UsesBits Q b :=
  exact_resolvedUpdate.usesBits hm hQ hb

/-- On `noBlindOverwrite`, the port checker is exact for inputs with the same
admissible continuations. -/
theorem exactRel_noBlindOverwrite : serChecker.ExactRel .ser noBlindOverwrite noBlindOverwrite :=
  exact_resolvedUpdate.exactRel_noBlindOverwrite

/-- Let two inputs in `noBlindOverwrite` have the same admissible continuations.
They reach the same state exactly when none of these continuations distinguishes them. -/
theorem run_eq_iff_noBlindOverwrite (hl : noBlindOverwrite l) (hr : noBlindOverwrite r)
    (hs : SameFutures noBlindOverwrite l r) :
    serChecker.run l = serChecker.run r ↔ ¬ Distinguishable .ser noBlindOverwrite l r :=
  exactRel_noBlindOverwrite.run_eq_iff monitors_noBlindOverwrite hl hr hs

end IsolationMonitoring.Optimal.SER
