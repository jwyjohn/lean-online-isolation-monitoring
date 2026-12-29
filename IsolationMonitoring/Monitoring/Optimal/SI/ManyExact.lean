module

public import IsolationMonitoring.Monitoring.Optimal.SER.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyUpdates

/-!
# Exact states for Snapshot Isolation with many keys

On `resolvedUpdate`, `monitors` proves correctness and `exact_resolvedUpdate` proves
exactness. The read and update probes recover each accepted state by `Agree.eq`.
All rejected inputs reach `none`. The theorem `run_eq_iff` characterizes state equality.

For `ncard_le`, `isLeast_ncard` and `usesBits_of_monitors`, let `C` be any online checker
that monitors SI on all of `resolvedUpdate`. Measure both checkers on the same subset
of that set. A checker that only needs to monitor SI on `noBlindOverwrite` can reach
fewer states on some subsets.

On `noBlindOverwrite`, `exactRel_noBlindOverwrite` and `run_eq_iff_noBlindOverwrite`
apply to pairs with the same admissible continuations under that promise.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Admissible OnlineChecker

variable {l r : List (Arrival ℕ ℕ)} {c d : Core}

/-- Two accepted inputs related by `Agree` have equal cores. -/
theorem Agree.eq (h : Agree l r c d) : c = d := by
  refine Core.ext (Finset.ext h.known) (Finset.ext ?_)
  rintro ⟨t, q⟩
  cases q with
  | session s => exact h.session t s
  | writer x => exact h.writer t x
  | group x => exact h.group t x

/-- If two inputs in `resolvedUpdate` reach different states, a common admissible
continuation gives different SI verdicts. -/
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

/-- Two inputs in `resolvedUpdate` reach the same state exactly when no common
admissible continuation gives different SI verdicts. -/
theorem run_eq_iff (hl : resolvedUpdate l) (hr : resolvedUpdate r) :
    siChecker.run l = siChecker.run r ↔ ¬ Distinguishable .si resolvedUpdate l r :=
  exact_resolvedUpdate.run_eq_iff monitors hl hr

/-- Let `Q` be a subset of `resolvedUpdate`. If `C` reaches finitely many states
on `Q`, `siChecker` reaches at most that many states on `Q`. -/
theorem ncard_le {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .si resolvedUpdate)
    {Q : Set (List (Arrival ℕ ℕ))} (hQ : ∀ l ∈ Q, resolvedUpdate l) (hf : (C.run '' Q).Finite) :
    (siChecker.run '' Q).ncard ≤ (C.run '' Q).ncard :=
  exact_resolvedUpdate.ncard_le hm hQ hf

/-- Let `Q` be a subset of `resolvedUpdate`. If `siChecker` reaches finitely many states
on `Q`, it attains the least finite state count on `Q` among the checkers in the comparison. -/
theorem isLeast_ncard {Q : Set (List (Arrival ℕ ℕ))} (hQ : ∀ l ∈ Q, resolvedUpdate l)
    (hfin : (siChecker.run '' Q).Finite) :
    IsLeast {n | ∃ D : OnlineChecker ℕ ℕ, D.Monitors .si resolvedUpdate ∧ (D.run '' Q).Finite ∧
      (D.run '' Q).ncard = n} (siChecker.run '' Q).ncard :=
  exact_resolvedUpdate.isLeast_ncard monitors hQ hfin

/-- On each subset `Q` of `resolvedUpdate`, each bit bound for `C` also holds
for `siChecker`. -/
theorem usesBits_of_monitors {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .si resolvedUpdate)
    {Q : List (Arrival ℕ ℕ) → Prop} (hQ : ∀ l, Q l → resolvedUpdate l)
    {b : ℕ} (hb : C.UsesBits Q b) : siChecker.UsesBits Q b :=
  exact_resolvedUpdate.usesBits hm hQ hb

/-- Let two inputs in `noBlindOverwrite` have the same admissible continuations.
If they reach different states, one such continuation gives different SI verdicts. -/
theorem exactRel_noBlindOverwrite : siChecker.ExactRel .si noBlindOverwrite noBlindOverwrite :=
  exact_resolvedUpdate.exactRel_noBlindOverwrite

/-- Let two inputs in `noBlindOverwrite` have the same admissible continuations.
They reach the same state exactly when none of these continuations gives different
SI verdicts. -/
theorem run_eq_iff_noBlindOverwrite (hl : noBlindOverwrite l) (hr : noBlindOverwrite r)
    (hs : SameFutures noBlindOverwrite l r) :
    siChecker.run l = siChecker.run r ↔ ¬ Distinguishable .si noBlindOverwrite l r :=
  exactRel_noBlindOverwrite.run_eq_iff monitors_noBlindOverwrite hl hr hs

end IsolationMonitoring.Optimal.SI.Many
