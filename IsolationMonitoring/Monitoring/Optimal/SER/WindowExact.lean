module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowExactState

/-!
# Relative exactness of the SER window checker

Keys and values are natural numbers. Continuations can use values outside the limits
on measured prefixes.
The input class `Admissible.updateStale d` requires no blind overwrite and arrival
staleness at most `d`. All comparisons use checkers correct on this entire class.

* `run_eq_of_read_iff` uses only agreement on which single reads are admissible and
  agreement of SER verdicts on common admissible continuations.
* `exactRel` and `run_eq_iff` compare inputs with the same admissible continuations.
* `ncard_le` and `isLeast_ncard` compare the numbers of states that checkers reach on
  a set of such inputs. The comparisons concern finite numbers of states.
* `usesBits_of_monitors` transfers a bit bound on the states that a checker reaches
  on such a set. A bound of `b` bits permits at most `2 ^ b` states on the set.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible OnlineChecker
open Probes (read)

variable {d : ℕ} {l r l₀ : List (Arrival ℕ ℕ)}

/-- Assume two inputs in `updateStale d` admit the same single reads in session zero.
If no common admissible continuation separates them at SER, they reach the same state. -/
theorem run_eq_of_read_iff (hl : updateStale d l) (hr : updateStale d r)
    (hs : ∀ x, updateStale d (l ++ [read 0 x]) ↔ updateStale d (r ++ [read 0 x]))
    (hn : ¬ Distinguishable .ser (updateStale d) l r) :
    (checker d).run l = (checker d).run r := by
  have hv : ofTrace l ⊨ .ser ↔ ofTrace r ⊨ .ser :=
    by_contra fun h => hn ⟨[], by simpa using hl, by simpa using hr, by simpa using h⟩
  rw [← monitors d l hl, ← monitors d r hr] at hv
  change ((checker d).run l : Option State).isSome = true ↔
    ((checker d).run r : Option State).isSome = true at hv
  rcases run_spec hl with ⟨hl', _⟩ | ⟨σ, b, hl', hb, hσ⟩ <;>
    rcases run_spec hr with ⟨hr', _⟩ | ⟨τ, c, hr', hc, hτ⟩ <;> rw [hl', hr'] at hv ⊢
  · simp at hv
  · simp at hv
  · have he : σ.live = τ.live := by
      apply Finset.ext
      intro x
      rw [← hσ.read_iff hl 0, ← hτ.read_iff hr 0, hs]
    exact congrArg some (AcceptedRun.eq ⟨⟨hl.1.resolvedUpdate, hb⟩, hl.2, hσ⟩
      ⟨⟨hr.1.resolvedUpdate, hc⟩, hr.2, hτ⟩ he hn)

/-- Let two inputs in `updateStale d` have the same admissible continuations.
If the window checker reaches different states, a common continuation separates them at SER. -/
theorem exactRel (d : ℕ) :
    (checker d).ExactRel .ser (Admissible.updateStale d) (Admissible.updateStale d) :=
  fun _ _ hl hr hs hne => by_contra fun hn =>
    hne (run_eq_of_read_iff hl hr (fun x => hs [read 0 x]) hn)

/-- Two inputs in `updateStale d` with the same admissible continuations reach the
same state exactly when none of these continuations separates them at SER. -/
theorem run_eq_iff (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) :
    (checker d).run l = (checker d).run r ↔ ¬ Distinguishable .ser (updateStale d) l r :=
  (exactRel d).run_eq_iff (monitors d) hl hr hs

/-- Let `Q` contain inputs in `updateStale d` with the same admissible continuations as `l₀`.
If a SER monitor on `updateStale d` reaches finitely many states on `Q`, the window checker
reaches at most that many states on `Q`. -/
theorem ncard_le {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .ser (updateStale d))
    {Q : Set (List (Arrival ℕ ℕ))}
    (hQ : ∀ l ∈ Q, updateStale d l ∧ SameFutures (updateStale d) l₀ l)
    (hf : (C.run '' Q).Finite) :
    ((checker d).run '' Q).ncard ≤ (C.run '' Q).ncard :=
  (exactRel d).ncard_le hm hQ hf

/-- Let `Q` contain inputs in `updateStale d` with the same admissible continuations as `l₀`.
Assume the window checker reaches finitely many states on `Q`. It attains the minimum
finite state count on `Q` among SER monitors on `updateStale d`. -/
theorem isLeast_ncard {Q : Set (List (Arrival ℕ ℕ))}
    (hQ : ∀ l ∈ Q, updateStale d l ∧ SameFutures (updateStale d) l₀ l)
    (hf : ((checker d).run '' Q).Finite) :
    IsLeast {n | ∃ C : OnlineChecker ℕ ℕ, C.Monitors .ser (updateStale d) ∧
      (C.run '' Q).Finite ∧ (C.run '' Q).ncard = n} ((checker d).run '' Q).ncard :=
  ((exactRel d).exact_sameFutures l₀).isLeast_ncard (monitors d) hQ hf

/-- Let `Q` select inputs in `updateStale d` with the same admissible continuations as `l₀`.
Each bit bound on `Q` for a SER monitor on `updateStale d` also holds for the window checker. -/
theorem usesBits_of_monitors {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .ser (updateStale d))
    {Q : List (Arrival ℕ ℕ) → Prop}
    (hQ : ∀ l, Q l → updateStale d l ∧ SameFutures (updateStale d) l₀ l)
    {b : ℕ} (hb : C.UsesBits Q b) : (checker d).UsesBits Q b :=
  (exactRel d).usesBits hm hQ hb

end IsolationMonitoring.Optimal.SER.Window
