module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowExact

/-!
# A lower bound from one class of SER inputs

Group the inputs in `SI.Within d K V S` by their continuations under
`Admissible.updateStale d`. The name limits apply only to the prefixes.
`needsBits_sameFutures` uses the number of states of the SER window checker in one group.
The largest such count gives the strongest of these bounds on the whole set.
The groups can share states, so their counts need not add.
The largest count can be smaller than the number of states on the whole set.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker

/-- Let all inputs in `Q` belong to `SI.Within d K V S` and admit the same
continuations under `Admissible.updateStale d`.
Let `M` count the states of the SER window checker on `Q`. Each SER checker correct on all
of `Admissible.updateStale d` needs at least `Nat.clog 2 M` bits on `SI.Within d K V S`. -/
theorem needsBits_sameFutures {d K V S : ℕ} {Q : Set (List (Arrival ℕ ℕ))}
    {l₀ : List (Arrival ℕ ℕ)} (hQ : ∀ l ∈ Q, SI.Within d K V S l)
    (hs : ∀ l ∈ Q, SameFutures (Admissible.updateStale d) l₀ l) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      (Nat.clog 2 (((checker d).run '' Q).ncard)) :=
  (exactRel d).needsBits (fun l hl => ⟨(hQ l hl).1, hs l hl⟩) hQ le_rfl

end IsolationMonitoring.Optimal.SER.Window
