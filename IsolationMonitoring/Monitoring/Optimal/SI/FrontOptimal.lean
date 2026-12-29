module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontBits

/-!
# The SI front checker and the lower bound in the number of sessions

The input has no blind overwrite and arrival staleness at most `d`.
`monitors_updateStale` gives correctness on this set.
`tightBits` compares the bit bound of the front checker with the lower bound on the
sets `SI.Within d K V S` for each number of sessions `S`. The factor is `2 * K`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

/-- With no blind overwrite and arrival staleness at most `d`, the front checker monitors SI
for any number of keys. -/
theorem monitors_updateStale {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (d : ℕ) :
    (checker κ ν d).Monitors .si (Admissible.updateStale d) := monitors d

/-- Let the input have no blind overwrite and arrival staleness at most `d`. With at least
one key and `d` available values, the bit bounds are tight in the session limit. The factor
is `2 * K` and the additive term `extraBits d K V` is independent of the session limit. -/
theorem tightBits (d K V : ℕ) (hk : 1 ≤ K) (hv : d ≤ V) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d) (SI.Within d K V)
      (fun S => (S - 1) * Nat.log 2 d) (2 * K) (extraBits d K V) :=
  ⟨usesBits d K V, fun S =>
    Optimal.LowerBound.needsBits_updateStale (by decide : Level.cc ≤ .si) d K V S hk hv⟩

end IsolationMonitoring.SI.Front
