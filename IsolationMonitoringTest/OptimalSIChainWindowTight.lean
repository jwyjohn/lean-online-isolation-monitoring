module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Checks for the one-key chain window lower bound and tightness
-/

namespace IsolationMonitoring.OptimalSIChainWindowTight

open OnlineChecker
open IsolationMonitoring.Optimal.SI.ChainWindow

#guard 2 * (4 * 2 + 3 * 2) = 28
#guard 4 * 2 + 3 * 2 + 2 * Nat.clog 2 (2 + 1) + (2 + 2) ^ 2 + 1 = 35
#guard bits 2 4 2 = 63

example : NeedsBits .si (Admissible.stale 2) (Within 2 4 2) 1 := by
  exact IsolationMonitoring.Optimal.SI.ChainWindow.needsBits_values
    (I := .si) (d := 2) (V := 4) (S := 2)
    (by decide) (by decide) (by decide)

example :
    (checker (ν := ℕ) 2).Monitors .si (Admissible.stale 2) ∧
      (checker (ν := ℕ) 2).TightBits .si (Admissible.stale 2)
        (fun (V : ℕ) l => Within 2 V 2 l)
        (fun V => (Nat.clog 2 V + 1) / 2) 28 35 := by
  exact IsolationMonitoring.Optimal.SI.ChainWindow.monitors_tightBits
    (I := .si) (d := 2) (S := 2)
    (by decide) (by decide) (by decide)

end IsolationMonitoring.OptimalSIChainWindowTight
