module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeFew
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeLetters
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeValues

/-!
# Bit bounds for SER at depth at least three

For `3 ≤ d ≤ V` and `1 ≤ S`, the rows of letters and the bound for one session
give a lower bound within a factor of 353 of the cost of the value names.
For `3 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`, the factor for a code of the SER window
states reached on `SI.Within d K V S` is 2160. The comparison covers all SER
checkers correct on `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker
open SI.Front (letterBits rangeBits)

variable {d K S V b : ℕ}

/-- For `3 ≤ d ≤ V` and `1 ≤ S`, the window term is at most 353 times the bits
of any code of the states reached on `SI.Within d K V S` by a checker correct for
SER on all of `Admissible.updateStale d`. -/
theorem window_le_bits (hd : 3 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S)
    (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .ser (Admissible.updateStale d))
    (hh : C.UsesBits (SI.Within d K V S) b) :
    K*d * Nat.clog 2 (V+1) ≤ 353*b :=
  SI.Front.window_le_bits_of (lag_probe (Level.le_ser .si))
    (needsBits_few d K V 1 (by omega) hv le_rfl) hd hv hs C hc hh

/-- For `3 ≤ d ≤ V` and `1 ≤ S`, each checker correct for SER on
`Admissible.updateStale d` needs at least `letterBits d K V` bits on `SI.Within d K V S`. -/
theorem needsBits_letters (d K V S : ℕ) (hd : 3 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S) (letterBits d K V) := by
  intro C hc b hh
  have := window_le_bits hd hv hs C hc hh
  unfold letterBits
  omega

/-- For `3 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`, the code for reached SER window states
on `SI.Within d K V S` is within a factor of 2160 of the lower bound for each
checker correct for SER on `Admissible.updateStale d`. -/
theorem tightBits_range (d : ℕ) (hd : 3 ≤ d) :
    (checker d).TightBits .ser (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ 2 ≤ p.2.2} =>
        SI.Within d p.val.2.1 p.val.2.2 p.val.1)
      (fun p => rangeBits d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  have hd' : 2 ≤ d := by omega
  constructor
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩
    exact usesBits_range d K V S hd hv hs hk
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩ C hc b hh
    exact SI.Front.rangeBits_le hv hs hk (needsBits_few_min d K V S hd' hv hs hk C hc b hh)
      (fun h => needsBits_letters d K V S hd h hs C hc b hh)

end IsolationMonitoring.Optimal.SER.Window
