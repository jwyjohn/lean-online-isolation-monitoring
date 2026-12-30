module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeCode
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeGroups
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeOrders

/-!
# Bit bounds for SER with at most as many sessions as keys

Assume `2 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`. At depth `min d V`, take the maximum
of the bounds from window orders, write times, blocks and groups. This gives a
lower bound on `SI.Within d K V S` for each checker correct for SER on all of
`Admissible.updateStale d`. For fixed `d` and `M`, the bits for a code of reached
SER window states are within a factor of `1807 + 69*M` of this bound on the
classes of `FewLimits d M`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker
open SI.Front (fewBits FewLimits)

/-- For `2 ≤ d ≤ V` and `1 ≤ S ≤ K`, each checker correct for SER on
`Admissible.updateStale d` needs at least `fewBits d K S` bits on `SI.Within d K V S`. -/
theorem needsBits_few (d K V S : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S) (fewBits d K S) := by
  intro C hc b hb
  have hp : K/S*(2*(S/2)) ≤ K :=
    (Nat.mul_le_mul_left _ (show 2*(S/2) ≤ S by omega)).trans (Nat.div_mul_le_self K S)
  have hg : K/(2*S)*S + K/2 ≤ K := by
    have := Nat.div_mul_le_self K (2*S)
    rw [Nat.mul_left_comm] at this
    omega
  exact max_le (LowerBound.needsBits_windows (Level.le_ser .cc) (hs.trans hk) hs hv C hc b hb)
    (max_le (needsBits_times d (K/2) K V S (by omega) hs hv C hc b hb)
      (max_le (needsBits_blocks d (K/S) (S/2) K V S hp (by omega) hv C hc b hb)
        (needsBits_groups d (K/(2*S)) (K/2) K V S hd hg hs hv C hc b hb)))

/-- For `2 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`, the lower bound at depth `min d V` applies
on `SI.Within d K V S` to each checker correct for SER on `Admissible.updateStale d`. -/
theorem needsBits_few_min (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V)
    (hs : 1 ≤ S) (hk : S ≤ K) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      (fewBits (min d V) K S) := by
  intro C hc b hb
  have ha : ∀ l : List (Arrival ℕ ℕ), Admissible.updateStale (min d V) l →
      Admissible.updateStale d l := fun _ h => ⟨h.1,h.2.mono (min_le_left _ _)⟩
  exact needsBits_few _ _ _ _ (le_min hd hv) (min_le_right _ _) hs hk C (hc.mono ha)
    b (hb.mono fun l h => ⟨ha l h.1,h.2⟩)

/-- Assume `2 ≤ d` and take a triple in `FewLimits d M`. The SER window states
on `SI.Within d K V S` have a code of at most `(1807 + 69*M) * fewBits (min d V) K S` bits.
Each SER checker correct on `Admissible.updateStale d` needs at least
`fewBits (min d V) K S` bits on this class. The index type is empty for `M = 0`
and nonempty for `1 ≤ M`. -/
theorem tightBits_few (d M : ℕ) (hd : 2 ≤ d) :
    (checker d).TightBits .ser (Admissible.updateStale d)
      (fun p : FewLimits d M => SI.Within d p.K p.V p.S)
      (fun p => fewBits (min d p.V) p.K p.S) (1807 + 69*M) 0 :=
  ⟨usesBits_limits d M hd, fun p => needsBits_few_min _ _ _ _ hd p.values p.sessions p.keys⟩

end IsolationMonitoring.Optimal.SER.Window
