module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCount
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeFew
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePair
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairLower
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairTight

/-!
# Tight bit bounds for SER at depth two

For positive key and session limits and a value limit of at least two,
`tightBits_pair` gives factor 1880 and no additive term. It counts bits
for a code of the states reached by `pairChecker` on `SI.Within 2 K V S`.
The lower bound applies to each SER checker correct on `Admissible.updateStale 2`.
It combines the tag cost with the bound for few sessions or the joint bound.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window.Pair

open OnlineChecker
open SI.Front (RangeLimits fewBits jointBits)
open SI.Front.Pair (tagBits lowerBits)

variable {K V S b : ℕ}

/-- For `2 ≤ V` and `1 ≤ S`, the value tag cost is at most 73 times the bits
in a code of the states reached on `SI.Within 2 K V S` by any checker correct
for SER on `Admissible.updateStale 2`. -/
theorem tag_cost (hv : 2 ≤ V) (hs : 1 ≤ S) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors .ser (Admissible.updateStale 2)) (hh : C.UsesBits (SI.Within 2 K V S) b) :
    K*2 * Nat.clog 2 (Nat.clog 2 V+3) ≤ 73*b :=
  SI.Front.Pair.tag_cost_of (Level.le_ser .si)
    (needsBits_few 2 K V 1 le_rfl hv le_rfl) hs C hc hh

/-- For `2 ≤ V` and `1 ≤ S`, every SER checker correct on `Admissible.updateStale 2`
needs at least `tagBits K V` bits on `SI.Within 2 K V S`. -/
theorem needsBits_tags (K V S : ℕ) (hv : 2 ≤ V) (hs : 1 ≤ S) :
    NeedsBits .ser (Admissible.updateStale 2) (SI.Within 2 K V S) (tagBits K V) :=
  fun C hc _ hh => SI.Front.Pair.tagBits_le (tag_cost hv hs C hc hh)

/-- For `1 ≤ K`, `1 ≤ S` and `2 ≤ V`, a code for the states of `pairChecker` on
`SI.Within 2 K V S` uses at most 1880 times the lower bound for each checker
correct for SER on `Admissible.updateStale 2`. -/
theorem tightBits_pair :
    pairChecker.TightBits .ser (Admissible.updateStale 2)
      (fun p : RangeLimits => SI.Within 2 p.val.2.1 p.val.2.2 p.val.1)
      (fun p => lowerBits p.val.2.1 p.val.2.2 p.val.1) 1880 0 := by
  refine ⟨fun p => usesBits_of_pair (SI.Front.Pair.tightBits_pair.1 p),?_⟩
  rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩ C hc b hh
  refine max_le (needsBits_tags K V S hv hs C hc b hh) ?_
  change (if S ≤ K then fewBits 2 K S else jointBits 2 K S) ≤ b
  split
  · exact needsBits_few 2 K V S le_rfl hv hs ‹S ≤ K› C hc b hh
  · exact needsBits_joint 2 K V S le_rfl (by omega) hv C hc b hh

end IsolationMonitoring.Optimal.SER.Window.Pair
