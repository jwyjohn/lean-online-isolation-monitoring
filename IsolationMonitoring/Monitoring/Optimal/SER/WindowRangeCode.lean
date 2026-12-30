module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountCode
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeValues

/-!
# Codes for SER windows with few sessions

The expansion preserves the limits in `SI.Within d K V S`. The SI chain code
therefore bounds the bits for an injective code of the reached SER states.
Assume `1 ≤ S ≤ K` and `2 ≤ d`. Apart from the values the code uses at most
`1807 * fewBits d K S` bits. For `2 ≤ V`, the bound can use the depth `min d V`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open SI.Front (chainBits fewBits FewLimits rangeBits)

/-- For `0 < L` and `K * d ≤ S * L`, the SI chain code bounds the bits for SER
window states on `SI.Within d K V S`. -/
theorem usesBits_chains (d K V S L : ℕ) (hL : 0 < L) (hN : K * d ≤ S * L) :
    (checker d).UsesBits (SI.Within d K V S) (chainBits d K V S L) :=
  usesBits_of_front (SI.Front.usesBits_chains d K V S L hL hN)

/-- For `2 ≤ d` and `1 ≤ S ≤ K`, the code for SER states on `SI.Within d K V S`
uses `K * d * Nat.clog 2 (V + 1)` bits plus `1807 * fewBits d K S` bits. -/
theorem usesBits_few (d K V S : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    (checker d).UsesBits (SI.Within d K V S)
      (K * d * Nat.clog 2 (V + 1) + 1807 * fewBits d K S) :=
  usesBits_of_front (SI.Front.usesBits_few d K V S hd hs hk)

/-- For `2 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`, evaluate the code size at depth
`min d V` to bound the bits for SER states on `SI.Within d K V S`. -/
theorem usesBits_few_min (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    (checker d).UsesBits (SI.Within d K V S)
      (K * min d V * Nat.clog 2 (V + 1) + 1807 * fewBits (min d V) K S) :=
  usesBits_of_front (SI.Front.usesBits_few_min d K V S hd hv hs hk)

/-- At depth `d ≥ 2`, the code for SER states on the class of each `p : FewLimits d M`
uses at most `1807 + 69 * M` times the term `fewBits (min d p.V) p.K p.S`. -/
theorem usesBits_limits (d M : ℕ) (hd : 2 ≤ d) (p : FewLimits d M) :
    (checker d).UsesBits (SI.Within d p.K p.V p.S)
      ((1807 + 69 * M) * fewBits (min d p.V) p.K p.S) :=
  usesBits_of_front ((SI.Front.tightBits_few d M hd).1 p)

/-- For `3 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`, the SER window states on `SI.Within d K V S`
have an injective code of `2160 * rangeBits d K V S` bits. -/
theorem usesBits_range (d K V S : ℕ) (hd : 3 ≤ d) (hv : 2 ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    (checker d).UsesBits (SI.Within d K V S) (2160 * rangeBits d K V S) :=
  usesBits_of_front ((SI.Front.tightBits_range d hd).1 ⟨(S, K, V), hs, hk, hv⟩)

end IsolationMonitoring.Optimal.SER.Window
