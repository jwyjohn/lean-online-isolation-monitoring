module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairLower

/-!
# A count at depth two for levels from SI to SER

Session zero writes pairs of distinct values on successive keys.
The theorem `sat_tail` gives SER for every such extension of an admissible
depth one prefix on the preceding keys. The theorem `pair_card` gives the
count of code words for a checker correct on `Admissible.updateStale 2`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window.Pair

open History OnlineChecker

variable {I : Level} {K V S i n b R : ℕ} {l w : List (Arrival ℕ ℕ)}

/-- Session zero writes the first value at key `i` and updates it to the second value. -/
def duo (i x y : ℕ) : List (Arrival ℕ ℕ) := SI.Front.Pair.duo i x y

/-- Concatenate zero to `n` inputs of the form `duo k x y` for consecutive keys
starting at `i`. For each key, choose distinct values `x` and `y` below `V`. -/
def tails (V i : ℕ) : ℕ → Finset (List (Arrival ℕ ℕ)) := SI.Front.Pair.tails V i

/-- After a prefix in `SI.Within 1 i V 1`, every continuation in `tails V i n`
preserves SER and gives an input in `SI.Within 1 (i+n) V 1`. -/
theorem sat_tail (hl : SI.Within 1 i V 1 l) (hw : w ∈ tails V i n) :
    SI.Within 1 (i+n) V 1 (l ++ w) ∧ ofTrace (l ++ w) ⊨ .ser := by
  have h := (SI.Front.Pair.tail_spec hl hw).1
  exact ⟨h,Admissible.sat_small .ser le_rfl h.1⟩

variable (C : OnlineChecker ℕ ℕ)

/-- Let `1 ≤ S` and `0 < R`. At any level from SI to SER, let a checker correct
on `Admissible.updateStale 2` use `b` bits on `SI.Within 2 K V S`. If
`2^(R*(b+1)) < V`, the code space contains at least `R^K` elements. -/
theorem pair_card (hi : Level.si ≤ I) (hc : C.Monitors I (Admissible.updateStale 2))
    (hh : C.UsesBits (SI.Within 2 K V S) b) (hs : 1 ≤ S) (hr : 0 < R)
    (hv : 2^(R*(b+1)) < V) : R^K ≤ 2^b :=
  SI.Front.Pair.pair_card_of_le C hi hc hh hs hr hv

end IsolationMonitoring.Optimal.SER.Window.Pair
