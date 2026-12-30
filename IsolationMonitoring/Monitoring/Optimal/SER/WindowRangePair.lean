module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountGraph
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairBits

/-!
# A SER checker with bit tests at depth two

For each arrival, take two steps of the SI checker with bit tests. The second
step repeats the external reads of keys that the arrival does not write.
The state stores the window tags and the minimum lags of the expanded input.
The step keeps neither the input nor the expansion.

The checker monitors SER on `Admissible.updateStale 2`. The expansion preserves
the class `SI.Within 2 K V S`. Each code of the reached SI states on this class
also gives a code for the reached states of this SER checker.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window.Pair

open History OnlineChecker
open SI.Front (fewBits)
open SI.Front.Pair (pairBits)

/-- The SER checker at depth two uses two SI steps per arrival.
On accepted inputs in `Admissible.updateStale 2`, each full window stores a bit
position where its two values differ. It also stores the bit of the newer value
at that position. -/
def pairChecker : OnlineChecker ℕ ℕ where
  State := Option (SI.Front.Core ℕ ℕ)
  init := SI.Front.Pair.pairChecker.init
  step σ a := SI.Front.Pair.pairChecker.step (SI.Front.Pair.pairChecker.step σ a)
    ⟨a.sid,repeatReads a.txn⟩
  verdict σ := σ.isSome

/-- Decide equality of the two finite maps or the rejection state. -/
instance : DecidableEq pairChecker.State :=
  inferInstanceAs (DecidableEq (Option (SI.Front.Core ℕ ℕ)))

variable {l : List (Arrival ℕ ℕ)} {K V S b : ℕ}

private theorem fold_expand {α : Type} (step : α → Arrival ℕ ℕ → α) (s : α)
    (l : List (Arrival ℕ ℕ)) :
    l.foldl (fun σ a => step (step σ a) ⟨a.sid,repeatReads a.txn⟩) s =
      (expand l).foldl step s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (step (step s a) ⟨a.sid,repeatReads a.txn⟩)

/-- On every input, the SER checker with bit tests reaches the state of the SI
checker with bit tests on the expansion. -/
theorem run_expand (l : List (Arrival ℕ ℕ)) :
    pairChecker.run l = SI.Front.Pair.pairChecker.run (expand l) :=
  fold_expand SI.Front.Pair.pairChecker.step SI.Front.Pair.pairChecker.init l

/-- On `Admissible.updateStale 2`, the SER state contains the tags and lags of the
SI front state on the expansion. Rejection gives `none`. -/
theorem run_tags (hl : Admissible.updateStale 2 l) :
    pairChecker.run l =
      ((SI.Front.checker ℕ ℕ 2).run (expand l)).map SI.Front.Pair.pack :=
  (run_expand l).trans (SI.Front.Pair.run (updateStale_expand hl))

/-- The checker with bit tests monitors SER on inputs without blind overwrites
and with arrival staleness at most two. -/
theorem monitors : pairChecker.Monitors .ser (Admissible.updateStale 2) := by
  intro l hl
  rw [verdictAfter,run_expand,← sat_expand_iff hl,
    ← SI.Front.Pair.monitors _ (updateStale_expand hl)]
  rfl

/-- A code for the SI checker with bit tests on `SI.Within 2 K V S` gives a code
of the same size for the SER checker with bit tests on that class. -/
theorem usesBits_of_pair
    (h : SI.Front.Pair.pairChecker.UsesBits (SI.Within 2 K V S) b) :
    pairChecker.UsesBits (SI.Within 2 K V S) b := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun l r hl hr => ?_⟩
  rw [run_expand,run_expand]
  exact he _ _ (within_expand hl) (within_expand hr)

/-- The states of the SER checker with bit tests on `SI.Within 2 K V S` have a code
of `pairBits K V S` bits. -/
theorem usesBits (K V S : ℕ) : pairChecker.UsesBits (SI.Within 2 K V S) (pairBits K V S) :=
  usesBits_of_pair (SI.Front.Pair.usesBits K V S)

/-- For `1 ≤ S ≤ K`, the code for the reached states on `SI.Within 2 K V S` uses
`K*2 * Nat.clog 2 (Nat.clog 2 V+3)` bits plus `1807 * fewBits 2 K S` bits. -/
theorem usesBits_few (K V S : ℕ) (hs : 1 ≤ S) (hk : S ≤ K) :
    pairChecker.UsesBits (SI.Within 2 K V S)
      (K*2 * Nat.clog 2 (Nat.clog 2 V+3) + 1807 * fewBits 2 K S) :=
  usesBits_of_pair (SI.Front.Pair.usesBits_few K V S hs hk)

end IsolationMonitoring.Optimal.SER.Window.Pair
