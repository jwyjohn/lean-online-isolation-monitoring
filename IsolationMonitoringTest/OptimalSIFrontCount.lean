module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# State counts for the SI front checker

Use as many values as window cells on each key. The window then contains every
version of that key. Enumerate external read sets and final writes from these windows.
Compare states by equality of the two finite maps. Count the rejection state once.
For four keys and three rounds, test the probe for each of the eight choices between
the two groups of keys.
-/

namespace IsolationMonitoring.OptimalSIFrontCount

open SI.Front

/-- All subsets of a list of distinct values, in the order of the list. -/
def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | v :: vs =>
    let xs := subsets vs
    xs ++ xs.map (v :: ·)

/-- Read a subset of the versions of the key. A write needs a fresh value and a read
of this key if it already has a version. -/
def actions (σ : Core ℕ ℕ) (d k : ℕ) : List (List (Op ℕ ℕ)) :=
  let w := σ.window k
  (subsets w).flatMap fun r =>
    let ops := r.map (Op.read k)
    if !w.isEmpty && r.isEmpty then [ops]
    else ops :: ((List.range d).filter fun v => !w.contains v).map fun v =>
      ops ++ [.write k v]

/-- Enumerate all combinations on the keys and all choices of a session. -/
def arrivals (σ : Core ℕ ℕ) (d K S : ℕ) : List (Arrival ℕ ℕ) :=
  let txns := (List.range K).foldl (fun ts k =>
    ts.flatMap fun t => (actions σ d k).map (t ++ ·)) [[]]
  (List.range S).flatMap fun s => txns.map fun ops => ⟨s, ⟨ops⟩⟩

/-- Close the set of states under the step. Return no count if the fuel runs out. -/
def count (d K S fuel : ℕ) : Option ℕ := Id.run do
  let c := checker ℕ ℕ d
  let mut states := #[c.init]
  for i in [:fuel] do
    if i == states.size then return some i
    let some σ := states[i]? |>.join | continue
    for a in arrivals σ d K S do
      let t := c.step (some σ) a
      if !states.contains t then states := states.push t
  return none

#guard count 2 1 4 35 = some 34
#guard count 3 1 2 54 = some 53
#guard count 2 2 2 311 = some 310

#guard sessionBits 256 16 = 32
#guard sessionRate 256 16 = 16

/-- In the first update round choose the diagonal. In the second choose the other pairs. -/
def alternating : Choices 3 2 :=
  fun t i j => decide ((t.val = 0) ↔ i = j)

/-- Check that each probe is admissible and that the checker reports the corresponding bit. -/
def testsChoice (t i j : Fin 2) : Bool :=
  let l := rounds alternating 3 ++ roundProbe (d := 3) t i j
  decide (Admissible.updateStale 3 l) && ((checker ℕ ℕ 3).verdictAfter l != alternating t i j)

#guard decide (SI.Within 3 4 3 4 (rounds alternating 3))
#guard (checker ℕ ℕ 3).verdictAfter (rounds alternating 3)
#guard (List.finRange 2).all fun t => (List.finRange 2).all fun i =>
  (List.finRange 2).all fun j => testsChoice t i j
#guard sourceRank (d := 3) (K := 4) (rounds alternating 3) 2 (0,1) <
  sourceRank (d := 3) (K := 4) (rounds alternating 3) 2 (1,1)

end IsolationMonitoring.OptimalSIFrontCount
