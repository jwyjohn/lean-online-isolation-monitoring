module

public import IsolationMonitoring
import IsolationMonitoringTest.OptimalSIMany
meta import IsolationMonitoring

/-!
# Executable checks for SER with no blind overwrite and bounded arrival staleness

`agrees` checks the promise and compares the SER verdict with reference search on every
prefix. The cases include write skew, a fork, a cycle of three updates and a path through
expired versions. Write skew separates the SER window checker from the SI front checker.
The code test checks the window values and the minimum lags for three sessions.
`separates` checks the probes of session, writer and reader group entries.
Two other inputs have the same retained versions in opposite orders.
The kernel compares states after two orders of arrivals and writes at depths one and two.

`repeated` extends the input with a read in each transaction. `within` uses the staleness
test to check for earlier writers. `withinSize` tests the two table sizes after each arrival.
The repeated reads give the same state as one read.

`expandedAgrees` compares SER with SI after the extra reads. In `linked`, one
anti-dependency gives two sources the same rank on key 1 after expansion.
The probes of three rounds test all eight choices between two groups of keys.
For small windows with `V = d`, `countStates` counts distinct states by applying
the SER step until the set of states stops growing.

The schedules test window orders, write times, blocks and groups of readers. The rows of
letters test two orders of an old value and a new value relative to zero.
At depth two, `pairAgrees` compares the checker with bit tests with reference
search. It also compares its state with the packed SER window state.

`rangeAgrees` checks both choices of the SER checker against reference search.
One transaction writes one key in each of 16 inputs. At depth two the window
checker keeps 16 states on these inputs. The checker with bit tests keeps one.
The code bounds also separate the two checkers on `SI.Within 2 1 65536 1`.

`checkPrefixes` compares `allDepthChecker` with SER search at depths zero to three.
On `optionalWrites` the SER window checker reaches one state at depth zero and
16 states at depth one. The selected checker reaches one state at both depths.
-/

namespace IsolationMonitoring.OptimalSERWindow

open History Admissible Optimal.SER.Window
open Optimal.SER (writeSkew)
open Probes (read update)

/-- Check the promise and compare a checker with SER search at every prefix. -/
def checkPrefixes (C : ℕ → OnlineChecker ℕ ℕ) (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p => decide (updateStale d p) &&
    (C d).verdictAfter p == Reference.search .ser (ofTrace p)

/-- Test the window checker against SER search on each prefix. -/
def agrees (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool := checkPrefixes checker d l

/-- Session `s` replaces version `v` of key `k` with version `v + 1`. -/
def change (s k v : ℕ) : Arrival ℕ ℕ := ⟨s, ⟨[.read k v, .write k (v + 1)]⟩⟩

/-! ### Orders of arrivals and writes, and the session of an update -/

section

open OrderInputs

example : (checker 1).run [seed 0, seed 1] = (checker 1).run [seed 1, seed 0] := by
  decide +kernel
example : (checker 1).run [both 0 1] = (checker 1).run [both 1 0] := by decide +kernel
example : (checker 1).run [seed 0] ≠ (checker 1).run (updated 0) := by decide +kernel
example : (checker 1).verdictAfter (updated 0 ++ [read 1 (0, 1)]) = true := by decide +kernel

-- At depth one every admissible input satisfies SER.
example (l : List (Arrival ℕ ℕ)) (hl : updateStale 1 l) :
    (checker 1).verdictAfter l = true :=
  (monitors 1 l hl).mpr (Admissible.sat_small .ser le_rfl hl)

example : (checker 2).run [seed 0, seed 1] = (checker 2).run [seed 1, seed 0] := by
  decide +kernel
example : (checker 2).run [both 0 1] = (checker 2).run [both 1 0] := by decide +kernel
example : (checker 2).run (twoUpdates 0 1) = (checker 2).run (twoUpdates 1 0) := by
  decide +kernel
example : (checker 2).run (updated 0) ≠ (checker 2).run (updated 1) := by decide +kernel
example : (checker 2).verdictAfter (updated 0 ++ [read 1 (0, 0)]) = true := by decide +kernel
example : (checker 2).verdictAfter (updated 1 ++ [read 1 (0, 0)]) = false := by decide +kernel
example : (checker 2).run (updated 0 ++ [read 1 (0, 0)]) = (checker 2).run (updated 0) := by
  decide +kernel
example : (checker 2).run (updated 0 ++ [read 1 (0, 1)]) ≠ (checker 2).run (updated 0) := by
  decide +kernel

example : (checker 1).run [seed 0, seed 1] = (checker 1).run [seed 1, seed 0] ∧
    (checker 1).run [both 0 1] = (checker 1).run [both 1 0] := by decide
example : (checker 2).run [seed 0, seed 1] = (checker 2).run [seed 1, seed 0] ∧
    (checker 2).run [both 0 1] = (checker 2).run [both 1 0] := by decide

end

/-! ### Write skew separates SI and SER -/

/-- The SI front checker accepts write skew at every staleness bound of at least two. -/
theorem front_accepts {d : ℕ} (hd : 2 ≤ d) :
    (SI.Front.checker ℕ ℕ d).verdictAfter writeSkew = true :=
  (writeSkew_level hd).2.2.2.2 _ (SI.Front.monitors_updateStale d)

#guard agrees 2 writeSkew
#guard Reference.search .si (ofTrace writeSkew)
#guard !Reference.search .ser (ofTrace writeSkew)
#guard (SI.Front.checker ℕ ℕ 2).verdictAfter writeSkew
#guard !(checker 2).verdictAfter writeSkew
#guard (checker 2).verdictAfter writeSkew.dropLast

/-! ### Cycles, forks and small windows -/

/-- Three updates form a cycle of anti-dependencies. -/
def cycle : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0, .write 2 0]⟩⟩,
   ⟨0, ⟨[.read 0 0, .read 1 0, .write 0 1]⟩⟩,
   ⟨1, ⟨[.read 1 0, .read 2 0, .write 1 1]⟩⟩,
   ⟨2, ⟨[.read 2 0, .read 0 0, .write 2 1]⟩⟩]

#guard agrees 2 cycle
#guard (checker 2).verdictAfter cycle.dropLast
#guard !(checker 2).verdictAfter cycle
#guard agrees 2 Examples.lostUpdate.arrivals
#guard !(checker 2).verdictAfter Examples.lostUpdate.arrivals
#guard agrees 0 [⟨0, ⟨[.write 0 0]⟩⟩, ⟨1, ⟨[]⟩⟩]
#guard agrees 1 [⟨0, ⟨[.write 0 0]⟩⟩, change 1 0 0, change 2 0 1, read 0 (0, 2)]

/-- Session 1 reads version 1 of key 1 and version 0 of key 0. The three updates of key 0
expire that read from the window. The last read closes a cycle through the first update. -/
def expired : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, change 0 1 0, ⟨1, ⟨[.read 1 1, .read 0 0]⟩⟩,
    change 2 0 0, change 2 0 1, change 2 0 2, read 2 (1, 0)]

#guard agrees 2 expired
#guard agrees 3 expired
#guard (checker 2).verdictAfter expired.dropLast
#guard !(checker 2).verdictAfter expired
#guard !(checker 3).verdictAfter expired
#guard match (checker 2).run expired.dropLast with
  | none => false
  | some σ => decide ((0, 0) ∉ σ.live ∧ (0, 1) ∉ σ.live ∧ ((1, 0), .sess 2) ∈ σ.paths)

/-! ### Common continuations for the retained ports -/

/-- Key 0 has two versions. Key 1 has its first version. -/
def start : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, change 0 0 0]

/-- The two states have equal slots and differ at the specified path entry.
The same probe rejects the first input and accepts the second. -/
def separates (q : Optimal.SER.Src) (l r w : List (Arrival ℕ ℕ)) : Bool :=
  match (checker 2).run l, (checker 2).run r with
  | some σ, some τ =>
    decide (σ.slots = τ.slots ∧ ((0, 0), q) ∈ σ.paths ∧ ((0, 0), q) ∉ τ.paths) &&
    agrees 2 (l ++ w) && agrees 2 (r ++ w) &&
    !(checker 2).verdictAfter (l ++ w) && (checker 2).verdictAfter (r ++ w)
  | _, _ => false

#guard separates (.sess 1) (start ++ [read 1 (0, 1)]) start [read 1 (0, 0)]
#guard separates (.ver (1, 1))
  (start ++ [read 1 (0, 1), change 1 1 0]) (start ++ [change 1 1 0, read 1 (0, 1)])
  [read 2 (1, 1), read 2 (0, 0)]
#guard separates (.rg (1, 0))
  (start ++ [read 1 (0, 1), read 1 (1, 0)]) (start ++ [read 1 (1, 0), read 1 (0, 1)])
  [update 2 1 0 0 1, read 2 (0, 0)]

/-- The two values of key 0 occur in the opposite order from `start`. -/
def reversed : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 1 0]⟩⟩, ⟨0, ⟨[.read 0 1, .write 0 0]⟩⟩]

#guard match (checker 2).run start, (checker 2).run reversed with
  | some σ, some τ => decide (σ.live = τ.live ∧ σ.slots ≠ τ.slots)
  | _, _ => false
#guard [start, reversed].all fun l => agrees 2 (l ++ [read 2 (0, 1), read 2 (0, 0)])
#guard !(checker 2).verdictAfter (start ++ [read 2 (0, 1), read 2 (0, 0)])
#guard (checker 2).verdictAfter (reversed ++ [read 2 (0, 1), read 2 (0, 0)])

/-! ### The code for three versions and three sessions -/

/-- Session 1 sees version 2 of key 0, and session 2 has written version 3.
No retained child of key 0 reaches session 0. -/
def threeLags : List (Arrival ℕ ℕ) := expired.dropLast ++ [read 1 (0, 2)]

#guard decide (SI.Within 3 2 4 3 threeLags)
#guard match encode 3 2 4 3 ((checker 3).run threeLags) with
  | none => false
  | some (cells, minima) =>
    cells (0, 0) == some 3 && cells (0, 1) == some 2 && cells (0, 2) == some 1 &&
      minima (.inl 0, 0) == none && minima (.inl 1, 0) == some 1 &&
      minima (.inl 2, 0) == some 0

/-! ### Repeated reads after versions leave the windows -/

/-- Session 1 reads the newest version of key 0 in `n` transactions. -/
def repeated (n : ℕ) : List (Arrival ℕ ℕ) :=
  expired.dropLast ++ List.replicate n (read 1 (0, 3))

/-- Decide the input class by checking each read against its window. The presence of a
version in the window supplies the earlier writer. -/
def within (d K V S : ℕ) (l : List (Arrival ℕ ℕ)) : Decidable (SI.Within d K V S l) :=
  decidable_of_iff ((ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    Optimal.NamesBelow S K V l ∧ ∀ q ∈ l.inits, ∀ a ∈ q.getLast?,
      (∀ k ∈ a.txn.writeKeys, k ∈ a.txn.extReads.map Prod.fst ∨
        ∀ b ∈ q.dropLast, ¬ b.txn.Writes k) ∧
      ∀ x ∈ a.txn.extReads, x.2 ∈ (Staleness.versions q.dropLast x.1).take d) (by
    rw [← List.forall_prefix_concat_iff (P := fun (p : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) =>
      (∀ k ∈ a.txn.writeKeys, k ∈ a.txn.extReads.map Prod.fst ∨ ∀ b ∈ p, ¬ b.txn.Writes k) ∧
      ∀ x ∈ a.txn.extReads, x.2 ∈ (Staleness.versions p x.1).take d)]
    constructor
    · rintro ⟨hd, hc, hn, h⟩
      have hf : Staleness.Fresh d l := fun p a hp => (h p a hp).2
      exact ⟨⟨⟨hf.writerFirst hd hc, fun p a hp => (h p a hp).1⟩, hf⟩, hn⟩
    · rintro ⟨⟨⟨hw, hb⟩, hf⟩, hn⟩
      exact ⟨hw.1, hw.2.1, hn, fun p a hp => ⟨hb p a hp, hf p a hp⟩⟩)

/-- Check acceptance and both bounds of `Window.state_size` after each arrival. -/
def withinSize (d K S : ℕ) (l : List (Arrival ℕ ℕ)) : Bool := Id.run do
  let mut state := (checker d).init
  for a in l do
    state := (checker d).step state a
    match state with
    | none => return false
    | some σ =>
      unless σ.slots.card ≤ K * d ∧ σ.paths.card ≤ K * (d - 1) * (S + (K * d + K)) do
        return false
  return true

#guard (repeated 300).length = 306
#guard @decide _ (within 2 2 4 3 (repeated 300))
#guard withinSize 2 2 3 (repeated 300)
#guard (checker 2).verdictAfter (repeated 300)
#guard decide ((checker 2).run (repeated 0) ≠ (checker 2).run (repeated 1))
#guard decide ((checker 2).run (repeated 1) = (checker 2).run (repeated 200))

/-! ### The expansion and the paths between writers -/

/-- For each prefix, check the promise on the expansion and compare the verdicts. -/
def expandedAgrees (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p => decide (updateStale d (expand p)) &&
    (SI.Front.checker ℕ ℕ d).verdictAfter (expand p) == (checker d).verdictAfter p

#guard decide (SI.Within 2 2 2 3 (expand writeSkew))
#guard !(SI.Front.checker ℕ ℕ 2).verdictAfter (expand writeSkew)
#guard [writeSkew, cycle, expired, Examples.lostUpdate.arrivals].all (expandedAgrees 2)
#guard expandedAgrees 0 [⟨0, ⟨[.write 0 0]⟩⟩, ⟨1, ⟨[]⟩⟩]
#guard expandedAgrees 1 [⟨0, ⟨[.write 0 0]⟩⟩, change 1 0 0, read 2 (0, 1)]

open SI.Front (Choices roundProbe rounds fullBits jointBits sourceRank)

/-- The update of key 0 reads the parent of the update of key 1. -/
def linked : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩,
   ⟨1, ⟨[.read 0 0, .read 1 0, .write 0 1]⟩⟩, change 2 1 0]

#guard expandedAgrees 2 linked
#guard sourceRank (d := 2) (K := 2) linked 1 (1, 0) <
  sourceRank (d := 2) (K := 2) linked 1 (0, 0)
#guard sourceRank (d := 2) (K := 2) (expand linked) 1 (1, 0) =
  sourceRank (d := 2) (K := 2) (expand linked) 1 (0, 0)
#guard match (checker 2).run linked with
  | none => false
  | some σ => decide (((0, 0), Optimal.SER.Src.sess 2) ∈ σ.paths)

/-- In the first update round each writer in the second group reads the key with
the same index in the first group. In the next round each reads the other key. -/
def choices : Choices 3 2 := fun t i j => decide ((t.val = 0) ↔ i = j)

/-- The two reads test one choice of the round. Their session is outside the prefix. -/
def probeChoice (t i j : Fin 2) : Bool :=
  let l := rounds choices 3 ++ roundProbe (d := 3) t i j
  decide (updateStale 3 l) && ((checker 3).verdictAfter l != choices t i j)

#guard decide (SI.Within 3 4 3 4 (rounds choices 3))
#guard (checker 3).verdictAfter (rounds choices 3)
#guard (List.finRange 2).all fun t => (List.finRange 2).all fun i =>
  (List.finRange 2).all fun j => probeChoice t i j
#guard fullBits 3 3 3 4 = 114
#guard jointBits 3 3 4 = 9

/-! ### Choices of times, blocks, groups and letters -/

open SI.Front (timeSchedule blockSchedule)

/-- Check both verdicts of a path test against reference search for SER. -/
def pathTest (d : ℕ) (l r w : List (Arrival ℕ ℕ)) : Bool :=
  Reference.search .ser (ofTrace l) && Reference.search .ser (ofTrace r) &&
    agrees d (l ++ w) && agrees d (r ++ w) &&
    (checker d).verdictAfter (l ++ w) && !(checker d).verdictAfter (r ++ w)

#guard pathTest 2
  (Optimal.LowerBound.Rounds.chain (K := 1) (d := 2) (fun _ => Equiv.refl _) 2)
  (Optimal.LowerBound.Rounds.chain (K := 1) (d := 2) (fun _ => Equiv.swap 0 1) 2)
  (Optimal.LowerBound.Rounds.orderProbe 0 (0 : Fin 1) (0 : Fin 2) 1)
#guard pathTest 2 (timeSchedule (d := 2) (m := 1) (fun _ _ => 0)).trace
  (timeSchedule (d := 2) (m := 1) (fun _ _ => 1)).trace [read 1 (1,1),read 1 (0,0)]
#guard pathTest 2 (blockSchedule (d := 2) (B := 1) (m := 1) (fun _ _ _ _ => false)).trace
  (blockSchedule (d := 2) (B := 1) (m := 1) (fun _ _ _ _ => true)).trace
  [read 2 (1,1),read 2 (0,0)]
#guard pathTest 2 (groupSchedule (B := 1) (m := 1) (S := 1) 2 (fun _ _ => 0)).trace
  (groupSchedule (B := 1) (m := 1) (S := 1) 2 (fun _ _ => 1)).trace
  [change 1 1 0,read 1 (0,0)]

/-- One letter before zero and the other letter after zero. -/
def letters (x y : Fin 2) : List (Arrival ℕ ℕ) :=
  SI.Front.Rows.trace (SI.Front.Rows.both (K := 1) (q := 1) (a := 1)
    (fun _ => x) Finset.univ (fun _ => y))

#guard pathTest 3 (letters 0 1) (letters 1 0) [read 1 (0,1),read 1 (0,0)]

/-! ### Two values per key -/

/-- Test both state equations and the SER verdict at each prefix. -/
def pairAgrees (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p =>
    let σ : Option State := (checker 2).run p
    let τ : Option (SI.Front.Core ℕ ℕ) := (SI.Front.checker ℕ ℕ 2).run (expand p)
    let ρ : Option (SI.Front.Core ℕ ℕ) := Pair.pairChecker.run p
    decide (updateStale 2 p) &&
      (Pair.pairChecker.verdictAfter p == Reference.search .ser (ofTrace p)) &&
      decide (ρ = σ.map Pair.pack) && decide (τ = σ.map Pair.toFront)

#guard (Pair.tails 2 0 2).card = 7
#guard decide (∀ p ∈ Pair.tails 2 0 2, Reference.search .ser (ofTrace p) ∧ pairAgrees p)
#guard [linked,writeSkew,cycle,expired,Examples.lostUpdate.arrivals].all pairAgrees
#guard !Pair.pairChecker.verdictAfter writeSkew
#guard Pair.pairChecker.verdictAfter (repeated 300)
#guard decide (Pair.pairChecker.run (repeated 1) = Pair.pairChecker.run (repeated 200))

/-- The values at key zero differ only at bit twelve. A later key uses bit zero. -/
def twoPairs := Pair.duo 0 7 4103 ++ Pair.duo 1 1 0

#guard pairAgrees (twoPairs ++ [read 0 (0,7)])
#guard pairAgrees (twoPairs ++ [read 0 (0,4103)])
#guard !Pair.pairChecker.verdictAfter (twoPairs ++ [read 0 (0,7)])
#guard Pair.pairChecker.verdictAfter (twoPairs ++ [read 0 (0,4103)])
#guard match (checker 2).run twoPairs with
  | none => false
  | some σ =>
    Pair.entry σ 0 0 == some 4103 && Pair.entry σ 0 1 == some 7 &&
    Pair.entry σ 1 2 == none && (Pair.pack σ).window 0 == [12,1] &&
    (Pair.pack σ).window 1 == [0,0] &&
    decide (.version 0 1 ∈ Pair.labels σ (.ver (0,7))) &&
    decide (.readers 1 ∈ Pair.labels σ (.rg (1,0))) &&
    decide ((.last 0,0) ∈ Pair.links σ ∧ (.readers 1,0) ∈ Pair.links σ)

/-! ### The choice of checker and the cost of keeping names -/

/-- Check the promise and compare the selected SER checker with search at every prefix. -/
def rangeAgrees (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  checkPrefixes rangeChecker d l

#guard [2,3].all fun d =>
  [linked,writeSkew,expired].all (rangeAgrees d) &&
    (rangeChecker d).verdictAfter linked && !(rangeChecker d).verdictAfter writeSkew &&
    !(rangeChecker d).verdictAfter expired
#guard rangeAgrees 2 (twoPairs ++ [read 0 (0,4103)])
#guard rangeAgrees 2 (twoPairs ++ [read 0 (0,7)])
#guard rangeAgrees 3 (letters 0 1 ++ [read 1 (0,1),read 1 (0,0)])
#guard rangeAgrees 3 (letters 1 0 ++ [read 1 (0,1),read 1 (0,0)])

/-- Session zero writes one value of key zero. Use each value below 16 once. -/
def singleRows := (List.range 16).map fun v => SI.Front.Rows.trace [fun _ : Fin 1 => v]

#guard singleRows.all fun l => decide (SI.Within 2 1 16 1 l) && rangeAgrees 2 l
#guard (singleRows.map (checker 2).run).toFinset.card = 16
#guard (singleRows.map Pair.pairChecker.run).toFinset.card = 1
#guard (singleRows.map (rangeChecker 2).run).toFinset.card = 1
#guard (singleRows.map (rangeChecker 3).run).toFinset.card = 16
#guard SI.Front.Pair.pairBits 1 65536 1 = 15

example : Pair.pairChecker.UsesBits (SI.Within 2 1 65536 1) 15 ∧
    ¬ (checker 2).UsesBits (SI.Within 2 1 65536 1) 15 := by
  refine ⟨(Pair.usesBits 1 65536 1).mono_bits (by decide),fun h => ?_⟩
  exact (show 2^15 < 65536^1 by decide).not_ge (front_values_card (by decide) le_rfl h)

/-! ### The SER checker at all depths -/

/-- Two sessions read their own writes. Session zero also replaces its first value. -/
def selfReads : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .read 0 0, .write 0 1]⟩⟩, ⟨1, ⟨[.write 1 1, .read 1 1]⟩⟩]

#guard checkPrefixes allDepthChecker 0 selfReads
#guard checkPrefixes allDepthChecker 1 (selfReads ++ [read 1 (0,1), change 1 0 1, read 0 (0,2)])
#guard [2,3].all fun d =>
  [linked,writeSkew,expired].all (checkPrefixes allDepthChecker d) &&
    (allDepthChecker d).verdictAfter linked && !(allDepthChecker d).verdictAfter writeSkew
#guard checkPrefixes allDepthChecker 3 (letters 0 1 ++ [read 1 (0,1),read 1 (0,0)])
#guard checkPrefixes allDepthChecker 3 (letters 1 0 ++ [read 1 (0,1),read 1 (0,0)])

/-- For each of two keys, omit the write or write one of three values in its own session. -/
def optionalWrites : List (List (Arrival ℕ ℕ)) :=
  let choices (k : ℕ) : List (List (Arrival ℕ ℕ)) :=
    [] :: (List.range 3).map fun v => [⟨k, ⟨[.write k v]⟩⟩]
  (choices 0).flatMap fun l => (choices 1).map fun r => l ++ r

#guard [0,1].all fun d => optionalWrites.all fun l =>
  decide (SI.Within d 2 3 2 l) && checkPrefixes allDepthChecker d l
#guard (optionalWrites.map (checker 0).run).toFinset.card = 1
#guard (optionalWrites.map (checker 1).run).toFinset.card = 16
#guard [0,1].all fun d => (optionalWrites.map (allDepthChecker d).run).toFinset.card == 1

/-! ### Direct counts with all versions in the windows -/

/-- Read any subset of the versions of a key. A write uses a fresh value. If the
key has a version, a write requires a read. -/
def actions (σ : State) (d k : ℕ) : List (List (Op ℕ ℕ)) :=
  let names := List.range d
  let w := names.filter fun v => (k, v) ∈ σ.live
  w.sublists.flatMap fun r =>
    let ops := r.map (Op.read k)
    if !w.isEmpty && r.isEmpty then [ops]
    else ops :: (names.filter fun v => v ∉ w).map fun v => ops ++ [.write k v]

/-- Use all combinations of external read sets, final writes and sessions.
Count the rejection state once if reached. Return `none` if the fuel runs out. -/
def countStates (d K S fuel : ℕ) : Option ℕ := Id.run do
  let c := checker d
  let mut states := #[c.init]
  for i in [:fuel] do
    if states.size == i then return some i
    let some σ := states[i]?.join | continue
    let ts := (List.range K).foldl (fun ts k =>
      ts.flatMap fun t => (actions σ d k).map (t ++ ·)) [[]]
    for s in [:S] do
      for ops in ts do
        let y := c.step (some σ) ⟨s, ⟨ops⟩⟩
        if !states.contains y then states := states.push y
  return none

#guard countStates 2 1 4 35 = some 34
#guard countStates 3 1 2 54 = some 53
#guard countStates 2 2 2 311 = some 310

end IsolationMonitoring.OptimalSERWindow
