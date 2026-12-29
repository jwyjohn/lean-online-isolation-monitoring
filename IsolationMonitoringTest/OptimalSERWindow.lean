module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for SER with no blind overwrite and bounded arrival staleness

`agrees` checks the promise and compares the SER verdict with reference search on every
prefix. The cases include write skew, a fork, a cycle of three updates and a path through
expired versions. Write skew separates the SER window checker from the SI front checker.
The code test checks the window values and the minimum lags for three sessions.
`separates` checks the probes of session, writer and reader group entries.
Two other inputs have the same retained versions in opposite orders.

`repeated` extends the input with a read in each transaction. `within` uses the staleness
test to check for earlier writers. `withinSize` tests the two table sizes after each arrival.
The repeated reads give the same state as one read.
-/

namespace IsolationMonitoring.OptimalSERWindow

open History Admissible Optimal.SER.Window
open Optimal.SER (writeSkew)
open Probes (read update)

/-- Test the promise and the reference verdict at each prefix. -/
def agrees (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p => decide (updateStale d p) &&
    (checker d).verdictAfter p == Reference.search .ser (ofTrace p)

/-- Session `s` replaces version `v` of key `k` with version `v + 1`. -/
def change (s k v : ℕ) : Arrival ℕ ℕ := ⟨s, ⟨[.read k v, .write k (v + 1)]⟩⟩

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

end IsolationMonitoring.OptimalSERWindow
