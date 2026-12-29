module

public import IsolationMonitoring.Checker.Online
public import Mathlib.Data.Finset.Union

/-!
# An online checker for CC with any number of keys

After a successful run on an input without a late writer, `Graph` records paths in CC
saturation between writers, including paths of length zero. Each version has a key and a
value. For each session and version, the graph stores a causal frontier. It represents the
frontier by the downward closure of the causal past for each key separately.

`Graph.step` combines the frontiers of the session and the sources of its external reads.
For each read with a writer, `infer` tests for a cycle. On success, it adds paths from writers
of the same key in this union to the writer of the read. Then `Graph.push` adds the writes
and updates the frontiers. The checker has one state for all violations.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

/-- A key and the value of a last write. -/
abbrev Version := ℕ × ℕ

/-- The order of the writers of the versions. One writer can write more than one key. -/
abbrev Order := Version → Version → Bool

/-- The data after a successful run on an input without a late writer. -/
@[ext] structure Graph where
  /-- The versions that have a writer. -/
  vers : Finset Version
  /-- Paths in CC saturation between writers, including paths of length zero. -/
  le : Order
  /-- The causal frontier of each session. -/
  sess : ℕ → Finset Version
  /-- The causal frontier of each writer, including its writes. -/
  past : Version → Finset Version

/-- The state before the first arrival. -/
def Graph.empty : Graph := ⟨∅, fun _ _ => false, fun _ => ∅, fun _ => ∅⟩

/-- Each key that the transaction writes gives one version. -/
def writes (T : Txn ℕ ℕ) : Finset Version :=
  (T.writeKeys.dedup.filterMap fun k => (T.lastWrite k).map fun v => (k, v)).toFinset

@[simp] theorem mem_writes {T : Txn ℕ ℕ} {x : Version} :
    x ∈ writes T ↔ T.lastWrite x.1 = some x.2 := by
  obtain ⟨k, v⟩ := x
  simp only [writes, List.mem_toFinset, List.mem_filterMap, List.mem_dedup,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨k, Txn.writes_of_lastWrite h, v, h, rfl, rfl⟩

/-- The union of the frontiers before the transaction writes. -/
def Graph.parents (g : Graph) (s : ℕ) (rs : List Version) : Finset Version :=
  g.sess s ∪ rs.toFinset.biUnion g.past

/-- Test whether the writer of the read reaches a different writer of the same key in `P`. -/
def conflict (r : Order) (P : Finset Version) (x : Version) : Bool :=
  decide (∃ y ∈ P, y.1 = x.1 ∧ y ≠ x ∧ r x y = true)

/-- For a writer order and a read of version `x`, add paths through the inferred edges.
These edges lead from writers of the same key in `P` to the writer of `x`. -/
def extend (r : Order) (P : Finset Version) (x : Version) : Order :=
  fun a b => r a b || (decide (∃ y ∈ P, y.1 = x.1 ∧ r a y = true) && r x b)

/-- Add the inferred edges for the reads. All reads use the same union of frontiers. -/
def infer (P : Finset Version) (r : Order) : List Version → Option Order
  | [] => some r
  | x :: xs => if conflict r P x then none else infer P (extend r P x) xs

/-- The new writer follows each writer in `P`. It writes all the versions of `W`. -/
def addWriter (r : Order) (P W : Finset Version) : Order :=
  fun a b => r a b ||
    decide (b ∈ W ∧ (a ∈ W ∨ ∃ y ∈ P, r a y = true))

/-- The downward closure of `P` for each key in the order `r` on `V`. -/
def close (V : Finset Version) (r : Order) (P : Finset Version) : Finset Version :=
  V.filter fun x => ∃ y ∈ P, y.1 = x.1 ∧ r x y = true

/-- Add the new versions and update all frontiers in the new order. -/
def Graph.push (g : Graph) (s : ℕ) (P W : Finset Version) (r : Order) : Graph :=
  let V := g.vers ∪ W
  let r' := addWriter r P W
  ⟨V, r', fun t => close V r' (if t = s then P ∪ W else g.sess t),
    fun x => close V r' (if x ∈ W then P ∪ W else g.past x)⟩

/-- Process one arrival. Ignore each external read with no matching version in `g.vers`. -/
def Graph.step (g : Graph) (a : Arrival ℕ ℕ) : Option Graph :=
  let rs := a.txn.extReads.filter fun x => decide (x ∈ g.vers)
  let P := g.parents a.sid rs
  (infer P g.le rs).map (g.push a.sid P (writes a.txn))

/-- The online checker for CC. The state `none` records a violation. -/
def checker : OnlineChecker ℕ ℕ where
  State := Option Graph
  init := some Graph.empty
  step o a := o.bind fun g => g.step a
  verdict o := o.isSome

variable {l : List (Arrival ℕ ℕ)} {g : Graph}

theorem run_concat_of_some (h : checker.run l = some g) (a : Arrival ℕ ℕ) :
    checker.run (l ++ [a]) = g.step a := by
  rw [OnlineChecker.run_concat, h]
  rfl

theorem run_concat_of_none (h : checker.run l = none) (a : Arrival ℕ ℕ) :
    checker.run (l ++ [a]) = none := by
  rw [OnlineChecker.run_concat, h]
  rfl

theorem verdictAfter_eq_true_iff :
    checker.verdictAfter l = true ↔ ∃ g, checker.run l = some g :=
  Option.isSome_iff_exists

end IsolationMonitoring.Optimal.CC.ManyKeys
