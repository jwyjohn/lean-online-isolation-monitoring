module

public import IsolationMonitoring.Checker.Online
public import Mathlib.Data.Finset.Prod

/-!
# An online checker for CC with any number of keys

After a successful run on an input without a late writer, `Graph` records paths in CC
saturation between writers, including paths of length zero. Each version has a key and a
value. For each session and version, the graph stores a causal frontier. It represents the
frontier by the downward closure of the causal past for each key separately.

`Graph.step` combines the session frontier with the frontiers of external reads that have
writers. For each such read, `infer` tests for a cycle. On success, it adds edges from the
other writers of the same key in the union to the writer of the read. Then `Graph.push` adds
the writes and updates the frontiers. The checker has one state for all violations.

`Order` stores a finite set of version pairs. For each read that passes the cycle test,
`extend` adds a product of two finite sets. The graph stores the versions and two tables of
frontiers. `Graph.le`, `Graph.sess` and `Graph.past` use only the current tables. A lookup
does not call any earlier step. `Graph.ext` gives graph equality from equality of the versions
and the three tables of results.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

/-- A key and the value of a last write. -/
abbrev Version := ℕ × ℕ

/-- The values in row `i` of a finite table of pairs. -/
def row {α : Type} [DecidableEq α] (T : Finset (α × Version)) (i : α) : Finset Version :=
  (T.filter fun p => p.1 = i).image Prod.snd

/-- A row contains a version exactly when the table contains the corresponding pair. -/
theorem mem_row {α : Type} [DecidableEq α] {T : Finset (α × Version)} {i : α} {x : Version} :
    x ∈ row T i ↔ (i, x) ∈ T := by
  simp only [row, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨(i, x), ⟨h, rfl⟩, rfl⟩

/-- Equal rows at every index determine equal tables. -/
theorem eq_of_row_eq {α : Type} [DecidableEq α] {T U : Finset (α × Version)}
    (h : row T = row U) : T = U := by
  apply Finset.ext
  rintro ⟨i, x⟩
  rw [← mem_row, ← mem_row, h]

/-- The finite order of writers on versions. A single writer can give several versions. -/
structure Order where
  /-- Pairs of versions whose writers have a path in CC saturation. -/
  pairs : Finset (Version × Version)
  deriving DecidableEq

/-- Test for a path by membership in the current order table. -/
def Order.lookup (r : Order) (a b : Version) : Bool :=
  decide ((a, b) ∈ r.pairs)

/-- Read the order table as a Boolean relation. -/
instance Order.instCoeFun : CoeFun Order fun _ => Version → Version → Bool :=
  ⟨Order.lookup⟩

/-- The order test succeeds exactly for pairs in the table. -/
theorem Order.apply_iff {r : Order} {a b : Version} :
    r a b = true ↔ (a, b) ∈ r.pairs := by
  simp [Order.lookup]

/-- Two order tables are equal if each lookup gives the same result. -/
@[ext] theorem Order.ext {r q : Order} (h : ∀ a b, r a b = q a b) : r = q := by
  have he : r.pairs = q.pairs := by
    apply Finset.ext
    rintro ⟨a, b⟩
    rw [← Order.apply_iff, ← Order.apply_iff, h]
  cases r
  cases q
  exact congrArg Order.mk he

/-- All versions that reach some version in `P` in the order `r`. -/
def Order.sources (r : Order) (P : Finset Version) : Finset Version :=
  (r.pairs.filter fun p => p.2 ∈ P).image Prod.fst

/-- A version is a source exactly when it reaches a member of `P`. -/
theorem Order.mem_sources {r : Order} {P : Finset Version} {x : Version} :
    x ∈ r.sources P ↔ ∃ y ∈ P, r x y = true := by
  simp only [sources, Finset.mem_image, Finset.mem_filter, apply_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, hb⟩, rfl⟩
    exact ⟨b, hb, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨(x, y), ⟨h, hy⟩, rfl⟩

/-- The data after a successful run on an input without a late writer. -/
structure Graph where
  /-- The versions that have a writer. -/
  vers : Finset Version
  /-- Paths in CC saturation between writers, including paths of length zero. -/
  le : Order
  /-- Pairs of a session number and a version in its frontier. -/
  sessions : Finset (ℕ × Version)
  /-- Pairs of a version and a version in the frontier of its writer. -/
  pasts : Finset (Version × Version)
  deriving DecidableEq

/-- The causal frontier of session `s`. -/
def Graph.sess (g : Graph) : ℕ → Finset Version := row g.sessions

/-- The causal frontier of the writer of a version, including its writes. -/
def Graph.past (g : Graph) : Version → Finset Version := row g.pasts

/-- The versions, order and two families of frontiers determine the graph. -/
@[ext] theorem Graph.ext {g g' : Graph} (hv : g.vers = g'.vers) (hr : g.le = g'.le)
    (hs : g.sess = g'.sess) (hp : g.past = g'.past) : g = g' := by
  have hs' : g.sessions = g'.sessions := eq_of_row_eq hs
  have hp' : g.pasts = g'.pasts := eq_of_row_eq hp
  cases g
  cases g'
  exact Graph.mk.injEq .. |>.mpr ⟨hv, hr, hs', hp'⟩

/-- The state before the first arrival. -/
def Graph.empty : Graph := ⟨∅, ⟨∅⟩, ∅, ∅⟩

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
  ⟨r.pairs ∪ r.sources (P.filter fun y => y.1 = x.1) ×ˢ row r.pairs x⟩

/-- A path uses the old order or a new edge into the writer of `x`. -/
theorem extend_apply (r : Order) (P : Finset Version) (x a b : Version) :
    extend r P x a b =
      (r a b || (decide (∃ y ∈ P, y.1 = x.1 ∧ r a y = true) && r x b)) := by
  rw [Bool.eq_iff_iff, Order.apply_iff]
  simp only [extend, Finset.mem_union, Finset.mem_product, Order.mem_sources, Finset.mem_filter,
    mem_row, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Order.apply_iff, and_assoc]

/-- Add the inferred edges for the reads. All reads use the same union of frontiers. -/
def infer (P : Finset Version) (r : Order) : List Version → Option Order
  | [] => some r
  | x :: xs => if conflict r P x then none else infer P (extend r P x) xs

/-- The new writer follows each writer in `P`. It writes all the versions of `W`. -/
def addWriter (r : Order) (P W : Finset Version) : Order :=
  ⟨r.pairs ∪ (W ∪ r.sources P) ×ˢ W⟩

/-- Each new pair ends in `W`. Its source belongs to `W` or reaches a member of `P`. -/
theorem addWriter_apply (r : Order) (P W : Finset Version) (a b : Version) :
    addWriter r P W a b =
      (r a b || decide (b ∈ W ∧ (a ∈ W ∨ ∃ y ∈ P, r a y = true))) := by
  rw [Bool.eq_iff_iff, Order.apply_iff]
  simp only [addWriter, Finset.mem_union, Finset.mem_product, Order.mem_sources,
    Bool.or_eq_true, decide_eq_true_eq, Order.apply_iff]
  exact or_congr Iff.rfl and_comm

/-- The downward closure of `P` for each key in the order `r` on `V`. -/
def close (V : Finset Version) (r : Order) (P : Finset Version) : Finset Version :=
  V.filter fun x => ∃ y ∈ P, y.1 = x.1 ∧ r x y = true

/-- Replace the rows in `I` by `F`, then close each row in the new order. Rows outside `I`
that were empty stay empty. The table stores only pairs in the resulting frontiers. -/
def updateRows {α : Type} [DecidableEq α] (T : Finset (α × Version)) (I : Finset α)
    (F V : Finset Version) (r : Order) : Finset (α × Version) :=
  (I ∪ T.image Prod.fst).biUnion fun i =>
    {i} ×ˢ close V r (if i ∈ I then F else row T i)

/-- Looking up a row after the update gives the closure of its new or retained frontier. -/
theorem row_updateRows {α : Type} [DecidableEq α] (T : Finset (α × Version)) (I : Finset α)
    (F V : Finset Version) (r : Order) (i : α) :
    row (updateRows T I F V r) i = close V r (if i ∈ I then F else row T i) := by
  ext x
  rw [mem_row, updateRows, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, _, hx⟩
    obtain ⟨hij, hx⟩ := Finset.mem_product.mp hx
    obtain rfl : i = j := Finset.mem_singleton.mp hij
    exact hx
  · intro hx
    refine ⟨i, Finset.mem_union.mpr ?_, Finset.mk_mem_product (Finset.mem_singleton_self i) hx⟩
    by_cases hi : i ∈ I
    · exact Or.inl hi
    rw [ite_eq_right hi] at hx
    obtain ⟨_, y, hy, _⟩ := Finset.mem_filter.mp hx
    exact Or.inr (Finset.mem_image.mpr ⟨(i, y), mem_row.mp hy, rfl⟩)

/-- Add the new versions and update all frontiers in the new order. -/
def Graph.push (g : Graph) (s : ℕ) (P W : Finset Version) (r : Order) : Graph :=
  let V := g.vers ∪ W
  let r' := addWriter r P W
  let F := P ∪ W
  ⟨V, r', updateRows g.sessions {s} F V r', updateRows g.pasts W F V r'⟩

/-- The arriving session takes the frontier of the parents and the new versions.
The other sessions retain their frontiers with closure in the new order. -/
theorem Graph.sess_push (g : Graph) (s : ℕ) (P W : Finset Version) (r : Order) (t : ℕ) :
    (g.push s P W r).sess t =
      close (g.vers ∪ W) (addWriter r P W) (if t = s then P ∪ W else g.sess t) := by
  simp only [push, sess, row_updateRows, Finset.mem_singleton]

/-- New versions take the frontier of the parents and the new versions.
The other versions retain their frontiers with closure in the new order. -/
theorem Graph.past_push (g : Graph) (s : ℕ) (P W : Finset Version) (r : Order) (x : Version) :
    (g.push s P W r).past x =
      close (g.vers ∪ W) (addWriter r P W) (if x ∈ W then P ∪ W else g.past x) := by
  simp only [push, past, row_updateRows]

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
