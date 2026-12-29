module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyPush
public import IsolationMonitoring.Monitoring.Optimal.EraseReads
public import IsolationMonitoring.Monitoring.Prefix

/-!
# Correctness of the checker for CC

For a writer-first extension, `step_spec` assumes that the old history satisfies CC and that
the old graph satisfies `Inv`. The theorem `run_spec` gives `Inv` after each successful
writer-first run. The theorem `monitors_writerFirst` gives the verdict on writer-first inputs.
Removing external reads without a writer preserves the state and the abstract history.
Thus `monitors` gives correctness on all inputs without a late writer, and `inv_run` gives
`Inv` on successful runs there. The theorem `causal_sat_ra_not_cc` gives a writer-first input
that satisfies RA and violates CC.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History Relation Staleness
open Txn (writes mem_writes)

variable {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {g g' : Graph}

/-- Let `l ++ [a]` be writer-first. Assume `Inv (ofTrace l) g` and `ofTrace l ⊨ .cc`. Failure
means that the extension violates CC. On success it satisfies CC and the new graph gives
`Inv` for the new history. -/
theorem step_spec (hw : Admissible.writerFirst (l ++ [a])) (h : Inv (ofTrace l) g)
    (hs : ofTrace l ⊨ .cc) :
    (g.step a = none → ¬ ofTrace (l ++ [a]) ⊨ .cc) ∧
      ∀ g', g.step a = some g' → ofTrace (l ++ [a]) ⊨ .cc ∧ Inv (ofTrace (l ++ [a])) g' := by
  obtain ⟨hw₀, hd, _, hr⟩ := Admissible.writerFirst_concat_iff.mp hw
  rw [ofTrace_concat] at hd
  have ha : GoodArrival (ofTrace l) a.sid a.txn := ⟨hd, hw₀.readsResolved, hr⟩
  have hv : ∀ x ∈ a.txn.extReads, ∃ u, Writer (ofTrace l) x u :=
    fun x hx => Option.isSome_iff_exists.mp (hr x hx)
  have he : (a.txn.extReads.filter fun x => decide (x ∈ g.vers)) = a.txn.extReads :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true ((h.vers x).mpr (hv x hx))
  obtain ⟨hn, hy⟩ := infer_spec h.rep (h.parents a.sid a.txn) _ hv h.rep
    ((sat_iff_acyclic (le_refl _)).mp hs) (fun _ _ => id)
  simp only [Graph.step, he, ofTrace_concat, sat_iff_acyclic (le_refl _)]
  refine ⟨fun he hc => hn (Option.map_eq_none_iff.mp he) ((acyclic_push_iff ha).mp hc), ?_⟩
  intro g' hg'
  obtain ⟨r, hq, rfl⟩ := Option.map_eq_some_iff.mp hg'
  obtain ⟨hac, hrep⟩ := hy r hq
  exact ⟨(acyclic_push_iff ha).mpr hac, h.push ha hrep⟩

theorem inv_nil : Inv ∅ Graph.empty := by
  have hw : ∀ k v, (∅ : History ℕ ℕ).writer? k v = none :=
    fun _ _ => writer?_eq_none_iff.mpr fun t ht => absurd ht (notMem_empty t)
  constructor
  · simp [Graph.empty, Writer, hw]
  · simp [Graph.empty, Rep, Writer, hw, Order.lookup]
  · simp [Graph.empty, Front, Graph.sess, row, Order.lookup]
  · simp [Graph.empty, Front, Graph.past, row, Order.lookup]

theorem sat_nil : (∅ : History ℕ ℕ) ⊨ .cc := by
  refine (sat_iff_acyclic (le_refl _)).mpr (acyclic_iff.mpr fun u hu => ?_)
  obtain ⟨_, he, _⟩ := TransGen.head'_iff.mp hu
  exact notMem_empty u (mem_of_saturation he).1

/-- Each writer-first input gives the graph of its history or a violation of CC. -/
theorem run_spec (hw : Admissible.writerFirst l) :
    (checker.run l = none → ¬ ofTrace l ⊨ .cc) ∧
      ∀ g, checker.run l = some g → ofTrace l ⊨ .cc ∧ Inv (ofTrace l) g := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => (Option.some_ne_none Graph.empty h).elim, fun g h => ?_⟩
    obtain rfl : Graph.empty = g := Option.some.inj h
    exact ⟨sat_nil, inv_nil⟩
  | append_singleton l a ih =>
    obtain ⟨hn, hy⟩ := ih (hw.of_prefix (List.prefix_append l [a]))
    cases h : checker.run l with
    | none =>
      rw [run_concat_of_none h]
      exact ⟨fun _ => Pending.not_sat_append (hn h) hw.differentiated, fun _ he => by cases he⟩
    | some g =>
      rw [run_concat_of_some h]
      exact step_spec hw (hy g h).2 (hy g h).1

/-- The checker is correct for CC on all writer-first inputs. -/
theorem monitors_writerFirst : checker.Monitors .cc Admissible.writerFirst := by
  intro l hl
  rw [verdictAfter_eq_true_iff]
  refine ⟨fun ⟨g, h⟩ => ((run_spec hl).2 g h).1, fun hs => ?_⟩
  cases h : checker.run l with
  | none => exact ((run_spec hl).1 h hs).elim
  | some g => exact ⟨g, rfl⟩

theorem vers_step (he : g.step a = some g') : g'.vers = g.vers ∪ writes a.txn := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp he
  rfl

/-- After a successful run, the versions are the last writes of the arrivals. -/
theorem vers_run (he : checker.run l = some g) (x : Version) :
    x ∈ g.vers ↔ ∃ a ∈ l, a.txn.lastWrite x.1 = some x.2 := by
  induction l using List.reverseRecOn generalizing g with
  | nil =>
    obtain rfl : Graph.empty = g := Option.some.inj he
    simp [Graph.empty]
  | append_singleton l a ih =>
    cases h : checker.run l with
    | none => rw [run_concat_of_none h] at he; cases he
    | some g =>
      rw [run_concat_of_some h] at he
      rw [vers_step he, Finset.mem_union, ih h, mem_writes]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]

theorem step_eraseReads {keep : ℕ → ℕ → Bool} (hk : ∀ x ∈ g.vers, keep x.1 x.2 = true)
    (a : Arrival ℕ ℕ) : g.step ⟨a.sid, a.txn.eraseReads keep⟩ = g.step a := by
  have he : ((a.txn.eraseReads keep).extReads.filter fun x => decide (x ∈ g.vers)) =
      a.txn.extReads.filter fun x => decide (x ∈ g.vers) := by
    rw [Txn.extReads_eraseReads, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases hx : x ∈ g.vers
    · simp [hx, hk x hx]
    · simp [hx]
  have hw : writes (a.txn.eraseReads keep) = writes a.txn := by
    ext x
    simp [mem_writes]
  simp only [Graph.step, he, hw]

/-- Removing external reads preserves the state if `keep` accepts each pair `(k, v)` that
occurs as the last write of an arrival. -/
theorem run_eraseReads {keep : ℕ → ℕ → Bool}
    (hk : ∀ b ∈ l, ∀ k v, b.txn.lastWrite k = some v → keep k v = true) :
    checker.run (eraseReads keep l) = checker.run l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have ih' := ih fun b hb => hk b (List.mem_append_left _ hb)
    rw [eraseReads_append]
    change checker.run (eraseReads keep l ++ [⟨a.sid, a.txn.eraseReads keep⟩]) = _
    cases h : checker.run l with
    | none => rw [run_concat_of_none (ih'.trans h), run_concat_of_none h]
    | some g =>
      rw [run_concat_of_some (ih'.trans h), run_concat_of_some h]
      refine step_eraseReads (fun x hx => ?_) a
      obtain ⟨b, hb, hbx⟩ := (vers_run h x).mp hx
      exact hk b (List.mem_append_left _ hb) _ _ hbx

/-- External reads without a writer do not change the state. -/
theorem run_eraseUnresolved (l : List (Arrival ℕ ℕ)) :
    checker.run (eraseUnresolved l) = checker.run l :=
  run_eraseReads fun b hb _ _ h => writer?_ofTrace_isSome_iff.mpr ⟨b, hb, h⟩

/-- The checker is correct for CC on all inputs without a late writer. -/
theorem monitors : checker.Monitors .cc Admissible.noLateWriter := by
  intro l hl
  have h := monitors_writerFirst (eraseUnresolved l) hl.writerFirst_eraseUnresolved
  rw [sat_ofTrace_eraseUnresolved] at h
  rw [← h, OnlineChecker.verdictAfter, OnlineChecker.verdictAfter, run_eraseUnresolved]

/-- On an input without a late writer, each successful run gives the graph of its history. -/
theorem inv_run (hl : Admissible.noLateWriter l) (he : checker.run l = some g) :
    Inv (ofTrace l) g := by
  rw [← run_eraseUnresolved] at he
  obtain ⟨hv, hr, hs, hp⟩ := ((run_spec hl.writerFirst_eraseUnresolved).2 g he).2
  have hto := toAbs_ofTrace_eraseUnresolved l
  unfold eraseUnresolved at hv hr hs hp hto
  simp only [Rep, satRel, Front, Session, Past, From, Writer, writer?_ofTrace_eraseReads, hto,
    mem_ofTrace_eraseReads] at hv hr hs hp
  exact ⟨hv, hr, hs, hp⟩

variable {H : History ℕ ℕ} {x y : Version} {s : ℕ}

theorem Inv.le_mem (h : Inv H g) (he : g.le x y = true) : x ∈ g.vers ∧ y ∈ g.vers := by
  obtain ⟨u, v, hu, hv, _⟩ := (h.rep x y).mp he
  exact ⟨(h.vers x).mpr ⟨u, hu⟩, (h.vers y).mpr ⟨v, hv⟩⟩

theorem Inv.past_mem (h : Inv H g) (he : y ∈ g.past x) : x ∈ g.vers ∧ y ∈ g.vers := by
  obtain ⟨_, ⟨u, hu, _⟩, _, hy⟩ := (h.past x y).mp he
  exact ⟨(h.vers x).mpr ⟨u, hu⟩, (h.le_mem hy).1⟩

theorem Inv.sess_mem (h : Inv H g) (he : x ∈ g.sess s) : x ∈ g.vers := by
  obtain ⟨_, _, _, hx⟩ := (h.sess s x).mp he
  exact (h.le_mem hx).1

theorem Inv.sess_used (h : Inv (ofTrace l) g) (he : x ∈ g.sess s) :
    ∃ a ∈ l, a.sid = s := by
  obtain ⟨_, ⟨_, _, p, ⟨hp, hs⟩, _⟩, _⟩ := (h.sess s x).mp he
  obtain ⟨a, ha, e, _⟩ := exists_arrival_of_mem_ofTrace hp
  exact ⟨a, ha, e.trans hs⟩

/-- A read of key 1 puts a newer version of key 0 in the causal past of session 2. -/
def causal : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨0, ⟨[.write 0 2]⟩⟩, ⟨1, ⟨[.read 0 2, .write 1 1]⟩⟩,
    ⟨2, ⟨[.read 1 1]⟩⟩, ⟨2, ⟨[.read 0 1]⟩⟩]

/-- This writer-first input with two keys satisfies RA and violates CC. The checker rejects it. -/
theorem causal_sat_ra_not_cc : Admissible.writerFirst causal ∧ ofTrace causal ⊨ .ra ∧
    ¬ ofTrace causal ⊨ .cc ∧ checker.verdictAfter causal = false := by
  have hw : Admissible.writerFirst causal := by decide +kernel
  have hr : ofTrace causal ⊨ .ra :=
    (Reference.saturation_decides (I := .ra) (by decide) _ trivial).mp (by decide +kernel)
  have hc : ¬ ofTrace causal ⊨ .cc := by
    rw [← Reference.saturation_decides (I := .cc) le_rfl _ trivial]
    decide +kernel
  exact ⟨hw, hr, hc, Bool.eq_false_iff.mpr (mt (monitors _ hw.noLateWriter).mp hc)⟩

end IsolationMonitoring.Optimal.CC.ManyKeys
