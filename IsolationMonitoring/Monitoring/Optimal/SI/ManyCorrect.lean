module

public import IsolationMonitoring.Monitoring.Optimal.EraseReads
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyArrival

/-!
# Correctness of the SI checker with many keys

`Model.add` proves the update of the finite relation. `run_spec` gives the graph
tests and the state invariant on writer-first inputs. `run_eraseUnresolved` shows
that the removal of reads without a writer preserves the state.
`monitors` and `monitors_noBlindOverwrite` give the verdict for each promise.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Admissible Relation

variable {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {c : Core}

/-- Each entry of the two finite sets describes the new history. -/
theorem Model.add (m : Model (ofTrace l) c) (h : writerFirst (l ++ [a]))
    (hf : ¬ c.fork (c.event a) = true) : Model (ofTrace (l ++ [a])) (c.add (c.event a)) where
  known x := by
    rw [writer?_ofTrace_concat_isSome_iff]
    exact Finset.mem_union.trans (or_congr (m.known x) mem_lastWrites)
  paths x q := by
    rw [(m.change h hf).link_iff (fun _ => m.child h) (fun _ => m.source h)
      (fun hc => nextId_notMem _ _ hc.mem) (fun hs => nextId_notMem _ _ hs.mem)]
    simp only [Core.add, Finset.mem_filter, Finset.mem_union, Finset.mem_product, m.paths,
      m.rows, m.columns]
    exact and_comm

/-- From a state that satisfies the graph conditions, the step accepts exactly when
the new history satisfies both conditions. -/
theorem Model.accepted_iff (m : Model (ofTrace l) c) (h : writerFirst (l ++ [a]))
    (hf : (ofTrace l).toAbs.NoFork) (ha : Acyclic (ofTrace l).toAbs.siGraph) :
    (¬ (c.fork (c.event a) || c.cycle (c.event a)) = true) ↔
      (ofTrace (l ++ [a])).toAbs.NoFork ∧ Acyclic (ofTrace (l ++ [a])).toAbs.siGraph := by
  rw [Bool.or_eq_true, not_or, m.fork_iff h hf]
  refine and_congr_right fun hn => ?_
  rw [(m.change h hn).acyclic_iff ha, m.cycle]

/-- The two graph conditions restrict to a subhistory. -/
theorem graph_prefix {H H' : AbsHistory TxnId ℕ} (h : H ≤ H')
    (hs : H'.NoFork ∧ Acyclic H'.siGraph) : H.NoFork ∧ Acyclic H.siGraph := by
  refine ⟨fun k w u v hu hv => hs.1 k w u v (hu.mono h) (hv.mono h),
    Acyclic.mono ?_ hs.2⟩
  rintro u v (he | ⟨r, he, k, w, hr, hc, hv⟩)
  · exact .inl (AbsHistory.rel_mono h _ _ he)
  · exact .inr ⟨r, AbsHistory.rel_mono h _ _ he, k, w, (h.2.2 r).subset hr, hc.mono h, hv⟩

theorem model_empty : Model ∅ Core.empty where
  known x := by
    rw [Option.isSome_iff_exists]
    exact ⟨fun h => (by cases h), fun ⟨u, hw⟩ => absurd (mem_of_writer? hw) (notMem_empty u)⟩
  paths _ _ := ⟨fun h => (by cases h), fun ⟨u, _, hu, _⟩ => absurd hu.mem (notMem_empty u)⟩

theorem graph_empty :
    (∅ : History ℕ ℕ).toAbs.NoFork ∧ Acyclic (∅ : History ℕ ℕ).toAbs.siGraph := by
  refine ⟨fun _ _ u _ hu _ => absurd (mem_of_toAbs_writes hu.2) (notMem_empty u),
    acyclic_iff.mpr fun u h => ?_⟩
  obtain ⟨v, he | ⟨w, he, -⟩, -⟩ := TransGen.head'_iff.mp h
  · exact notMem_empty u (mem_of_rel he).1
  · exact notMem_empty u (mem_of_rel he).1

/-- On writer-first inputs, rejection implies a fork or a cycle. Acceptance implies
both graph conditions and the state invariant. -/
theorem run_spec (hl : writerFirst l) :
    (siChecker.run l = none → ¬ ((ofTrace l).toAbs.NoFork ∧ Acyclic (ofTrace l).toAbs.siGraph)) ∧
    ∀ c, siChecker.run l = some c →
      ((ofTrace l).toAbs.NoFork ∧ Acyclic (ofTrace l).toAbs.siGraph) ∧ Model (ofTrace l) c := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => absurd h (Option.some_ne_none Core.empty), fun c h => ?_⟩
    obtain rfl : Core.empty = c := Option.some.inj h
    exact ⟨graph_empty, model_empty⟩
  | append_singleton l a ih =>
    obtain ⟨hn, hs⟩ := ih (hl.of_prefix (List.prefix_append _ _))
    rw [OnlineChecker.run_concat]
    cases hr : siChecker.run l with
    | none =>
      have hle := toAbs_mono (ofTrace_le_of_prefix (List.prefix_append l [a])) hl.1
      exact ⟨fun _ hg => hn hr (graph_prefix hle hg), fun _ h => by cases h⟩
    | some c =>
      obtain ⟨⟨hf, ha⟩, m⟩ := hs c hr
      have ok := m.accepted_iff hl hf ha
      change (c.step a = none → _) ∧ ∀ d, c.step a = some d → _
      simp only [Core.step]
      split
      · rename_i hb
        exact ⟨fun _ hg => ok.mpr hg hb, fun _ h => by cases h⟩
      · rename_i hb
        refine ⟨fun h => (by cases h), fun d hd => ?_⟩
        obtain rfl := Option.some.inj hd
        exact ⟨ok.mp hb, m.add hl (fun h => hb (Bool.or_eq_true _ _ |>.mpr (.inl h)))⟩

/-- On each input that ends in a state `some c`, the known versions are all last writes. -/
theorem known_run (hr : siChecker.run l = some c) (x : Version) :
    x ∈ c.known ↔ ((ofTrace l).writer? x.1 x.2).isSome := by
  induction l using List.reverseRecOn generalizing c with
  | nil =>
    obtain rfl : Core.empty = c := Option.some.inj hr
    exact model_empty.known x
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat] at hr
    cases hp : siChecker.run l with
    | none => rw [hp] at hr; cases hr
    | some d =>
      rw [hp] at hr
      change d.step a = some c at hr
      simp only [Core.step] at hr
      split at hr
      · cases hr
      obtain rfl := Option.some.inj hr
      rw [writer?_ofTrace_concat_isSome_iff]
      exact Finset.mem_union.trans (or_congr (ih hp) mem_lastWrites)

theorem event_eraseReads {keep : ℕ → ℕ → Bool}
    (hk : ∀ x ∈ c.known, keep x.1 x.2 = true) (a : Arrival ℕ ℕ) :
    c.event ⟨a.sid, a.txn.eraseReads keep⟩ = c.event a := by
  have er : (a.txn.eraseReads keep).extReads.toFinset ∩ c.known =
      a.txn.extReads.toFinset ∩ c.known := by
    refine Finset.ext fun x => ?_
    simp only [Finset.mem_inter, List.mem_toFinset, Txn.extReads_eraseReads, List.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hk x h.2⟩, h.2⟩⟩
  simp only [Core.event, er, lastWrites, Txn.Writes, Txn.writeKeys_eraseReads,
    Txn.lastWrite_eraseReads]

/-- Erasure preserves the state if each version with a writer passes the filter. -/
theorem run_eraseReads {keep : ℕ → ℕ → Bool}
    (hk : ∀ k v, ((ofTrace l).writer? k v).isSome → keep k v = true) :
    siChecker.run (eraseReads keep l) = siChecker.run l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have key (k v) (hw : ((ofTrace l).writer? k v).isSome) : keep k v = true :=
      hk k v (writer?_ofTrace_concat_isSome_iff.mpr (.inl hw))
    rw [eraseReads_append]
    change siChecker.run (eraseReads keep l ++ [⟨a.sid, a.txn.eraseReads keep⟩]) = _
    rw [OnlineChecker.run_concat, OnlineChecker.run_concat, ih key]
    cases hr : siChecker.run l with
    | none => rfl
    | some c =>
      change c.step ⟨a.sid, a.txn.eraseReads keep⟩ = c.step a
      rw [Core.step, Core.step, event_eraseReads (fun x hx => key _ _ ((known_run hr x).mp hx))]

/-- The removal of external reads without a writer preserves the state. -/
theorem run_eraseUnresolved (l : List (Arrival ℕ ℕ)) :
    siChecker.run (eraseUnresolved l) = siChecker.run l := run_eraseReads fun _ _ h => h

/-- On inputs without late writers, the checker tests for a fork and a cycle. -/
theorem verdict_iff_graph (h : noLateWriter l) :
    siChecker.verdictAfter l = true ↔
      (ofTrace l).toAbs.NoFork ∧ Acyclic (ofTrace l).toAbs.siGraph := by
  obtain ⟨hn, hs⟩ := run_spec h.writerFirst_eraseUnresolved
  rw [run_eraseUnresolved, toAbs_ofTrace_eraseUnresolved] at hn hs
  change (siChecker.run l : Option Core).isSome = true ↔ _
  cases hr : siChecker.run l with
  | none => exact ⟨fun h => (by cases h), fun hg => absurd hg (hn hr)⟩
  | some c => exact ⟨fun _ => (hs c hr).1, fun _ => rfl⟩

/-- The checker monitors SI on `resolvedUpdate`, including reads without writers. -/
theorem monitors : siChecker.Monitors .si resolvedUpdate :=
  fun _ h => (verdict_iff_graph h.noLateWriter).trans h.sat_si_iff.symm

/-- The checker monitors SI on the writer-first set `noBlindOverwrite`. -/
theorem monitors_noBlindOverwrite : siChecker.Monitors .si noBlindOverwrite :=
  monitors.mono fun _ h => h.resolvedUpdate

end IsolationMonitoring.Optimal.SI.Many
