module

public import IsolationMonitoring.Monitoring.GoodArrival
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyModel

/-!
# The effect of an arrival on the SI graph

For writer-first inputs, `Model.child`, `Model.beforeRead` and `Model.source` describe
the new rows and columns. `Model.fork_iff` gives the fork test.
`Model.change` identifies the new edges of the graph.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Admissible Staleness Incremental

variable {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {c : Core} {x : Version}
  {u v : TxnId} {q : Port}

theorem good (h : writerFirst (l ++ [a])) : GoodArrival (ofTrace l) a.sid a.txn := by
  obtain ⟨hd, hr⟩ := push_of_prefixResolved h.prefixResolved
  exact ⟨hd, hr, (writerFirst_concat_iff.mp h).2.2.2⟩

theorem writer (h : writerFirst (l ++ [a])) :
    (ofTrace (l ++ [a])).writer? x.1 x.2 = some u ↔
      (ofTrace l).writer? x.1 x.2 = some u ∨ u = newId l a ∧ x ∈ (c.event a).writes := by
  rw [writer?_eq_some_iff h.1, writer?_eq_some_iff
    (h.of_prefix (List.prefix_append l [a])).1, ofTrace_concat, History.add]
  change _ ↔ _ ∨ u = newId l a ∧ x ∈ lastWrites a.txn
  rw [mem_lastWrites, mem_push, newId]
  by_cases he : u = (ofTrace l).nextId a.sid
  · subst u
    simp [nextId_notMem, txn_push_nextId]
  · simp [he, txn_push_of_ne he]

theorem parents :
    Sources (ofTrace l) (c.event a).parents u ↔ u ∈ ofTrace l ∧ u.sid = a.sid ∨
      ∃ t ∈ (c.event a).reads, (ofTrace l).writer? t.1 t.2 = some u := by
  constructor
  · rintro ⟨p, hp, hu⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact .inl hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact .inr ⟨t, ht, hu⟩
  · rintro (hs | ⟨t, ht, hw⟩)
    · exact ⟨.session a.sid, Finset.mem_insert.mpr (.inl rfl), hs⟩
    · exact ⟨.writer t, Finset.mem_insert.mpr (.inr (Finset.mem_image_of_mem _ ht)), hw⟩

theorem parent_incoming {H : History ℕ ℕ} {e : Event} (hp : Sources H e.parents u) :
    Sources H e.incoming u := by
  obtain ⟨p, h, hu⟩ := hp
  exact ⟨p, Finset.mem_union.mpr (.inl h), hu⟩

namespace Model

variable (m : Model (ofTrace l) c) (h : writerFirst (l ++ [a]))
include m h

theorem reads : x ∈ (c.event a).reads ↔ x ∈ a.txn.extReads := by
  simp only [Core.event, Finset.mem_inter, List.mem_toFinset, m.known]
  exact and_iff_left_of_imp ((good h).reads x)

theorem updates : x ∈ (c.event a).updates ↔ x ∈ a.txn.extReads ∧ a.txn.Writes x.1 :=
  Finset.mem_filter.trans (and_congr_left' (m.reads h))

/-- Each child is old or is the new transaction. -/
theorem child :
    Child (ofTrace (l ++ [a])) x u ↔
      Child (ofTrace l) x u ∨ u = newId l a ∧ x ∈ (c.event a).updates := by
  by_cases he : u = newId l a
  · subst u
    rw [or_iff_right (fun hc => nextId_notMem _ _ hc.mem), and_iff_right rfl, m.updates h]
    rw [Child, newId, txn_ofTrace_split]
  · rw [or_iff_left (fun ht => he ht.1), Child, ofTrace_concat, History.add,
      txn_push_of_ne he, Child]

theorem hasChild :
    (∃ u, Child (ofTrace (l ++ [a])) x u) ↔ x ∈ c.closed ∪ (c.event a).updates := by
  simp only [m.child h, exists_or, exists_eq_left, Finset.mem_union, m.closed]

/-- An update of a version with a nonempty row gives a fork. -/
theorem fork_iff (hf : (ofTrace l).toAbs.NoFork) :
    (ofTrace (l ++ [a])).toAbs.NoFork ↔ ¬ c.fork (c.event a) = true := by
  rw [noFork_iff h.readsResolved, Core.fork, decide_eq_true_eq]
  constructor
  · rintro hn ⟨t, ht, hc⟩
    obtain ⟨v, hv⟩ := m.closed.mp hc
    exact ne_nextId_of_mem hv.mem (hn t v (newId l a) ((m.child h).mpr (.inl hv))
      ((m.child h).mpr (.inr ⟨rfl, ht⟩)))
  · intro hn t u v hu hv
    rcases (m.child h).mp hu with hu | ⟨rfl, ht⟩ <;>
      rcases (m.child h).mp hv with hv | ⟨rfl, ht'⟩
    · exact (noFork_iff (good h).resolved).mp hf t u v hu hv
    · exact absurd ⟨t, ht', m.closed.mpr ⟨u, hu⟩⟩ hn
    · exact absurd ⟨t, ht, m.closed.mpr ⟨v, hv⟩⟩ hn
    · rfl

theorem parent :
    Parent (ofTrace l) a.sid (newReads (ofTrace l) a.txn) u ↔
      Sources (ofTrace l) (c.event a).parents u := by
  rw [parents, Parent]
  refine or_congr_right ?_
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨t, ht, hp⟩ := List.mem_filterMap.mp hp
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨t, (m.reads h).mpr ht, hw⟩
  · rintro ⟨t, ht, hw⟩
    exact List.mem_map.mpr ⟨(t.1, u), List.mem_filterMap.mpr
      ⟨t, (m.reads h).mp ht, by simp [resolve, hw]⟩, rfl⟩

theorem rel :
    (ofTrace (l ++ [a])).toAbs.rel u v ↔ (ofTrace l).toAbs.rel u v ∨
      Sources (ofTrace l) (c.event a).parents u ∧ v = newId l a := by
  rw [ofTrace_concat, History.add, rel_push (good h), m.parent h, newId]

/-- Each parent of the arrival becomes a predecessor of a reader for each external read. -/
theorem beforeRead :
    BeforeRead (ofTrace (l ++ [a])) x u ↔ BeforeRead (ofTrace l) x u ∨
      Sources (ofTrace l) (c.event a).parents u ∧ x ∈ (c.event a).reads := by
  constructor
  · rintro ⟨r, he, hr⟩
    rcases (m.rel h).mp he with he | ⟨hp, rfl⟩
    · rw [txn_of_le (ofTrace_le_of_prefix (List.prefix_append l [a]))
        (mem_of_rel he).2] at hr
      exact .inl ⟨r, he, hr⟩
    · rw [newId, txn_ofTrace_split] at hr
      exact .inr ⟨hp, (m.reads h).mpr hr⟩
  · rintro (⟨r, he, hr⟩ | ⟨hp, hr⟩)
    · refine ⟨r, (m.rel h).mpr (.inl he), ?_⟩
      rwa [txn_of_le (ofTrace_le_of_prefix (List.prefix_append l [a])) (mem_of_rel he).2]
    · refine ⟨newId l a, (m.rel h).mpr (.inr ⟨hp, rfl⟩), ?_⟩
      rw [newId, txn_ofTrace_split]
      exact (m.reads h).mp hr

/-- A parent joins each group for a version that the arrival reads and leaves open. -/
theorem source :
    Source (ofTrace (l ++ [a])) q u ↔
      q.keep (c.closed ∪ (c.event a).updates) = true ∧
        (Source (ofTrace l) q u ∨
          Sources (ofTrace l) (c.event a).parents u ∧ q ∈ (c.event a).reads.image .group ∨
          u = newId l a ∧ q ∈ (c.event a).joins) := by
  cases q with
  | session s =>
    simp only [Source, ofTrace_concat, History.add, mem_push, Port.keep, Event.joins,
      Finset.mem_insert, Finset.mem_union, Finset.mem_image, reduceCtorEq, Port.session.injEq,
      exists_false, and_false, false_or, or_false, true_and, newId]
    by_cases he : u = (ofTrace l).nextId a.sid
    · subst u
      simp [Core.event, nextId, eq_comm]
    · simp [he]
  | writer x =>
    rw [Source, writer (c := c) h, Source]
    simp [Port.keep, Event.joins, Finset.mem_image]
  | group x =>
    rw [Source, m.hasChild h, writer (c := c) h, m.beforeRead h, Source, ← m.closed]
    simp only [Port.keep, decide_eq_true_eq, Finset.mem_union, Event.joins, Finset.mem_insert,
      Finset.mem_image, reduceCtorEq, Port.group.injEq, and_false, exists_false, false_or,
      exists_eq_right]
    tauto

omit h in
theorem incoming (hf : ¬ c.fork (c.event a) = true) :
    Sources (ofTrace l) (c.event a).incoming u ↔ Sources (ofTrace l) (c.event a).parents u ∨
      ∃ t ∈ (c.event a).updates, BeforeRead (ofTrace l) t u := by
  rw [Core.fork, decide_eq_true_eq] at hf
  constructor
  · rintro ⟨q, hq, hu⟩
    rcases Finset.mem_union.mp hq with hp | hg
    · exact .inl ⟨q, hp, hu⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    rcases hu.2 with hw | hr
    · exact .inl (parents.mpr (.inr ⟨t, (Finset.mem_filter.mp ht).1, hw⟩))
    · exact .inr ⟨t, ht, hr⟩
  · rintro (hp | ⟨t, ht, hr⟩)
    · exact parent_incoming hp
    · exact ⟨.group t, Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ ht)),
        fun hc => hf ⟨t, ht, m.closed.mpr hc⟩, .inr hr⟩

/-- The new edges between old transactions go from parents to children of versions read.
All other new edges end at the new transaction. -/
theorem change (hf : ¬ c.fork (c.event a) = true) :
    Change (ofTrace l).toAbs.siGraph (ofTrace (l ++ [a])).toAbs.siGraph
      (Sources (ofTrace l) (c.event a).parents) (Children (ofTrace l) (c.event a).reads)
      (Sources (ofTrace l) (c.event a).incoming) (newId l a) := by
  refine ⟨?_, fun _ => parent_incoming, ?_, ?_, ?_⟩
  · intro u v
    rw [graph_iff h.readsResolved, graph_iff (good h).resolved, m.rel h, m.incoming hf]
    constructor
    · rintro ((he | ⟨hp, rfl⟩) | ⟨t, hr, hc⟩)
      · exact .inl (.inl he)
      · exact .inr (.inr ⟨.inl hp, rfl⟩)
      rcases (m.beforeRead h).mp hr with hr | ⟨hp, ht⟩ <;>
        rcases (m.child h).mp hc with hc | ⟨rfl, hw⟩
      · exact .inl (.inr ⟨t, hr, hc⟩)
      · exact .inr (.inr ⟨.inr ⟨t, hw, hr⟩, rfl⟩)
      · exact .inr (.inl ⟨hp, t, ht, hc⟩)
      · exact .inr (.inr ⟨.inl hp, rfl⟩)
    · rintro ((he | ⟨t, hr, hc⟩) | ⟨hp, t, ht, hc⟩ | ⟨hp | ⟨t, ht, hr⟩, rfl⟩)
      · exact .inl (.inl he)
      · exact .inr ⟨t, (m.beforeRead h).mpr (.inl hr), (m.child h).mpr (.inl hc)⟩
      · exact .inr ⟨t, (m.beforeRead h).mpr (.inr ⟨hp, ht⟩), (m.child h).mpr (.inl hc)⟩
      · exact .inl (.inr ⟨hp, rfl⟩)
      · exact .inr ⟨t, (m.beforeRead h).mpr (.inl hr), (m.child h).mpr (.inr ⟨rfl, ht⟩)⟩
  · rintro y (he | ⟨z, he, -⟩)
    · exact not_rel_nextId h y he
    · exact not_rel_nextId h z he
  · intro u he
    rcases (graph_iff (good h).resolved).mp he with he | ⟨_, _, hc⟩
    · exact nextId_notMem _ _ (mem_of_rel he).2
    · exact nextId_notMem _ _ hc.mem
  · rintro ⟨_, _, hc⟩
    exact nextId_notMem _ _ hc.mem

end Model

end IsolationMonitoring.Optimal.SI.Many
