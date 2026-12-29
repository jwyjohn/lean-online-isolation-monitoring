module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyCorrect
public import IsolationMonitoring.Monitoring.Probes

/-!
# Read probes for Snapshot Isolation with many keys

`Accepted` gives the state of an accepted input in `resolvedUpdate`. The model uses
the history after removal of reads without writers. `Agree` relates two such inputs
that give the same verdict for each common admissible continuation.

`Agree.session` tests a session column with one read. `Agree.writer` tests a writer
column with two reads in a new session. `Agree.closed` detects each version with a child.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Admissible Relation OnlineChecker
open Probes (read)

/-- An accepted input in `resolvedUpdate` and its state. -/
structure Accepted (l : List (Arrival ℕ ℕ)) (c : Core) : Prop where
  adm : resolvedUpdate l
  run : siChecker.run l = some c

/-- Two accepted inputs that no common continuation in `resolvedUpdate` distinguishes. -/
structure Agree (l r : List (Arrival ℕ ℕ)) (c d : Core) : Prop where
  left : Accepted l c
  right : Accepted r d
  same : ¬ Distinguishable .si resolvedUpdate l r

variable {l r : List (Arrival ℕ ℕ)} {c d : Core} {x t : Version} {q : Port} {s : ℕ}

namespace Core

theorem mem_closed (hp : (t, q) ∈ c.paths) : t ∈ c.closed :=
  Finset.mem_image.mpr ⟨(t, q), hp, rfl⟩

theorem mem_rows (qs : Finset Port) :
    t ∈ c.rows qs ↔ ∃ p ∈ qs, (t, p) ∈ c.paths := by
  constructor
  · intro ht
    obtain ⟨⟨u, p⟩, h, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p, (Finset.mem_filter.mp h).2, (Finset.mem_filter.mp h).1⟩
  · rintro ⟨p, hp, h⟩
    exact Finset.mem_image.mpr ⟨(t, p), Finset.mem_filter.mpr ⟨h, hp⟩, rfl⟩

theorem rows_parents (e : Event) :
    t ∈ c.rows e.parents ↔ (t, .session e.sid) ∈ c.paths ∨
      ∃ x ∈ e.reads, (t, .writer x) ∈ c.paths := by
  rw [mem_rows]
  constructor
  · rintro ⟨p, hp, ht⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact .inl ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact .inr ⟨x, hx, ht⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact ⟨_, Finset.mem_insert_self _ _, h⟩
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), h⟩

theorem rows_incoming (e : Event) :
    t ∈ c.rows e.incoming ↔ t ∈ c.rows e.parents ∨
      ∃ x ∈ e.updates, (t, .group x) ∈ c.paths := by
  rw [mem_rows, mem_rows]
  constructor
  · rintro ⟨p, hp, ht⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · exact .inl ⟨p, hp, ht⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact .inr ⟨x, hx, ht⟩
  · rintro (⟨p, hp, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨_, Finset.mem_union_left _ hp, h⟩
    exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx), h⟩

/-- A row reaches the session of the arrival if the arrival creates the row or
the row reaches a source of an edge into the arrival. -/
theorem session_add (e : Event) :
    (t, .session e.sid) ∈ (c.add e).paths ↔ t ∈ e.updates ∨ t ∈ c.rows e.incoming := by
  have hj : Port.session e.sid ∈ e.joins := Finset.mem_insert_self _ _
  simp only [add, Finset.mem_filter, Port.keep, and_true, Finset.mem_union,
    Finset.mem_product, hj]
  constructor
  · rintro ((ht | ⟨ht, -⟩) | ht)
    · exact .inr ((rows_incoming e).mpr (.inl ((rows_parents e).mpr (.inl ht))))
    · exact .inr ((rows_incoming e).mpr (.inl ht))
    exact ht
  exact Or.inr

theorem reads_read (c : Core) (s : ℕ) (x : Version) :
    t ∈ (c.event (read s x)).reads ↔ t = x ∧ t ∈ c.known := by
  rw [event, Finset.mem_inter, List.mem_toFinset]
  exact and_congr_left' List.mem_singleton

theorem updates_read (c : Core) (s : ℕ) (x t : Version) :
    t ∉ (c.event (read s x)).updates :=
  fun h => List.not_mem_nil (Finset.mem_filter.mp h).2

end Core

namespace Accepted

theorem model (h : Accepted l c) : Model (ofTrace (eraseUnresolved l)) c :=
  ((run_spec h.adm.1.writerFirst_eraseUnresolved).2 c
    ((run_eraseUnresolved l).trans h.run)).2

theorem closed_known (h : Accepted l c) (ht : t ∈ c.closed) : t ∈ c.known := by
  obtain ⟨u, hu⟩ := h.model.closed.mp ht
  exact (h.model.known t).mpr
    (h.adm.1.writerFirst_eraseUnresolved.readsResolved u (mem_ids.mpr hu.mem) t hu.1)

theorem writer_known (h : Accepted l c) (hp : (t, .writer x) ∈ c.paths) : x ∈ c.known := by
  obtain ⟨_, u, _, hu, -⟩ := (h.model.paths _ _).mp hp
  exact (h.model.known x).mpr (Option.isSome_iff_exists.mpr ⟨u, hu⟩)

theorem self_false (h : Accepted l c) (x : Version) : (x, .writer x) ∉ c.paths := by
  intro hp
  obtain ⟨_, u, ht, hu, he⟩ := (h.model.paths _ _).mp hp
  have ha := ((run_spec h.adm.1.writerFirst_eraseUnresolved).2 c
    ((run_eraseUnresolved l).trans h.run)).1.2
  exact ha.irrefl u (TransGen.head' (.inl (ht.abs hu).rel) he)

theorem closed_iff (h : Accepted l c) :
    t ∈ c.closed ↔ ∃ s, (t, .session s) ∈ c.paths := by
  refine ⟨fun ht => ?_, fun ⟨_, hp⟩ => Core.mem_closed hp⟩
  obtain ⟨u, hu⟩ := h.model.closed.mp ht
  exact ⟨u.sid, (h.model.paths _ _).mpr ⟨u, u, hu, ⟨hu.mem, rfl⟩, .refl⟩⟩

theorem unused_session (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s) (t : Version) :
    (t, .session s) ∉ c.paths := by
  intro hp
  obtain ⟨_, u, _, hu, -⟩ := (h.model.paths _ _).mp hp
  have hm : u ∈ ofTrace l := mem_ofTrace_eraseReads.mp hu.mem
  obtain ⟨b, hb, he, -⟩ := exists_arrival_of_mem_ofTrace hm
  exact hs b hb (he.trans hu.2)

theorem run_concat (h : Accepted l c) (a : Arrival ℕ ℕ) :
    siChecker.run (l ++ [a]) = c.step a := by
  rw [OnlineChecker.run_concat, h.run]
  rfl

theorem adm_read (h : Accepted l c) (s : ℕ) (x : Version) :
    resolvedUpdate (l ++ [read s x]) :=
  resolvedUpdate_concat_iff.mpr ⟨h.adm, h.adm.1.concat_of_not_writes rfl
    (fun _ => List.not_mem_nil), fun _ hk => absurd hk List.not_mem_nil⟩

/-- A read of one version rejects exactly when its child reaches the session.
The edge from the writer of the version cannot complete a cycle. -/
theorem cycle_read (h : Accepted l c) (s : ℕ) (x : Version) :
    c.cycle (c.event (read s x)) = true ↔ (x, .session s) ∈ c.paths := by
  rw [Core.cycle, decide_eq_true_eq]
  simp only [Core.reads_read, Core.rows_parents]
  constructor
  · rintro ⟨_, ⟨rfl, -⟩, hp | ⟨_, ⟨rfl, -⟩, hp⟩⟩
    · exact hp
    exact absurd hp (h.self_false _)
  intro hp
  exact ⟨x, ⟨rfl, h.closed_known (Core.mem_closed hp)⟩, .inl hp⟩

theorem run_read (h : Accepted l c) (s : ℕ) (x : Version) :
    siChecker.run (l ++ [read s x]) =
      if (x, .session s) ∈ c.paths then none else some (c.add (c.event (read s x))) := by
  rw [h.run_concat]
  simp only [Core.step, Bool.or_eq_true, Core.fork, decide_eq_true_eq, Core.updates_read,
    false_and, exists_false, false_or, h.cycle_read]
  split <;> rfl

theorem sat_read_iff (h : Accepted l c) (s : ℕ) (x : Version) :
    ofTrace (l ++ [read s x]) ⊨ .si ↔ (x, .session s) ∉ c.paths := by
  rw [← monitors _ (h.adm_read s x)]
  change (siChecker.run _ : Option Core).isSome = true ↔ _
  rw [h.run_read]
  split <;> simp [*]

theorem read_unused (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s) (x : Version) :
    Accepted (l ++ [read s x]) (c.add (c.event (read s x))) :=
  ⟨h.adm_read s x, by rw [h.run_read, ite_eq_right (h.unused_session hs x)]⟩

/-- A read in an unused session copies its writer column to the session column. -/
theorem read_session (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s) (x t : Version) :
    (t, .session s) ∈ (c.add (c.event (read s x))).paths ↔ (t, .writer x) ∈ c.paths := by
  have he : (c.event (read s x)).sid = s := rfl
  refine (Core.session_add (c.event (read s x))).trans ?_
  simp only [Core.rows_incoming, Core.rows_parents, he, h.unused_session hs,
    Core.reads_read, Core.updates_read, false_and, exists_false, or_false, false_or]
  refine ⟨?_, fun hp => ⟨x, ⟨rfl, h.writer_known hp⟩, hp⟩⟩
  rintro ⟨_, ⟨rfl, -⟩, hp⟩
  exact hp

end Accepted

namespace Agree

theorem symm (h : Agree l r c d) : Agree r l d c :=
  ⟨h.right, h.left, fun hd => h.same (distinguishable_symm hd)⟩

theorem concat (h : Agree l r c d) {a : Arrival ℕ ℕ} {c' d' : Core}
    (hl : Accepted (l ++ [a]) c') (hr : Accepted (r ++ [a]) d') :
    Agree (l ++ [a]) (r ++ [a]) c' d' :=
  ⟨hl, hr, fun hd => h.same (distinguishable_of_append hd)⟩

/-- One read tests a session column on both inputs in `resolvedUpdate`. -/
theorem session (h : Agree l r c d) (t : Version) (s : ℕ) :
    (t, .session s) ∈ c.paths ↔ (t, .session s) ∈ d.paths := by
  have he : ofTrace (l ++ [read s t]) ⊨ .si ↔ ofTrace (r ++ [read s t]) ⊨ .si :=
    by_contra fun hn => h.same ⟨[read s t], h.left.adm_read s t, h.right.adm_read s t, hn⟩
  rw [h.left.sat_read_iff, h.right.sat_read_iff] at he
  exact not_iff_not.mp he

/-- Two reads in a new session test a writer column on both inputs in `resolvedUpdate`. -/
theorem writer (h : Agree l r c d) (t x : Version) :
    (t, .writer x) ∈ c.paths ↔ (t, .writer x) ∈ d.paths := by
  obtain ⟨s, hs⟩ := exists_unused_session (l ++ r)
  have hl : ∀ b ∈ l, b.sid ≠ s := fun b hb => hs b (List.mem_append_left _ hb)
  have hr : ∀ b ∈ r, b.sid ≠ s := fun b hb => hs b (List.mem_append_right _ hb)
  have h' := h.concat (h.left.read_unused hl x) (h.right.read_unused hr x)
  rw [← h.left.read_session hl x t, ← h.right.read_session hr x t]
  exact h'.session t s

/-- The session columns identify each version with a child. -/
theorem closed (h : Agree l r c d) (x : Version) : x ∈ c.closed ↔ x ∈ d.closed := by
  rw [h.left.closed_iff, h.right.closed_iff]
  exact exists_congr (h.session x)

end Agree

end IsolationMonitoring.Optimal.SI.Many
