module

public import IsolationMonitoring.Foundations.Extension
public import IsolationMonitoring.Monitoring.Optimal.SER.Checker
public import IsolationMonitoring.Monitoring.Optimal.SER.GraphForm

/-!
# The ports of the dependency graph

`Target` and `Source` give the transactions at each port. `Model` relates the state
to the history. It specifies each entry of the state, including the empty rows and columns.
On inputs without a late writer, `extension` shows that each new edge touches the new vertex.
`outgoing` and `Model.incoming` give the endpoints of those edges.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open History Admissible Relation
open Rel (Extension Link)

/-- An external read of a version with a writer. -/
def Reader (H : History ℕ ℕ) (x : Version) (u : TxnId) : Prop :=
  (H.writer? x.1 x.2).isSome ∧ x ∈ (H.txn u).extReads

/-- A child has an external read of `x` with a writer and writes the same key. -/
def Target (H : History ℕ ℕ) (x : Version) (u : TxnId) : Prop :=
  Reader H x u ∧ (H.txn u).Writes x.1

/-- A session contains all its transactions. A group contains the writer and readers
of its version until the version gets a child. -/
def Source (H : History ℕ ℕ) : Src → TxnId → Prop
  | .sess s, u => u ∈ H ∧ u.sid = s
  | .ver x, u => H.writer? x.1 x.2 = some u
  | .rg x, u => (¬ ∃ t, Target H x t) ∧ (H.writer? x.1 x.2 = some u ∨ Reader H x u)

/-- The state records the versions, the existence of children, and all paths between ports. -/
structure Model (H : History ℕ ℕ) (c : Core) : Prop where
  known : ∀ x, c.known x = true ↔ (H.writer? x.1 x.2).isSome
  closed : ∀ x, c.closed x = true ↔ ∃ t, Target H x t
  reach : ∀ t q, c.reach t q = true ↔ Link H.toAbs.serGraph (Target H t) (Source H q)

variable {H : History ℕ ℕ} {x : Version} {u v : TxnId} {q : Src} {c : Core}

theorem Reader.mem (h : Reader H x u) : u ∈ H := by
  by_contra hn
  exact absurd h.2 (by simp [txn_of_notMem hn])

theorem Target.mem (h : Target H x u) : u ∈ H := h.1.mem

theorem Model.closed_known (m : Model H c) (hx : c.closed x = true) : c.known x = true := by
  obtain ⟨_, ht⟩ := (m.closed x).mp hx
  exact (m.known x).mpr ht.1.1

theorem Source.mem (h : Source H q u) : u ∈ H := by
  cases q with
  | sess => exact h.1
  | ver => exact mem_of_writer? h
  | rg => exact h.2.elim mem_of_writer? Reader.mem

theorem Reader.wrK (h : Reader H x v) (hw : H.writer? x.1 x.2 = some u) :
    H.toAbs.wrK x.1 u v :=
  mem_toAbs_reads.mpr ⟨x.2, h.2, hw⟩

theorem Target.child (h : Target H x v) (hw : H.writer? x.1 x.2 = some u) :
    H.toAbs.Child x.1 u v := ⟨h.1.wrK hw, h.2⟩

theorem wr_iff : H.toAbs.wr u v ↔
    ∃ x : Version, H.writer? x.1 x.2 = some u ∧ x ∈ (H.txn v).extReads := by
  rw [AbsHistory.wr_iff]
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨w, hr, hw⟩ := mem_toAbs_reads.mp h
    exact ⟨(k, w), hw, hr⟩
  · rintro ⟨⟨k, w⟩, hw, hr⟩
    exact ⟨k, mem_toAbs_reads.mpr ⟨w, hr, hw⟩⟩

theorem anti_iff : H.toAbs.anti u v ↔ ∃ x, Reader H x u ∧ Target H x v ∧ v ≠ u := by
  constructor
  · rintro ⟨k, t, hr, hc, hn⟩
    obtain ⟨w, hu, hw⟩ := mem_toAbs_reads.mp hr
    obtain ⟨z, hv, hz⟩ := mem_toAbs_reads.mp hc.1
    have he := Option.some.inj ((lastWrite_of_writer? hw).symm.trans (lastWrite_of_writer? hz))
    subst z
    have hs := Option.isSome_iff_exists.mpr ⟨t, hw⟩
    exact ⟨(k, w), ⟨hs, hu⟩, ⟨⟨hs, hv⟩, hc.2⟩, hn⟩
  · rintro ⟨x, hr, hc, hn⟩
    obtain ⟨t, hw⟩ := Option.isSome_iff_exists.mp hr.1
    exact ⟨x.1, t, hr.wrK hw, hc.child hw, hn⟩

variable {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ}

/-- The identifier of the new vertex. Only the proofs use this identifier. -/
abbrev fresh (l : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) := (ofTrace l).nextId a.sid

theorem txn_old (hu : u ≠ fresh l a) : (ofTrace (l ++ [a])).txn u = (ofTrace l).txn u := by
  rw [ofTrace_concat, History.add, txn_push_of_ne hu]

theorem txn_new : (ofTrace (l ++ [a])).txn (fresh l a) = a.txn := txn_ofTrace_split l [] a

theorem writer_old (h : noLateWriter (l ++ [a])) (hu : u ≠ fresh l a) :
    (ofTrace (l ++ [a])).writer? x.1 x.2 = some u ↔ (ofTrace l).writer? x.1 x.2 = some u := by
  rw [writer?_eq_some_iff h.1, writer?_eq_some_iff (h.of_prefix (List.prefix_append _ _)).1,
    txn_old hu, ofTrace_concat, History.add, mem_push, or_iff_left hu]

theorem writer_new (h : noLateWriter (l ++ [a])) :
    (ofTrace (l ++ [a])).writer? x.1 x.2 = some (fresh l a) ↔ a.txn.lastWrite x.1 = some x.2 := by
  rw [writer?_eq_some_iff h.1, txn_new, and_iff_right (nextId_mem_ofTrace_split l [] a)]

/-- An external read in the extended input has the same writer before and after the arrival.
This also holds when the read has no writer. -/
theorem writer_read (h : noLateWriter (l ++ [a]))
    (hr : x ∈ ((ofTrace (l ++ [a])).txn u).extReads) :
    (ofTrace (l ++ [a])).writer? x.1 x.2 = (ofTrace l).writer? x.1 x.2 := by
  cases hw : (ofTrace l).writer? x.1 x.2 with
  | some t => exact writer?_of_le (ofTrace_le_of_prefix (List.prefix_append _ _)) h.1 hw
  | none =>
    obtain ⟨-, -, -, hnew, hold⟩ := noLateWriter_concat_iff.mp h
    by_cases hu : u = fresh l a
    · rw [hu, txn_new] at hr
      exact (hnew x hr).resolve_left (by simp [hw])
    rw [txn_old hu] at hr
    have hu' : u ∈ ofTrace l := by
      by_contra hn
      simp [txn_of_notMem hn] at hr
    obtain ⟨b, hb, -, he⟩ := exists_arrival_of_mem_ofTrace hu'
    rw [he] at hr
    rw [writer?_ofTrace_concat h.1, ite_eq_right (hold b hb x hr hw), hw]

theorem reader_old (h : noLateWriter (l ++ [a])) (hu : u ≠ fresh l a) :
    Reader (ofTrace (l ++ [a])) x u ↔ Reader (ofTrace l) x u := by
  unfold Reader
  by_cases hr : x ∈ ((ofTrace (l ++ [a])).txn u).extReads
  · rw [writer_read h hr, txn_old hu]
  rw [txn_old hu] at hr
  rw [txn_old hu]
  simp [hr]

theorem reader_new (h : noLateWriter (l ++ [a])) :
    Reader (ofTrace (l ++ [a])) x (fresh l a) ↔
      ((ofTrace l).writer? x.1 x.2).isSome ∧ x ∈ a.txn.extReads := by
  unfold Reader
  by_cases hr : x ∈ a.txn.extReads
  · rw [writer_read h (by rw [txn_new]; exact hr), txn_new]
  rw [txn_new]
  simp [hr]

theorem target_old (h : noLateWriter (l ++ [a])) (hu : u ≠ fresh l a) :
    Target (ofTrace (l ++ [a])) x u ↔ Target (ofTrace l) x u := by
  rw [Target, reader_old h hu, txn_old hu, Target]

theorem target_new (h : noLateWriter (l ++ [a])) (m : Model (ofTrace l) c) :
    Target (ofTrace (l ++ [a])) x (fresh l a) ↔ c.child a x = true := by
  simp only [Target, reader_new h, txn_new, Core.child, Bool.and_eq_true, decide_eq_true_eq,
    m.known]

theorem wr_new (h : noLateWriter (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.wr u (fresh l a) ↔
    ∃ x ∈ a.txn.extReads, Source (ofTrace l) (.ver x) u := by
  rw [wr_iff]
  constructor
  · rintro ⟨x, hw, hr⟩
    rw [writer_read h hr] at hw
    rw [txn_new] at hr
    exact ⟨x, hr, hw⟩
  · rintro ⟨x, hr, hw⟩
    exact ⟨x, writer?_of_le (ofTrace_le_of_prefix (List.prefix_append _ _)) h.1 hw,
      by rw [txn_new]; exact hr⟩

theorem no_rel_new (h : noLateWriter (l ++ [a])) :
    ¬ (ofTrace (l ++ [a])).toAbs.rel (fresh l a) v := by
  rintro (hs | hw)
  · rw [toAbs_so, ofTrace_concat] at hs
    exact not_so_push_nextId hs
  obtain ⟨x, hw, hr⟩ := wr_iff.mp hw
  rw [writer_read h hr] at hw
  exact nextId_notMem _ _ (mem_of_writer? hw)

/-- Each edge between old vertices is unchanged if the input has no late writer. -/
theorem extension (h : noLateWriter (l ++ [a])) :
    Extension (ofTrace l).toAbs.serGraph (ofTrace (l ++ [a])).toAbs.serGraph (fresh l a) := by
  constructor
  · have hm := toAbs_mono (ofTrace_le_of_prefix (List.prefix_append l [a])) h.1
    rintro u v (hr | ⟨k, t, hr, hc, hn⟩)
    · exact .inl (AbsHistory.rel_mono hm _ _ hr)
    exact .inr ⟨k, t, (hm.2.2 _).subset hr, hc.mono hm, hn⟩
  · rintro u v hu hv ((hs | hw) | ha)
    · rw [toAbs_so, ofTrace_concat] at hs
      exact .inl (.inl (so_of_so_push hv hs))
    · obtain ⟨x, hw, hr⟩ := wr_iff.mp hw
      rw [txn_old hv] at hr
      exact .inl (.inr (wr_iff.mpr ⟨x, (writer_old h hu).mp hw, hr⟩))
    obtain ⟨x, hr, hc, hn⟩ := anti_iff.mp ha
    exact .inr (anti_iff.mpr ⟨x, (reader_old h hu).mp hr, (target_old h hv).mp hc, hn⟩)
  · rintro (hr | ⟨_, _, _, _, hn⟩)
    · exact no_rel_new h hr
    exact hn rfl

/-- With no late writer, the outgoing edges go exactly to the old children of versions
that the external reads of the arrival return. -/
theorem outgoing (h : noLateWriter (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.serGraph (fresh l a) u ↔
    ∃ x ∈ a.txn.extReads, Target (ofTrace l) x u := by
  constructor
  · rintro (hr | ha)
    · exact absurd hr (no_rel_new h)
    obtain ⟨x, hr, hc, hn⟩ := anti_iff.mp ha
    exact ⟨x, ((reader_new h).mp hr).2, (target_old h hn).mp hc⟩
  · rintro ⟨x, hr, hc⟩
    have hn : u ≠ fresh l a := ne_nextId_of_mem hc.mem
    exact .inr (anti_iff.mpr ⟨x, (reader_new h).mpr ⟨hc.1.1, hr⟩, (target_old h hn).mpr hc, hn⟩)

namespace Model

variable (m : Model (ofTrace l) c) (h : noLateWriter (l ++ [a]))
include m h

/-- With no late writer, an acyclic graph after the arrival excludes a fork. -/
theorem not_fork (ha : Acyclic (ofTrace (l ++ [a])).toAbs.serGraph) :
    ¬ c.fork a = true := by
  intro hf
  obtain ⟨x, hr, hx⟩ := List.any_eq_true.mp hf
  obtain ⟨hc, hw⟩ := Bool.and_eq_true _ _ |>.mp hx
  obtain ⟨u, hu⟩ := (m.closed x).mp hc
  have hn : u ≠ fresh l a := ne_nextId_of_mem hu.mem
  have hu' := (target_old h hn).mpr hu
  have ht : Target (ofTrace (l ++ [a])) x (fresh l a) :=
    ⟨(reader_new h).mpr ⟨hu.1.1, hr⟩, by rw [txn_new]; exact of_decide_eq_true hw⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht.1.1
  exact hn (AbsHistory.noFork_of_acyclic_serGraph ha x.1 w _ _ (hu'.child hw) (ht.child hw))

/-- With no late writer and no fork, the incoming edges come from the session, the writers
of externally read versions and the groups of versions that the arrival updates. -/
theorem incoming (hf : ¬ c.fork a = true) :
    (ofTrace (l ++ [a])).toAbs.serGraph u (fresh l a) ↔
      Source (ofTrace l) (.sess a.sid) u ∨ ∃ x ∈ a.txn.extReads,
        Source (ofTrace l) (.ver x) u ∨ a.txn.Writes x.1 ∧ Source (ofTrace l) (.rg x) u := by
  constructor
  · rintro ((hs | hw) | ha)
    · rw [toAbs_so, ofTrace_concat] at hs
      exact .inl (so_push_nextId.mp hs)
    · obtain ⟨x, hr, hw⟩ := (wr_new h).mp hw
      exact .inr ⟨x, hr, .inl hw⟩
    obtain ⟨x, hr, hc, hn⟩ := anti_iff.mp ha
    obtain ⟨-, hx⟩ := (reader_new h).mp hc.1
    have hw := hc.2
    rw [txn_new] at hw
    refine .inr ⟨x, hx, .inr ⟨hw, fun ht => hf ?_, .inr ((reader_old h hn.symm).mp hr)⟩⟩
    exact List.any_eq_true.mpr ⟨x, hx, by simp [hw, (m.closed x).mpr ht]⟩
  · rintro (hs | ⟨x, hr, hw | ⟨hw, -, hw' | hu⟩⟩)
    · left
      left
      rw [toAbs_so, ofTrace_concat]
      exact so_push_nextId.mpr hs
    · exact .inl (.inr ((wr_new h).mpr ⟨x, hr, hw⟩))
    · exact .inl (.inr ((wr_new h).mpr ⟨x, hr, hw'⟩))
    have hn : u ≠ fresh l a := ne_nextId_of_mem hu.mem
    exact .inr (anti_iff.mpr ⟨x, (reader_old h hn).mpr hu,
      ⟨(reader_new h).mpr ⟨hu.1, hr⟩, by rw [txn_new]; exact hw⟩, hn.symm⟩)

theorem target :
    Target (ofTrace (l ++ [a])) x u ↔
      Target (ofTrace l) x u ∨ u = fresh l a ∧ c.child a x = true := by
  by_cases hn : u = fresh l a
  · subst u
    rw [target_new h m, or_iff_right (fun ht => nextId_notMem _ _ ht.mem), and_iff_right rfl]
  rw [target_old h hn, or_iff_left (fun he => hn he.1)]

theorem closed_add :
    (c.add a).closed x = true ↔ ∃ t, Target (ofTrace (l ++ [a])) x t := by
  simp only [Core.closed_add, Bool.or_eq_true, m.closed, m.target h, exists_or, exists_eq_left]

theorem source :
    Source (ofTrace (l ++ [a])) q u ↔ c.keep a q = true ∧
      (Source (ofTrace l) q u ∨ u = fresh l a ∧ c.joins a q = true) := by
  by_cases hn : u = fresh l a
  · subst u
    rw [or_iff_right (fun hs => nextId_notMem _ _ hs.mem), and_iff_right rfl]
    cases q with
    | sess s =>
      rw [Source, and_iff_right (nextId_mem_ofTrace_split l [] a)]
      simp [Core.keep, Core.joins, fresh, nextId]
    | ver x => simp only [Source, writer_new h, Core.keep, Core.joins, decide_eq_true_eq, true_and]
    | rg x =>
      rw [Source, ← m.closed_add h, writer_new h, reader_new h]
      simp [Core.closed_add, Core.keep, Core.joins, m.known]
  rw [or_iff_left (fun he => hn he.1)]
  cases q with
  | sess s =>
    rw [Source, ofTrace_concat, History.add, mem_push, or_iff_left hn]
    simp only [Core.keep, Source, true_and]
  | ver x => simp only [Source, writer_old h hn, Core.keep, true_and]
  | rg x =>
    rw [Source, ← m.closed_add h, writer_old h hn, reader_old h hn, Source, ← m.closed]
    simp [Core.closed_add, Core.keep]
    tauto

end Model

end IsolationMonitoring.Optimal.SER
