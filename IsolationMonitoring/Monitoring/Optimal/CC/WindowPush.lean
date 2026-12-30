module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowReads

/-!
# New writers in the CC window

`hits_close` shows that the closure of a frontier leaves all path marks unchanged.
`Tracks.written` gives the marks of the new frontier. `Tracks.push` shows that the
table update keeps exactly the marks of the new graph for each retained row and source.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys Relation

variable {H H' : History ℕ ℕ} {g : Graph} {r : Order} {B : Table} {i : Index}
  {L L' W P F : Finset Version} {s : ℕ} {rs : List Version} {a x : Version}
  {t : Option ℕ} {I : Finset Index} {M : Finset Mark}

/-- Closing a frontier in an acyclic graph preserves both types of mark. -/
theorem hits_close (hg : Inv H g) (hc : Acyclic (satRel H)) :
    Hits g.le (close g.vers g.le F) a t ↔ Hits g.le F a t := by
  constructor
  · rintro ⟨y, hy, hay, ht⟩
    obtain ⟨_, z, hz, hk, hyz⟩ := Finset.mem_filter.mp hy
    refine ⟨z, hz, hg.rep.trans hay hyz, ?_⟩
    rw [hk]
    refine ht.imp_right fun h => ⟨h.1, h.2.1, ?_⟩
    rintro rfl
    exact h.2.2 (hg.rep.antisymm hc h.2.1 hyz hay)
  · rintro ⟨y, hy, hay, ht⟩
    have hv := (hg.le_mem hay).2
    exact ⟨y, Finset.mem_filter.mpr ⟨hv, y, hy, rfl, hg.refl hv⟩, hay, ht⟩

theorem addWriter_iff : addWriter r P W a x = true ↔
    r a x = true ∨ x ∈ W ∧ (a ∈ W ∨ ∃ y ∈ P, r a y = true) := by
  simp only [addWriter_apply, Bool.or_eq_true, decide_eq_true_eq]

theorem hits_old (hf : ∀ y ∈ F, y ∉ W) :
    Hits (addWriter r P W) F a t ↔ Hits r F a t := by
  constructor
  · rintro ⟨y, hy, e, ht⟩
    exact ⟨y, hy, (addWriter_iff.mp e).resolve_right fun h => hf y hy h.1, ht⟩
  · rintro ⟨y, hy, e, ht⟩
    exact ⟨y, hy, addWriter_iff.mpr (Or.inl e), ht⟩

theorem hits_new (hr : Extends g r) (hw : ∀ y ∈ g.vers, y ∉ W) :
    Hits (addWriter r P W) (P ∪ W) a t ↔ Hits r P a t ∨
      (a ∈ W ∨ ∃ y ∈ P, r a y = true) ∧ ∃ z ∈ W, Tag a t z.1 (z ≠ a) := by
  constructor
  · rintro ⟨y, hy, e, ht⟩
    rcases addWriter_iff.mp e with h | ⟨hy', ha⟩
    · exact Or.inl ⟨y, (Finset.mem_union.mp hy).resolve_right (hw _ (hr.mem h).2), h, ht⟩
    · exact Or.inr ⟨ha, y, hy', ht⟩
  · rintro (⟨y, hy, e, ht⟩ | ⟨ha, y, hy, ht⟩)
    · exact ⟨y, Finset.mem_union.mpr (Or.inl hy), addWriter_iff.mpr (Or.inl e), ht⟩
    · exact ⟨y, Finset.mem_union.mpr (Or.inr hy), addWriter_iff.mpr (Or.inr ⟨hy, ha⟩), ht⟩

theorem mem_written : (a, t) ∈ written M W ↔ (a, t) ∈ M ∨
    (a ∈ W ∨ a ∈ M.image Prod.fst) ∧ ∃ z ∈ W, Tag a t z.1 (z ≠ a) := by
  simp only [written, Finset.mem_union, Finset.mem_biUnion, mem_marks, decide_eq_true_eq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, ha, z, hz, rfl, ht⟩
    exact ⟨ha, z, hz, ht⟩
  · rintro ⟨ha, z, hz, ht⟩
    exact ⟨a, ha, z, hz, rfl, ht⟩

theorem Tracks.sources (h : Tracks g L r B) (hrs : ∀ x ∈ rs, x ∈ L) :
    a ∈ (Window.parents B s rs).image Prod.fst ↔
      a ∈ L ∧ ∃ y ∈ g.parents s rs, r a y = true := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, t⟩, hm, rfl⟩
    obtain ⟨ha, y, hy, e, _⟩ := (h.parents hrs).mp hm
    exact ⟨ha, y, hy, e⟩
  · rintro ⟨ha, y, hy, e⟩
    exact ⟨(a, some y.1), (h.parents hrs).mpr ⟨ha, hits_key.mpr ⟨y, hy, rfl, e⟩⟩, rfl⟩

/-- For a retained source, the row of the new writer gives the paths to the parents and
to the new versions. -/
theorem Tracks.written (h : Tracks g L r B) (hr : Extends g r) (hrs : ∀ x ∈ rs, x ∈ L)
    (hw : ∀ y ∈ g.vers, y ∉ W) (ha : a ∈ L ∪ W) :
    (a, t) ∈ written (Window.parents B s rs) W ↔
      Hits (addWriter r (g.parents s rs) W) (g.parents s rs ∪ W) a t := by
  have old : ∀ {y}, r a y = true → a ∈ L :=
    fun he => (Finset.mem_union.mp ha).resolve_right (hw _ (hr.mem he).1)
  rw [mem_written, h.parents hrs, h.sources hrs, hits_new hr hw]
  refine or_congr ⟨And.right, fun e => ⟨?_, e⟩⟩ (and_congr_left fun _ =>
    or_congr Iff.rfl ⟨And.right, fun e => ⟨?_, e⟩⟩)
  · obtain ⟨_, _, e, _⟩ := e
    exact old e
  · obtain ⟨_, _, e⟩ := e
    exact old e

theorem frontier_push (g : Graph) (s : ℕ) (P W : Finset Version) (r : Order) (i : Index) :
    frontier (g.push s P W r) i = close (g.vers ∪ W) (addWriter r P W)
      (if i ∈ indices s W then P ∪ W else frontier g i) := by
  cases i <;> simp [frontier, indices, Graph.sess_push, Graph.past_push]

theorem mem_replaceRows : (i, a, t) ∈ replaceRows B I M L ↔
    keep L i = true ∧ a ∈ L ∧ (if i ∈ I then (a, t) ∈ M else (i, a, t) ∈ B) := by
  by_cases hi : i ∈ I <;>
    simp [replaceRows, hi, and_comm, and_left_comm, and_assoc]

theorem keep_old (hl : L' ⊆ L ∪ W) (hi : keep L' i = true) (hn : i ∉ indices s W) :
    keep L i = true := by
  cases i with
  | inl => rfl
  | inr x =>
    simp only [keep, decide_eq_true_eq] at hi ⊢
    exact (Finset.mem_union.mp (hl hi)).resolve_right fun hx => hn (by simp [indices, hx])

theorem frontier_mem (hg : Inv H g) (hx : x ∈ frontier g i) : x ∈ g.vers := by
  cases i with
  | inl => exact hg.sess_mem hx
  | inr => exact (hg.past_mem hx).2

/-- In a graph with invariant `Inv`, a version hits its own key in a frontier
exactly when it belongs to that frontier. -/
theorem frontier_own {y : Version} (hg : Inv H g) :
    Hits g.le (frontier g i) y (some y.1) ↔ y ∈ frontier g i := by
  rw [hits_key]
  constructor
  · rintro ⟨z, hz, hk, he⟩
    cases i with
    | inl s => exact (hg.sess s).down hg hz hk he
    | inr x => exact (hg.past x).down hg hz hk he
  · exact fun hy => ⟨y, hy, rfl, hg.refl (frontier_mem hg hy)⟩

/-- The update gives the path marks of the full graph for any subset of the old sources
and the new writes. Both graphs describe histories, and the new saturation is acyclic. -/
theorem Tracks.push (h : Tracks g L r B) (hg : Inv H g) (hr : Extends g r)
    (hrs : ∀ x ∈ rs, x ∈ L) (hw : ∀ y ∈ g.vers, y ∉ W) (hl : L' ⊆ L ∪ W)
    (hg' : Inv H' (g.push s (g.parents s rs) W r)) (hc : Acyclic (satRel H')) :
    Tracks (g.push s (g.parents s rs) W r) L' (addWriter r (g.parents s rs) W)
      (replaceRows B (indices s W) (Window.written (Window.parents B s rs) W) L') := by
  intro i a t
  rw [mem_replaceRows, frontier_push]
  refine and_congr_right fun hi => and_congr_right fun ha => ?_
  change _ ↔ Hits (g.push s (g.parents s rs) W r).le
    (close (g.push s (g.parents s rs) W r).vers (g.push s (g.parents s rs) W r).le _) a t
  rw [hits_close hg' hc]
  split
  · exact h.written hr hrs hw (hl ha)
  next hn =>
    change _ ↔ Hits (addWriter r (g.parents s rs) W) (frontier g i) a t
    rw [hits_old (fun y hy => hw y (frontier_mem hg hy)), h, and_iff_right (keep_old hl hi hn)]
    refine ⟨And.right, fun e => ⟨?_, e⟩⟩
    obtain ⟨y, _, he, _⟩ := e
    exact (Finset.mem_union.mp (hl ha)).resolve_right (hw _ (hr.mem he).1)

end IsolationMonitoring.Optimal.CC.Window
