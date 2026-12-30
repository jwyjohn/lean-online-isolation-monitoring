module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactMatch

/-!
# Read a copy of a row in a fresh session

A first read in a fresh session copies the version row. If that row agrees
with the selected request row, a second read in the same session tests the
request. It preserves the correspondence on all selected marks on success.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys Projection Staleness OnlineChecker

/-- A successful probe prefix and its correspondence with a request table. -/
structure Reach (F : Scope) (d : ℕ) (l : List (Arrival ℕ ℕ)) (B : Table) (σ : State)
    : Prop extends F.Matches B σ where
  /-- The depth permits read probes. -/
  depth : 2 ≤ d
  /-- All arrivals satisfy the promise. -/
  adm : Admissible.stale d l
  /-- The window checker reaches the stated window. -/
  run : (windowChecker d).run l = some σ

/-- The probe is admissible. A failed request gives a violation. A successful
request gives a state that agrees with the resulting table on the scope. -/
def Result (F : Scope) (d : ℕ) (l : List (Arrival ℕ ℕ)) (o : Option Table) :=
  Admissible.stale d l ∧ match o with
  | none => (windowChecker d).run l = none
  | some B => ∃ σ, Reach F d l B σ

variable {F : Scope} {d s : ℕ} {l : List (Arrival ℕ ℕ)} {i : Index}
  {B : Table} {σ : State} {x y : Version} {a : Arrival ℕ ℕ}

/-- A successful window state at depth at least two uses the ordinary step. -/
theorem Reach.next (h : Reach F d l B σ) (a : Arrival ℕ ℕ) :
    (windowChecker d).run (l ++ [a]) = σ.step d a := by
  rw [run_concat,h.run]
  have hd := h.depth
  change (if d ≤ 1 then some σ else σ.step d a) = _
  rw [ite_eq_right (by omega : ¬ d ≤ 1)]

private theorem read_cells (h : Reach F d l B σ) (s : ℕ) (x : Version) :
    slide d σ.cells (Probes.read s x).txn = σ.cells := by
  obtain ⟨_,_,hc,_⟩ := Observe.graph h.depth h.adm h.run
  ext ⟨y,n⟩
  have hn : ¬ (Probes.read s x).txn.Writes y.1 := Txn.lastWrite_eq_none.mp rfl
  rw [Shield.cell_untouched hn]
  exact and_iff_right_of_imp fun hy => ((hc y n).mp hy).1

private theorem read_run (h : Reach F d l B σ) (s : ℕ) (hx : x ∈ live σ.cells) :
    Admissible.stale d (l ++ [Probes.read s x]) ∧
    (windowChecker d).run (l ++ [Probes.read s x]) =
      (link (live σ.cells) σ.paths (lookup σ.paths (.inl s)) x).map
        fun D => State.mk σ.cells (store D s [x] ∅ (live σ.cells)) := by
  obtain ⟨_,hg,hc,ht⟩ := Observe.graph h.depth h.adm h.run
  refine ⟨stale_append_read_iff.mpr ⟨h.adm,hc.mem.mp hx⟩,?_⟩
  have own : (.inr x,x,none) ∉ σ.paths := by
    intro m
    have e := hits_conflict.mp ((ht _ _ _).mp m).2.2
    rw [frontier,hg.live.no_past_conflict] at e
    contradiction
  have fail : (x,none) ∈ parents σ.paths s [x] ↔ (x,none) ∈ lookup σ.paths (.inl s) := by
    simp [parent_iff,mem_lookup,own]
  have eq : incoming σ.paths (live σ.cells) (parents σ.paths s [x]) x =
      incoming σ.paths (live σ.cells) (lookup σ.paths (.inl s)) x := by
    ext y
    simp [incoming,parent_iff,mem_lookup]
    tauto
  rw [h.next]
  unfold live at eq ⊢
  simp only [State.step,Probes.reads_read,Probes.sid_read,scan,fail,link,eq]
  split
  · rfl
  simp only [Option.map_some,State.push,read_cells h,Probes.writes_read,Probes.reads_read,
    Probes.sid_read,store]
  rfl

private theorem unselected (hs : s ∉ F.sessions) (hi : F.row i) :
    i ∉ indices s ∅ := by
  simp only [indices,Finset.image_empty,Finset.mem_insert,Finset.notMem_empty,or_false]
  rintro rfl
  exact hs hi

private theorem unchanged {D : Table} (h : Reach F d l B σ) (hs : s ∉ F.sessions)
    (hi : F.row i) (x : Version) {a : Version} (ha : a ∈ live F.cells) (t : Option ℕ) :
    (i,a,t) ∈ store D s [x] ∅ (live σ.cells) ↔ (i,a,t) ∈ D := by
  simp only [store,mem_replaceRows,Scope.kept hi h.live_sub,h.live_sub ha,unselected hs hi,
    ite_false,true_and]

/-- A session outside the scope and absent from the prefix reads a live version.
This copies its selected marks and preserves the selected rows. -/
theorem Reach.copy (h : Reach F d l B σ) (hs : s ∉ F.sessions)
    (hu : ∀ a ∈ l, a.sid ≠ s) (hy : y ∈ live σ.cells) (hp : F.Same B i σ.paths (.inr y)) :
    ∃ τ, Reach F d (l ++ [Probes.read s y]) B τ ∧ F.Same B i τ.paths (.inl s) := by
  obtain ⟨_,hg,_,ht⟩ := Observe.graph h.depth h.adm h.run
  have hem (a : Version) (t : Option ℕ) : (.inl s,a,t) ∉ σ.paths := by
    rw [ht]
    simp [Hits,frontier,hg.live.empty_session hu]
  have empty : lookup σ.paths (.inl s) = ∅ := by
    ext ⟨a,t⟩
    simp [mem_lookup,hem]
  obtain ⟨hl,hr⟩ := read_run h s hy
  have he : link (live σ.cells) σ.paths (lookup σ.paths (.inl s)) y = some σ.paths := by
    simp [empty,link,incoming,spread]
  rw [he,Option.map_some] at hr
  refine ⟨_,⟨?_,h.depth,hl,hr⟩,?_⟩
  · refine ⟨h.cells,?_⟩
    intro j hj a ha t hk
    exact (h.rows j hj a ha t hk).trans (unchanged h hs hj y ha t).symm
  intro a ha t hk
  change _ ↔ (.inl s,a,t) ∈ store σ.paths s [y] ∅ (live σ.cells)
  simp [store,mem_replaceRows,keep,h.live_sub ha,indices,mem_written,parent_iff,hem,
    hp a ha t hk]

/-- When a session outside the scope has a copy of the request row, a read
of the target version implements the request on the selected marks. -/
theorem Reach.test (h : Reach F d l B σ) (hs : s ∉ F.sessions)
    (hp : F.Same B i σ.paths (.inl s)) (hx : x ∈ live F.cells) :
    Result F d (l ++ [Probes.read s x]) (link (live F.cells) B (lookup B i) x) := by
  obtain ⟨hl,hr⟩ := read_run h s (h.live_sub hx)
  have eq : (x,none) ∈ lookup B i ↔ (x,none) ∈ lookup σ.paths (.inl s) := by
    rw [mem_lookup,mem_lookup]
    exact hp x hx none trivial
  unfold link at hr ⊢
  simp only [← eq] at hr
  refine ⟨hl,?_⟩
  split at hr
  next hf => rw [ite_eq_left hf]; exact hr
  next hf =>
    rw [ite_eq_right hf]
    rw [Option.map_some] at hr
    refine ⟨_,⟨?_,h.depth,hl,hr⟩⟩
    refine ⟨h.cells,?_⟩
    intro j hj a ha t hk
    exact (Scope.same_spread h.toMatches hp hx hj a ha t hk).trans
      (unchanged h hs hj x ha t).symm

end IsolationMonitoring.Optimal.CC.Window.Query
