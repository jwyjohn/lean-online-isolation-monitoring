module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFutures
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowProjectReads

/-!
# Projection after an arrival

A source without room leaves the window on the next write of its key.
If it stays, each possible incoming path after the update already had a witness
before the update. Thus the old closed set and the new writers contain every
source retained after the arrival. `step_project` gives the simulation.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys Staleness

namespace Projection

variable {d : ℕ} {C : Finset Cell} {B D : Table} {A W L : Finset Version}
  {a x y : Version} {i : Index} {t : Option ℕ} {s : ℕ} {rs : List Version}
  {T : Txn ℕ ℕ}

/-- Each path mark starts at a live version. -/
def Bounded (C : Finset Cell) (B : Table) : Prop :=
  ∀ i a t, (i, a, t) ∈ B → a ∈ C.image Prod.fst

/-- If all sources are live, each source in the parent marks is live. -/
theorem Bounded.parent_mem (h : Bounded C B) (hm : (a, t) ∈ Window.parents B s rs) :
    a ∈ C.image Prod.fst := by
  rcases parent_iff.mp hm with e | ⟨_, _, e⟩ <;> exact h _ _ _ e

/-- Trimming tags preserves the condition that all sources are live. -/
theorem Bounded.trim (h : Bounded C B) : Bounded C (Projection.trim A B) :=
  fun i a t m => h i a t (mem_trim.mp m).1

private theorem add_store (h : Bounded C B) (hx : x ∈ L)
    (hw : ∀ z ∈ W, z.1 ≠ x.1) (he : CanAdd (store B s rs W L) a x) :
    a ∈ C.image Prod.fst ∧ CanAdd B a x := by
  obtain ⟨hn, i, hm, hf⟩ := canAdd_iff.mp he
  obtain ⟨hi, ha, hm⟩ := mem_replaceRows.mp hm
  have hn' : (.inr x, a, some x.1) ∉ B := by
    intro hh
    have hni : Sum.inr x ∉ indices s W := by
      have hx' : x ∉ W := fun e => hw x e rfl
      simp [indices, hx']
    exact hn (mem_replaceRows.mpr ⟨by simp [keep, hx], ha, by rwa [ite_eq_right hni]⟩)
  by_cases hu : i ∈ indices s W
  · rw [ite_eq_left hu] at hm
    rcases mem_written.mp hm with hm | ⟨_, z, hz, ht⟩
    · have hc : (x, none) ∉ Window.parents B s rs := by
        intro hh
        exact hf (mem_replaceRows.mpr ⟨hi, hx, by
          rw [ite_eq_left hu]
          exact mem_written.mpr (.inl hh)⟩)
      refine ⟨h.parent_mem hm, canAdd_iff.mpr ⟨hn', ?_⟩⟩
      rcases parent_iff.mp hm with e | ⟨y, hy, e⟩
      · exact ⟨_, e, fun hh => hc (parent_iff.mpr (.inl hh))⟩
      · exact ⟨_, e, fun hh => hc (parent_iff.mpr (.inr ⟨y, hy, hh⟩))⟩
    · exact (hw _ hz (by simpa [Tag, eq_comm] using ht)).elim
  · rw [ite_eq_right hu] at hm
    exact ⟨h _ _ _ hm, canAdd_iff.mpr ⟨hn', i, hm, fun hh =>
      hf (mem_replaceRows.mpr ⟨hi, hx, by rwa [ite_eq_right hu]⟩)⟩⟩

private theorem no_room (hx : x ∈ (slide d C T).image Prod.fst)
    (hw : x ∉ T.writes) (hr : ¬ Room d C x) :
    ¬ Room d (slide d C T) x ∧ ∀ z ∈ T.writes, z.1 ≠ x.1 := by
  constructor
  · rintro ⟨⟨y, i⟩, hi, rfl, hj⟩
    rcases (mem_slide.mp hi).2 with ⟨j, he, ht⟩ | ⟨he, _⟩
    · refine hr ⟨(y, j), he, rfl, ?_⟩
      change i + 1 < d at hj
      change j + 1 < d
      split at ht <;> omega
    · exact hw he
  · intro z hz he
    obtain ⟨⟨y, i⟩, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht, ⟨j, hj, e⟩ | ⟨h, _⟩⟩ := mem_slide.mp hi
    · have h : T.Writes y.1 := he ▸ Txn.writes_of_lastWrite (Txn.mem_writes.mp hz)
      rw [ite_eq_left h] at e
      exact hr ⟨(y, j), hj, rfl, e.symm ▸ ht⟩
    · exact hw h

private theorem retained_store (h : Closed C B A) (hb : Bounded C B)
    (hf : ∀ x ∈ C.image Prod.fst, x ∉ T.writes) (hr : ∀ x, Room d C x → x ∈ A)
    (s : ℕ) (rs : List Version) :
    let C' := slide d C T
    retained d C' (store B s rs T.writes (C'.image Prod.fst)) ⊆ A ∪ T.writes := by
  dsimp only
  let V := retained d (slide d C T) (store B s rs T.writes ((slide d C T).image Prod.fst))
  have hu : V ∩ C.image Prod.fst ⊆ A := by
    apply h _ Finset.inter_subset_right
    intro x hx
    obtain ⟨hx, hl⟩ := Finset.mem_inter.mp hx
    by_cases ha : x ∈ A
    · exact .inl ha
    have hx' := live hx
    obtain ⟨hn, hw⟩ := no_room hx' (hf x hl) (mt (hr x) ha)
    obtain ⟨y, hy, he⟩ := (supported x hx).resolve_left hn
    obtain ⟨hy', he'⟩ := add_store hb hx' hw he
    exact .inr ⟨y, Finset.mem_inter.mpr ⟨hy, hy'⟩, he'⟩
  intro x hx
  rcases Finset.mem_union.mp (slide_subset (live hx)) with hl | hw
  · exact Finset.mem_union_left _ (hu (Finset.mem_inter.mpr ⟨hx, hl⟩))
  · exact Finset.mem_union_right _ hw

private theorem store_iff (h : Bounded C B)
    (hf : ∀ x ∈ C.image Prod.fst, x ∉ W)
    (ha : a ∈ A ∪ W ∨ t = none ∧ ∀ z ∈ W, z.1 ≠ a.1) :
    (i, a, t) ∈ store (trim A B) s rs W L ↔ (i, a, t) ∈ store B s rs W L := by
  have ok (e : a ∈ C.image Prod.fst) : a ∈ A ∨ t = none :=
    ha.imp (fun hu => (Finset.mem_union.mp hu).resolve_right (hf _ e)) And.left
  have hm : (i, a, t) ∈ trim A B ↔ (i, a, t) ∈ B := by
    rw [mem_trim]
    exact and_iff_left_iff_imp.mpr fun e => ok (h _ _ _ e)
  have hp : (a, t) ∈ Window.parents (trim A B) s rs ↔ (a, t) ∈ Window.parents B s rs := by
    rw [parent_trim]
    exact and_iff_left_iff_imp.mpr fun e => ok (h.parent_mem e)
  simp only [store, mem_replaceRows, mem_written, hm, hp]
  by_cases hw : a ∈ W
  · simp [hw]
  by_cases hv : a ∈ A
  · have he : a ∈ (Window.parents (trim A B) s rs).image Prod.fst ↔
        a ∈ (Window.parents B s rs).image Prod.fst := by
      rw [Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, u⟩, hh, rfl⟩
        exact ⟨_, (parent_trim.mp hh).1, rfl⟩
      · rintro ⟨⟨_, u⟩, hh, rfl⟩
        exact ⟨_, parent_trim.mpr ⟨hh, .inl hv⟩, rfl⟩
    simp only [he]
  · obtain ⟨rfl, hkey⟩ := ha.resolve_left (by simp [hw, hv])
    have hn : ¬ ∃ z ∈ W, Tag a none z.1 (z ≠ a) := by
      rintro ⟨z, hz, ht⟩
      exact hkey z hz (ht.resolve_left (by simp)).2.1
    simp [hn]

/-- Assume that all sources are live, no last write repeats a live version and
`A` includes each version with room. Trimming to `A` before the update preserves
all resulting conflicts and all tags of sources in `A` or in the last writes. -/
theorem store_trim (hb : Bounded C B) (hf : ∀ x ∈ C.image Prod.fst, x ∉ T.writes)
    (hr : ∀ x, Room d C x → x ∈ A) (s : ℕ) (rs : List Version) :
    let L := (slide d C T).image Prod.fst
    ∀ i a t, a ∈ A ∪ T.writes ∨ t = none →
      ((i, a, t) ∈ store B s rs T.writes L ↔ (i, a, t) ∈ store (trim A B) s rs T.writes L) := by
  intro L i a t ht
  by_cases hx : a ∈ L
  · apply Iff.symm
    apply store_iff hb hf
    by_cases ha : a ∈ A ∪ T.writes
    · exact .inl ha
    simp only [Finset.mem_union, not_or] at ha
    exact .inr ⟨ht.resolve_left (by simp [ha]), (no_room hx ha.2 (mt (hr a) ha.1)).2⟩
  · simp only [store, mem_replaceRows, hx, false_and, and_false]

private theorem project_eq (hb : retained d C B ⊆ A) (hd : retained d C D ⊆ A)
    (he : ∀ i a t, a ∈ A ∨ t = none → ((i, a, t) ∈ B ↔ (i, a, t) ∈ D)) :
    project d ⟨C, B⟩ = project d ⟨C, D⟩ := by
  have hc (a x : Version) (ha : a ∈ A) : CanAdd B a x ↔ CanAdd D a x := by
    simp only [canAdd_iff, he _ _ _ (.inl ha), he _ _ _ (.inr rfl)]
  have hr : retained d C B = retained d C D := by
    apply Finset.Subset.antisymm <;> apply maximal live
    · intro x hx
      exact (supported x hx).imp_right fun ⟨a, ha, e⟩ => ⟨a, ha, (hc a x (hb ha)).mp e⟩
    · intro x hx
      exact (supported x hx).imp_right fun ⟨a, ha, e⟩ => ⟨a, ha, (hc a x (hd ha)).mpr e⟩
  simp only [project, hr, State.mk.injEq, true_and]
  ext ⟨i, a, t⟩
  rw [mem_trim, mem_trim]
  exact and_congr_left fun h => he _ _ _ (h.imp_left fun ha => hd ha)

private theorem project_store (h : Closed C B A) (hb : Bounded C B)
    (hf : ∀ x ∈ C.image Prod.fst, x ∉ T.writes) (hr : ∀ x, Room d C x → x ∈ A)
    (s : ℕ) (rs : List Version) :
    let C' := slide d C T
    project d ⟨C', store B s rs T.writes (C'.image Prod.fst)⟩ =
      project d ⟨C', store (trim A B) s rs T.writes (C'.image Prod.fst)⟩ := by
  have hc : Closed C (trim A B) A := by
    intro U hu hs
    exact h U hu fun x hx => (hs x hx).imp_right fun ⟨a, ha, he⟩ =>
      ⟨a, ha, (add_trim.mp he).2⟩
  exact project_eq (retained_store h hb hf hr s rs) (retained_store hc hb.trim hf hr s rs)
    (store_trim hb hf hr s rs)

/-- Assume `2 ≤ d` and a successful prefix with an extension in `Admissible.stale d`.
The full graph contains the live versions. These versions include each external
read of the next arrival and exclude its last write of each key. -/
theorem tracked {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {σ : State}
    (hd : 2 ≤ d) (hw : Admissible.stale d (l ++ [a]))
    (hs : (windowChecker d).run l = some σ) :
    ∃ g, Inv (History.ofTrace l) g ∧ σ.cells.image Prod.fst ⊆ g.vers ∧
      Tracks g (σ.cells.image Prod.fst) g.le σ.paths ∧
      (∀ x ∈ a.txn.extReads, x ∈ σ.cells.image Prod.fst) ∧
      ∀ x ∈ σ.cells.image Prod.fst, x ∉ a.txn.writes := by
  have hp := hw.of_prefix (List.prefix_append _ _)
  have ht := sim_run hd hp
  rw [hs] at ht
  cases he : checker.run l with
  | none => rw [he] at ht; exact False.elim ht
  | some g =>
    rw [he, Sim] at ht
    obtain ⟨hc, ht⟩ := ht
    have hl := hc.subset he
    refine ⟨g, inv_run hp.1.noLateWriter he, hl, ht,
      fun x hx => hc.mem.mpr ((fresh_concat.mp hw.2).2 x hx), ?_⟩
    intro x hx hm
    obtain ⟨b, hb, hb'⟩ := (vers_run he x).mp (hl hx)
    exact (History.differentiated_ofTrace_concat_iff.mp hw.1.1).2 b hb _ _ hb'
      (Txn.mem_writes.mp hm)

end Projection

open Projection

/-- On an input in `Admissible.stale d` with `d ≥ 2`, the next step from a
successful prefix gives the same projected state with or without prior projection. -/
theorem step_project {d : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {σ : State}
    (hd : 2 ≤ d) (hw : Admissible.stale d (l ++ [a]))
    (hs : (windowChecker d).run l = some σ) :
    (σ.step d a).map (project d) = ((project d σ).step d a).map (project d) := by
  obtain ⟨g, hg, hl, ht, hrs, hf⟩ := tracked hd hw hs
  obtain ⟨eq, hs'⟩ := scan_trim hg (extends_old hg) hl hrs a.sid a.txn.extReads hrs ht
    (closed (d := d))
  simp only [State.step, project, eq]
  cases hq : scan (σ.cells.image Prod.fst) a.sid a.txn.extReads σ.paths a.txn.extReads with
  | none => rfl
  | some D =>
    have hb : Bounded σ.cells D := by
      obtain ⟨hn, hy⟩ := scan_spec hg hl hrs a.sid a.txn.extReads hrs (extends_old hg) ht
      cases hi : infer (g.parents a.sid a.txn.extReads) g.le a.txn.extReads with
      | none => exact (Option.some_ne_none _ (hq.symm.trans (hn hi))).elim
      | some q =>
        obtain ⟨_, hd', hh, _⟩ := hy q hi
        obtain rfl := Option.some.inj (hd'.symm.trans hq)
        exact fun _ _ _ hm => ((hh _ _ _).mp hm).2.1
    exact congrArg some (project_store (hs' D hq) hb hf (fun _ => room_mem) _ _)

end IsolationMonitoring.Optimal.CC.Window
