module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactRead

/-!
# Copy a session row for a CC request

A session writes an unused version on a key outside the scope. The new
version row has exactly the selected marks of the session row. The write
preserves all selected marks and cells.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys Projection

variable {F : Scope} {d s : ℕ} {l : List (Arrival ℕ ℕ)} {i : Index}
  {B : Table} {σ : State} {x z : Version} {t : Option ℕ}

private theorem write_marks (hz : z.1 ∉ F.keys) (hx : x ∈ live F.cells)
    (ht : F.tag t) :
    (x,t) ∈ written (parents B s []) {z} ↔ (.inl s,x,t) ∈ B := by
  rw [mem_written,parent_iff]
  refine ⟨?_,fun h => .inl (.inl h)⟩
  rintro ((hm | ⟨_,hy,_⟩) | ⟨_,y,hy,hk⟩)
  · exact hm
  · contradiction
  obtain rfl := Finset.mem_singleton.mp hy
  exact (hz (Scope.key_of_tag hx ht hk)).elim

private theorem write_cells (h : Reach F d l B σ) (hz : z.1 ∉ F.keys) (s : ℕ) :
    F.cells ⊆ slide d σ.cells (writeAt s z).txn := by
  obtain ⟨_,_,hc,_⟩ := Observe.graph h.depth h.adm h.run
  rintro ⟨a,n⟩ hm
  have ha : a ∈ live F.cells := Finset.mem_image_of_mem Prod.fst hm
  have hn : a.1 ≠ z.1 := fun e => hz (e ▸ Scope.key ha)
  have hw : ¬ (writeAt s z).txn.Writes a.1 := by
    apply Txn.lastWrite_eq_none.mp
    simp [writeAt,Txn.lastWrite,Txn.bufAux,hn]
  exact (Shield.cell_untouched hw n).mpr ⟨((hc _ _).mp (h.cells hm)).1,h.cells hm⟩

private theorem other (hz : z.1 ∉ F.keys) (hi : F.row i) (hn : i ≠ .inl s) :
    i ∉ indices s {z} := by
  have ne : i ≠ .inr z := by
    rintro rfl
    exact hz (Scope.key (show z ∈ live F.cells from hi))
  simp [indices,hn,ne]

/-- A write to an unused version on an unselected key preserves the correspondence.
Its version row copies the selected marks of the session into a live row. -/
theorem Reach.write (h : Reach F d l B σ) (hs : s ∈ F.sessions)
    (hz : z.1 ∉ F.keys) (hu : Unused l z) :
    ∃ τ, Reach F d (l ++ [writeAt s z]) B τ ∧ z ∈ live τ.cells ∧
      F.Same B (.inl s) τ.paths (.inr z) := by
  obtain ⟨_,hg,_,_⟩ := Observe.graph h.depth h.adm h.run
  have hl := (hg.write s (hg.live.unused hu)).adm
  let N := slide d σ.cells (writeAt s z).txn
  have hc : F.cells ⊆ N := write_cells h hz s
  have hn : live F.cells ⊆ live N := Finset.image_mono _ hc
  have hz' : z ∈ live N := by
    have hd := h.depth
    exact Finset.mem_image.mpr ⟨(z,0),mem_slide.mpr
      ⟨by omega,.inr ⟨by simp,rfl⟩⟩,rfl⟩
  let D := store σ.paths s [] {z} (live N)
  have hr : (windowChecker d).run (l ++ [writeAt s z]) = some ⟨N,D⟩ := by
    rw [h.next]
    simp only [State.step,reads_writeAt,scan,Option.map_some,State.push,writes_writeAt]
    rfl
  have fresh (j : Index) (hj : keep (live N) j = true) (hi : j ∈ indices s {z}) :
      F.Same B (.inl s) D j := by
    intro a ha t ht
    unfold D store
    rw [mem_replaceRows,and_iff_right hj,and_iff_right (hn ha),ite_eq_left hi,
      write_marks hz ha ht]
    exact h.rows (.inl s) hs a ha t ht
  refine ⟨_,⟨⟨hc,?_⟩,h.depth,hl,hr⟩,hz',fresh (.inr z) (decide_eq_true hz') (by simp [indices])⟩
  intro i hi
  by_cases e : i = .inl s
  · subst i
    exact fresh _ rfl (Finset.mem_insert_self _ _)
  intro a ha t ht
  change _ ↔ (i,a,t) ∈ D
  unfold D store
  rw [mem_replaceRows,and_iff_right (Scope.kept hi hn),and_iff_right (hn ha),
    ite_eq_right (other hz hi e)]
  exact h.rows i hi a ha t ht

end IsolationMonitoring.Optimal.CC.Window.Query
