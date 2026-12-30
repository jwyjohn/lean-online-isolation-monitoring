module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldStore

/-!
# One step with the restricted CC table

The old origins and the new versions contain all origins after a successful
step. The first restriction therefore commutes with a step up to the final
normal form. The second restriction removes covered tags. The read and
write lemmas preserve that relation. `step_shield` combines these results
on successful prefixes at depth at least two.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys
open Projection (Room trim mem_trim parent_iff parent_trim)

namespace Shield

variable {C : Finset Cell} {T : Txn ℕ ℕ} {d s : ℕ} {B : Table} {A : Finset Version}
  {rs : List Version} {a : Version} {t : Option ℕ}

private theorem bound_trim (h : Projection.Bounded C B) : Projection.Bounded C (trim A B) :=
  fun i x t m => h i x t (mem_trim.mp m).1

private theorem closed_trim (h : Closed C B A) : Closed C (trim A B) A := by
  intro U hu hs
  apply h _ hu
  intro x hx
  refine (hs x hx).imp_right ?_
  rintro ⟨b, hb, he⟩
  obtain ⟨hn, j, hj, hf⟩ := supplies_iff.mp he
  exact ⟨b, hb, supplies_iff.mpr ⟨hn, j, (mem_trim.mp hj).1,
    fun m => hf (mem_trim.mpr ⟨m, .inr rfl⟩)⟩⟩

private theorem origins_store (h : Closed C B A) (hb : Projection.Bounded C B)
    (hf : ∀ x ∈ C.image Prod.fst, x ∉ T.writes) (hr : ∀ x, Room d C x → x ∈ A) :
    let C' := slide d C T
    origins d C' (store B s rs T.writes (C'.image Prod.fst)) ⊆ A ∪ T.writes := by
  let C' := slide d C T
  let U := origins d C' (store B s rs T.writes (C'.image Prod.fst))
  have hold : U ∩ C.image Prod.fst ⊆ A := by
    apply h _ Finset.inter_subset_right
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
    by_cases he : x ∈ A
    · exact .inl he
    have hno := mt (hr x) he
    have hw := untouched (live hx) (hf _ hx') hno
    obtain ⟨b, hb', hi⟩ := (supported _ hx).resolve_left (mt (room_untouched hw).mp hno)
    have hs := supplier_store hi (live hx) (fun z hz e =>
      hw (e ▸ Txn.writes_of_lastWrite (Txn.mem_writes.mp hz)))
    obtain ⟨_, _, hm, _⟩ := supplies_iff.mp hs
    exact .inr ⟨b, Finset.mem_inter.mpr ⟨hb', hb _ _ _ hm⟩, hs⟩
  dsimp only
  intro a ha
  exact Finset.mem_union.mpr ((Finset.mem_union.mp (slide_subset (live ha))).imp_left
    fun m => hold (Finset.mem_inter.mpr ⟨ha, m⟩))

private theorem parent_bound (h : Projection.Bounded C B)
    (hm : (a, t) ∈ parents B s rs) : a ∈ C.image Prod.fst := by
  rcases parent_iff.mp hm with m | ⟨_, _, m⟩ <;> exact h _ _ _ m

private theorem trim_store (h : Closed C B A) (hb : Projection.Bounded C B)
    (hf : ∀ x ∈ C.image Prod.fst, x ∉ T.writes) (hr : ∀ x, Room d C x → x ∈ A)
    (s : ℕ) (rs : List Version) :
    let C' := slide d C T
    normal d C' (store B s rs T.writes (C'.image Prod.fst)) =
      normal d C' (store (trim A B) s rs T.writes (C'.image Prod.fst)) := by
  apply normal_eq (origins_store h hb hf hr)
    (origins_store (closed_trim h) (bound_trim hb) hf hr)
  intro i x t hx
  simp only [store, mem_replaceRows]
  refine and_congr_right fun _ => and_congr_right fun hl => ?_
  have ok (e : x ∈ C.image Prod.fst) : x ∈ A ∨ t = none :=
    hx.imp_left fun m => (Finset.mem_union.mp m).resolve_right (hf x e)
  split
  · have hp : (x, t) ∈ parents (trim A B) s rs ↔ (x, t) ∈ parents B s rs := by
      rw [parent_trim]
      exact and_iff_left_iff_imp.mpr fun e => ok (parent_bound hb e)
    rw [mem_written, mem_written, hp]
    by_cases hw : x ∈ T.writes
    · simp [hw]
    by_cases hu : x ∈ A
    · have he : x ∈ (parents (trim A B) s rs).image Prod.fst ↔
          x ∈ (parents B s rs).image Prod.fst := by
        rw [Finset.mem_image, Finset.mem_image]
        refine exists_congr ?_
        rintro ⟨a, u⟩
        refine and_congr_left ?_
        rintro rfl
        exact parent_trim.trans (and_iff_left (.inl hu))
      rw [he]
    · obtain rfl := hx.resolve_left (by simp [hu, hw])
      have hno := untouched hl hw (mt (hr x) hu)
      have hn : ¬ ∃ z ∈ T.writes, Tag x none z.1 (z ≠ x) := by
        rintro ⟨z, hz, ht⟩
        have he := (ht.resolve_left (by simp)).2.1
        exact hno (he ▸ Txn.writes_of_lastWrite (Txn.mem_writes.mp hz))
      simp [hn]
  · exact (mem_trim.trans (and_iff_left_iff_imp.mpr fun m => ok (hb _ _ _ m))).symm

private theorem follows_trim {g : Graph} {H : History ℕ ℕ} (hg : Inv H g)
    (hl : C.image Prod.fst ⊆ g.vers) (ht : Tracks g (C.image Prod.fst) g.le B) :
    Follows (trim A B) := by
  intro i a x k ha hx
  obtain ⟨he, hu⟩ := mem_trim.mp ha
  obtain ⟨hi, hxl, hh⟩ := (ht _ _ _).mp (mem_trim.mp hx).1
  obtain ⟨_, hal, hm⟩ := (ht _ _ _).mp he
  have hax := (hits_past hg (extends_old hg) (hl hxl)).mp hm
  obtain ⟨y, hy, hk, hxy⟩ := hits_key.mp hh
  exact mem_trim.mpr ⟨(ht _ _ _).mpr ⟨hi, hal, hits_key.mpr
    ⟨y, hy, hk, hg.rep.trans hax hxy⟩⟩, .inl (hu.resolve_right (by simp))⟩

end Shield

/-- With `d ≥ 2` and a next arrival in `Admissible.stale d`, a successful
prefix gives the same restricted result whether the step starts from the
full window state or its normal form. This includes rejection by the step. -/
theorem step_shield {d : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {σ : State}
    (hd : 2 ≤ d) (hw : Admissible.stale d (l ++ [a]))
    (hs : (windowChecker d).run l = some σ) :
    (σ.step d a).map (shield d) = ((shield d σ).step d a).map (shield d) := by
  obtain ⟨g, hg, hl, ht, hrs, hf⟩ := Projection.tracked hd hw hs
  let A := Shield.origins d σ.cells σ.paths
  have hc : Shield.Closed σ.cells σ.paths A := Shield.closed
  have hb : Projection.Bounded σ.cells σ.paths := fun _ _ _ m => ((ht _ _ _).mp m).2.1
  have hp := hc.projection (fun x hx => (ht _ _ _).mpr ⟨by simp [keep, hx], hx,
    (hits_past hg (extends_old hg) (hl hx)).mpr (hg.refl (hl hx))⟩)
  have he := (Projection.scan_trim hg (extends_old hg) hl hrs a.sid a.txn.extReads hrs ht hp).1
  have h := Shield.related_cut.scan (d := d) (Shield.follows_trim (A := A) hg hl ht)
    (Shield.bound_trim hb) a.sid a.txn.extReads a.txn.extReads hrs
  simp only [State.step]
  change _ = ((scan (σ.cells.image Prod.fst) a.sid a.txn.extReads
    (Shield.cut d σ.cells (trim A σ.paths)) a.txn.extReads).map _).map _
  cases hq : scan (σ.cells.image Prod.fst) a.sid a.txn.extReads σ.paths a.txn.extReads with
  | none =>
    rw [hq, Option.map_none] at he
    rcases h with ⟨_, hm⟩ | ⟨_, _, hm, _⟩
    · rw [hm]; rfl
    · cases he.symm.trans hm
  | some E =>
    rw [hq, Option.map_some] at he
    rcases h with ⟨hm, _⟩ | ⟨F, G, hm, hu, hr⟩
    · cases he.symm.trans hm
    obtain rfl := Option.some.inj (he.symm.trans hm)
    rw [hu]
    obtain ⟨hc', hb'⟩ := hc.scan hb hrs hq
    have hi := Shield.trim_store hc' hb' hf (fun _ => Shield.room_mem) a.sid a.txn.extReads
    have hj := (hr.store (Shield.bound_trim hb') hf a.sid a.txn.extReads).same
    exact congrArg (fun D => some (State.mk (slide d σ.cells a.txn) D)) (hi.trans hj)

end IsolationMonitoring.Optimal.CC.Window
