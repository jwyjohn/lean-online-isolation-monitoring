module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldStore

/-!
# One step with the restricted CC table

The old origins and the new versions contain all origins after a successful
step. The first restriction therefore commutes with a step up to the final
normal form. The second restriction removes covered tags. The read and
write lemmas preserve that relation. `step_shield` combines these results
on successful prefixes at depth at least two when the extension belongs to `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys
open Projection (Room trim mem_trim)

namespace Shield

variable {C : Finset Cell} {T : Txn ℕ ℕ} {d s : ℕ} {B : Table} {A : Finset Version}
  {rs : List Version}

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

private theorem trim_store (h : Closed C B A) (hb : Projection.Bounded C B)
    (hf : ∀ x ∈ C.image Prod.fst, x ∉ T.writes) (hr : ∀ x, Room d C x → x ∈ A)
    (s : ℕ) (rs : List Version) :
    let C' := slide d C T
    normal d C' (store B s rs T.writes (C'.image Prod.fst)) =
      normal d C' (store (trim A B) s rs T.writes (C'.image Prod.fst)) := by
  exact normal_eq (origins_store h hb hf hr) (origins_store (closed_trim h) hb.trim hf hr)
    (Projection.store_trim hb hf hr s rs)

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

/-- Assume `2 ≤ d`, `Admissible.stale d (l ++ [a])` and a successful window run on `l`.
The step on `a` gives the same restricted result from the full state and its normal form.
This includes rejection by the step. -/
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
    hb.trim a.sid a.txn.extReads a.txn.extReads hrs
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
    have hj := (hr.store hb'.trim hf a.sid a.txn.extReads).same
    exact congrArg (fun D => some (State.mk (slide d σ.cells a.txn) D)) (hi.trans hj)

end IsolationMonitoring.Optimal.CC.Window
