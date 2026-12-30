module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactProbe

/-!
# Equality of the CC query responses

At depth at least two, take two inputs in `Admissible.stale d` with successful
window runs and equal ordered windows. If no continuation separates
the inputs, the responses agree on each legal list.
For a requested output mark the probe selects its row and key as well as
all sessions in the request list.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys OnlineChecker

variable {d : ℕ} {l r : List (Arrival ℕ ℕ)} {σ τ : State} {es : List Request}
  {C : Finset Cell} {B D : Table} {i : Index} {a : Version} {t : Option ℕ}

private def choice (C : Finset Cell) (es : List Request) (s k : ℕ) : Scope :=
  ⟨C,insert s (es.map fun e => e.1.elim id (fun _ => 0)).toFinset,{k}⟩

private theorem selected (he : Legal (live C) es) (s k : ℕ) :
    ∀ e ∈ es, (choice C es s k).row e.1 ∧ e.2 ∈ live (choice C es s k).cells := by
  intro e m
  obtain ⟨hi,hx⟩ := he e m
  refine ⟨?_,hx⟩
  rcases e with ⟨u|y,x⟩
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩))
  exact (show y ∈ live C from of_decide_eq_true hi)

private theorem fits_row (hd : 2 ≤ d) (hl : Admissible.stale d l)
    (hs : (windowChecker d).run l = some σ) (hc : C = σ.cells)
    (he : Legal (live C) es) (ha : applyRows (live C) σ.paths es = some D)
    (hm : (i,a,t) ∈ D) : keep (live C) i = true := by
  subst C
  obtain ⟨_,hg,hc,ht⟩ := Observe.graph hd hl hs
  obtain ⟨_,h⟩ := (initial hg.live (hc.subset hg.run) ht).after he ha
  exact ((h.tracks i a t).mp hm).1

private theorem part_eq
    (h : ∀ s k, Agree (choice C es s k) d (some B) (some D))
    (hb : ∀ i a t, (i,a,t) ∈ B → keep (live C) i = true)
    (hd : ∀ i a t, (i,a,t) ∈ D → keep (live C) i = true) :
    part (free d C) B = part (free d C) D := by
  ext ⟨i,a,t⟩
  rw [mem_part,mem_part]
  refine and_congr_left fun ha => ?_
  by_cases hi : keep (live C) i = true
  · let s := i.elim id (fun _ => 0)
    let k := t.getD 0
    have hr : (choice C es s k).row i := by
      cases i with
      | inl j => exact Finset.mem_insert_self _ _
      | inr y => exact (show y ∈ live C from of_decide_eq_true hi)
    have ht : (choice C es s k).tag t := by
      cases t with
      | none => trivial
      | some u => exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
    exact h s k i hr a ha t ht
  exact iff_of_false (mt (hb _ _ _) hi) (mt (hd _ _ _) hi)

/-- At depth at least two, let two successful inputs in `Admissible.stale d` have
the same ordered windows. If no common admissible continuation separates the inputs,
the responses agree on every legal request list on that window. -/
theorem answer_eq_of_window (hd : 2 ≤ d) (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hw : SameWindow d l r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ)
    (he : Legal (live σ.cells) es) :
    answer d σ.cells σ.paths es = answer d σ.cells τ.paths es := by
  have hc := hw.cells hd hl hr hs ht
  have h (s k : ℕ) : Agree (choice σ.cells es s k) d (applyRows (live σ.cells) σ.paths es)
      (applyRows (live σ.cells) τ.paths es) := by
    have p : Reach (choice σ.cells es s k) d l σ.paths σ :=
      ⟨⟨Finset.Subset.refl _,fun _ _ _ _ _ _ => Iff.rfl⟩,hd,hl,hs⟩
    have q : Reach (choice σ.cells es s k) d r τ.paths τ :=
      ⟨⟨hc.subset,fun _ _ _ _ _ _ => Iff.rfl⟩,hd,hr,ht⟩
    exact agree_of_window p q hw hn (selected he s k)
  unfold answer
  cases ha : applyRows (live σ.cells) σ.paths es <;>
    cases hb : applyRows (live σ.cells) τ.paths es <;> simp only [ha,hb] at h
  · rfl
  · exact False.elim (h 0 0)
  · exact False.elim (h 0 0)
  exact congrArg some (part_eq h (fun _ _ _ => fits_row hd hl hs rfl he ha)
    (fun _ _ _ => fits_row hd hr ht hc he hb))

/-- At depth at least two, successful inputs in `Admissible.stale d` with
the same futures and no distinguishing continuation give the same response
to every list of legal requests on their common window. -/
theorem answer_eq (hd : 2 ≤ d) (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hf : SameFutures (Admissible.stale d) l r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ)
    (he : Legal (live σ.cells) es) :
    answer d σ.cells σ.paths es = answer d σ.cells τ.paths es :=
  answer_eq_of_window hd hl hr ((sameFutures_stale_iff hl hr).mp hf).1 hn hs ht he

end IsolationMonitoring.Optimal.CC.Window.Query
