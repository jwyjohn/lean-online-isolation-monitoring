module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.SER.Correct
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowPorts
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontVersions

/-!
# The data retained by the SER window checker

`Inv` relates the windows and the retained paths to the input and to the full SER port
state. `Inv.target` identifies a child with the writer at the next smaller lag.
`Inv.agreement` gives agreement on the retained versions and the new writes.
`Inv.step` uses the staleness bound to restrict the port test to these versions.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible SI.Front

/-- The windows give exactly the versions at lags below `d`. The stored paths are the
paths of the full port state restricted to the retained endpoints. -/
structure Inv (d : ℕ) (l : List (Arrival ℕ ℕ)) (σ : State) (c : Core) : Prop where
  model : Model (ofTrace l) c
  chains : Chains l
  slots : ∀ x i, (x, i) ∈ σ.slots ↔ i < d ∧ (Staleness.versions l x.1)[i]? = some x.2
  paths : ∀ x q, (x, q) ∈ σ.paths ↔
    x ∈ σ.live ∧ active σ.live q = true ∧ c.reach x q = true

variable {d i : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {σ : State} {c : Core}
  {x : Version} {q : Src} {t : TxnId}

namespace Inv

variable (h : Inv d l σ c)
include h

/-- The child of a version with lag `i` is the writer at lag `j` with `i = j + 1`. -/
theorem target (hx : (Staleness.versions l x.1)[i]? = some x.2) :
    Target (ofTrace l) x t ↔ ∃ j, i = j + 1 ∧ Writer l x.1 j t := by
  have hs := writer?_ofTrace_isSome_iff.mpr
    (Staleness.mem_versions.mp (List.mem_of_getElem? hx))
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hv : Writer l x.1 i w := ⟨x.2, hx, hw⟩
  rw [← h.chains hv]
  refine ⟨fun ht => ht.child hw, fun ht => ?_⟩
  obtain ⟨v, hr, hw'⟩ := mem_toAbs_reads.mp ht.1
  obtain rfl : x.2 = v :=
    Option.some.inj ((lastWrite_of_writer? hw).symm.trans (lastWrite_of_writer? hw'))
  exact ⟨⟨hs, hr⟩, ht.2⟩

/-- The full port state knows each version in the windows. -/
theorem known (hx : x ∈ σ.live) : c.known x = true := by
  obtain ⟨i, hi⟩ := State.mem_live.mp hx
  exact (h.model.known x).mpr (writer?_ofTrace_isSome_iff.mpr (Staleness.mem_versions.mp
    (List.mem_of_getElem? ((h.slots x i).mp hi).2)))

/-- A retained version has a child exactly when it has positive lag. -/
theorem closed (hx : (x, i) ∈ σ.slots) : c.closed x = true ↔ 0 < i := by
  have hv := ((h.slots x i).mp hx).2
  rw [h.model.closed]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨j, rfl, _⟩ := (h.target hv).mp ht
    exact Nat.succ_pos _
  · intro hi
    obtain ⟨w, hw⟩ := writer_of_get hv
    obtain ⟨u, hu⟩ := hw.newer (Nat.sub_le i 1)
    exact ⟨u, (h.target hv).mpr ⟨i - 1, by omega, hu⟩⟩

/-- The window update shifts exactly the entries of keys with a last write. -/
theorem next_slots (a : Arrival ℕ ℕ) (x : Version) (i : ℕ) :
    (x, i) ∈ σ.next d a ↔
      i < d ∧ (Staleness.versions (l ++ [a]) x.1)[i]? = some x.2 := by
  rw [State.mem_next, Staleness.versions_concat]
  refine and_congr_right fun hi => ?_
  cases e : a.txn.lastWrite x.1 with
  | none => simp [Txn.lastWrite_eq_none.mp e, h.slots, hi]
  | some v =>
    have hw := Txn.writes_of_lastWrite e
    cases i with
    | zero => simp [hw]
    | succ i => simp [hw, h.slots, show i < d by omega]

variable (ha : updateStale d (l ++ [a]))
include ha

/-- Each external read in the next admissible arrival uses a retained version. -/
theorem reads (x : Version) (hx : x ∈ a.txn.extReads) : x ∈ σ.live := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ((Staleness.fresh_concat.mp ha.2).2 x hx)
  have hid := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt hid] at hi
  exact State.mem_live.mpr ⟨i, (h.slots x i).mpr ⟨hid, hi⟩⟩

/-- Of the retained versions and new writes, only retained versions can have old writers. -/
theorem old_live (hx : x ∈ σ.live ∪ Core.lastWrites a.txn) (hk : c.known x = true) :
    x ∈ σ.live := by
  refine (Finset.mem_union.mp hx).resolve_right fun hw => ?_
  obtain ⟨b, hb, he⟩ := writer?_ofTrace_isSome_iff.mp ((h.model.known x).mp hk)
  exact (differentiated_ofTrace_concat_iff.mp ha.1.writerFirst.1).2 b hb _ _ he
    (Core.mem_lastWrites.mp hw)

/-- Old endpoints in the next window are still available. New writes have no old paths. -/
theorem agreement : Agreement (σ.live ∪ Core.lastWrites a.txn) σ.ports c where
  known x hx := by
    rw [Bool.eq_iff_iff, Core.known, decide_eq_true_eq]
    exact ⟨h.known, h.old_live ha hx⟩
  closed x hx := by
    rw [Bool.eq_iff_iff, State.closed_iff]
    constructor
    · rintro ⟨i, hi, hp⟩
      exact (h.closed hi).mpr hp
    · intro hc
      obtain ⟨i, hi⟩ := State.mem_live.mp (h.old_live ha hx (h.model.closed_known hc))
      exact ⟨i, hi, (h.closed hi).mp hc⟩
  reach x hx q hq := by
    rw [Bool.eq_iff_iff, Core.reach, decide_eq_true_eq]
    change (x, q) ∈ σ.paths ↔ _
    rw [h.paths]
    refine ⟨fun hr => hr.2.2, fun hr => ?_⟩
    obtain ⟨u, v, hu, hv, _⟩ := (h.model.reach x q).mp hr
    refine ⟨h.old_live ha hx ((h.model.known x).mpr hu.1.1), ?_, hr⟩
    cases q with
    | sess => rfl
    | ver y =>
      exact decide_eq_true (h.old_live ha (of_decide_eq_true hq)
        ((h.model.known y).mpr (Option.isSome_iff_exists.mpr ⟨v, hv⟩)))
    | rg y =>
      have hk := hv.2.elim (fun hw => Option.isSome_iff_exists.mpr ⟨v, hw⟩) fun hy => hy.1
      exact decide_eq_true (h.old_live ha (of_decide_eq_true hq) ((h.model.known y).mpr hk))

/-- On an extension in `updateStale d`, the window step gives the full step followed by
restriction to the new windows. -/
theorem step : σ.step d a = (c.step a).map (State.trim (σ.next d a)) := by
  apply (h.agreement ha).step (fun x hx => Finset.mem_union_left _ (h.reads ha x hx))
  intro x hx
  obtain ⟨⟨y, i⟩, hy, rfl⟩ := Finset.mem_image.mp hx
  rcases (State.mem_next.mp hy).2 with ⟨hw, _⟩ | ⟨j, hj, _⟩
  · exact Finset.mem_union_right _ (Core.mem_lastWrites.mpr hw)
  · exact Finset.mem_union_left _ (State.mem_live.mpr ⟨j, hj⟩)

end Inv

end IsolationMonitoring.Optimal.SER.Window
