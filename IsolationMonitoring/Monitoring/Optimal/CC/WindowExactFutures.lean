module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowObserve

/-!
# Admissible continuations of a CC window input

On `Admissible.stale d`, a write tests whether the key already has the value
among its versions. Reads after fresh writes determine the ordered window.
`sameFutures_stale_iff` proves that these sets and ordered windows determine
all admissible continuations. Session indices do not enter the criterion.

`SameWindow` compares only the last `d` versions of each key, in order.
Appending the same arrivals preserves this relation.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys OnlineChecker Staleness

/-- For every key the last `d` versions agree, with the newest version first. -/
def SameWindow (d : ℕ) (l r : List (Arrival ℕ ℕ)) : Prop :=
  ∀ k, (versions l k).take d = (versions r k).take d

variable {d : ℕ} {l r : List (Arrival ℕ ℕ)} {C D : Finset Cell}

private theorem exists_recent (d : ℕ) (l : List (Arrival ℕ ℕ)) : ∃ C, Recent d l C := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨∅, by simp [Recent]⟩
  | append_singleton l a ih =>
    obtain ⟨C, h⟩ := ih
    exact ⟨_, h.slide a⟩

private theorem slot_iff (hc : Recent d l C) (k v i : ℕ) :
    ((k, v), i) ∈ C ↔ ((versions l k).take d)[i]? = some v := by
  rw [hc, List.getElem?_take]
  split <;> simp_all

/-- For two tables that satisfy `Recent` at depth `d`, the tables agree exactly when
the ordered windows of the two inputs agree. -/
theorem sameWindow_iff_cells (hc : Recent d l C) (he : Recent d r D) :
    SameWindow d l r ↔ C = D := by
  constructor
  · intro h
    ext ⟨⟨k, v⟩, i⟩
    rw [slot_iff hc, slot_iff he, h k]
  rintro rfl k
  exact List.ext_getElem? fun i =>
    Option.ext fun v => (slot_iff hc k v i).symm.trans (slot_iff he k v i)

/-- Equal ordered windows give equal cells after successful window runs
on two inputs in `Admissible.stale d` at depth at least two. -/
theorem SameWindow.cells {σ τ : State} (h : SameWindow d l r) (hd : 2 ≤ d)
    (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ) :
    σ.cells = τ.cells := by
  obtain ⟨_, _, hc, _⟩ := Observe.graph hd hl hs
  obtain ⟨_, _, he, _⟩ := Observe.graph hd hr ht
  exact (sameWindow_iff_cells hc he).mp h

/-- Appending the same list of arrivals preserves equality of the ordered windows. -/
theorem SameWindow.append (h : SameWindow d l r) (w : List (Arrival ℕ ℕ)) :
    SameWindow d (l ++ w) (r ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    obtain ⟨C, hc⟩ := exists_recent d (l ++ w)
    obtain ⟨D, he⟩ := exists_recent d (r ++ w)
    rw [← List.append_assoc, ← List.append_assoc]
    exact (sameWindow_iff_cells (hc.slide a) (he.slide a)).mpr
      (congrArg (fun s => slide d s a.txn) ((sameWindow_iff_cells hc he).mp ih))

private theorem write_iff (hl : Admissible.stale d l) (k v : ℕ) :
    Admissible.stale d (l ++ [writeAt 0 (k, v)]) ↔ v ∉ versions l k := by
  constructor
  · intro h m
    obtain ⟨a, ha, hw⟩ := mem_versions.mp m
    exact (differentiated_ofTrace_concat_iff.mp h.1.1).2 a ha k v hw
      (Txn.mem_writes.mp (show (k, v) ∈ (writeAt 0 (k, v)).txn.writes by simp))
  intro h
  refine Admissible.stale_iff.mpr ⟨differentiated_ofTrace_concat_iff.mpr ⟨hl.1.1, ?_⟩,
    intConsistent_ofTrace_concat_iff.mpr ⟨hl.1.2.1, rfl⟩, fresh_concat.mpr ⟨hl.2, by simp⟩⟩
  intro a ha x y hw hw'
  have hm : (x, y) ∈ (writeAt 0 (k, v)).txn.writes := Txn.mem_writes.mpr hw'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp (writes_writeAt _ _ ▸ hm))
  exact h (mem_versions.mpr ⟨a, ha, hw⟩)

/-- Two inputs in `Admissible.stale d` admit the same continuations exactly when
their ordered windows agree and each key has the same set of versions.
Each version is the last write of its key in one arrival. -/
theorem sameFutures_stale_iff (hl : Admissible.stale d l) (hr : Admissible.stale d r) :
    SameFutures (Admissible.stale d) l r ↔
      SameWindow d l r ∧ ∀ k v, v ∈ versions l k ↔ v ∈ versions r k := by
  constructor
  · intro hf
    obtain ⟨_, hc⟩ := exists_recent d l
    obtain ⟨_, he⟩ := exists_recent d r
    refine ⟨(sameWindow_iff_cells hc he).mpr (cells_of_futures hl hf hc he), ?_⟩
    intro k v
    exact not_iff_not.mp ((write_iff hl k v).symm.trans ((hf _).trans (write_iff hr k v)))
  rintro ⟨hw, hv⟩
  have h := sameFutures_writerFirst_of_lastWrite hl.1 hr.1 fun k v =>
    mem_versions.symm.trans ((hv k v).trans mem_versions)
  refine h.and_of_step hl.2 hr.2 (SameWindow d) hw ?_
  intro p q a he hf
  refine ⟨he.append [a], ?_⟩
  rw [fresh_concat, fresh_concat, hf]
  unfold SameWindow at he
  simp only [he]

end IsolationMonitoring.Optimal.CC.Window
