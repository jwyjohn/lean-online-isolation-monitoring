module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCorrect
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Size of the SER windows and path table

The class `SI.Within d K V S` requires no blind overwrite, arrival staleness at most `d`
and bounded names. For positive `S`, `SI.Within d K V S` permits any number of arrivals.
For `S = 0`, only the empty input qualifies.

* `State.cell` gives the value at one key and lag within the value limit.
* `Index` names the sessions, the retained versions and one reader group per key.
* `Inv.path_slot` shows that only versions with a positive lag start a stored row.
* `state_size` bounds the numbers of entries of both finite sets in an accepted state.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History

variable {d K V S k i : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State} {c : Core}
  {x : Version} {q : Src}

/-- A session, a writer at a key and lag, or the group of the newest version of a key. -/
abbrev Index (d K S : ℕ) := Fin S ⊕ (Fin K × Fin d) ⊕ Fin K

/-- The first value below `V` stored with key `k` and lag `i`, if one exists. -/
def State.cell (σ : State) (V k i : ℕ) : Option (Fin V) :=
  (List.finRange V).find? fun v => decide (((k, v.val), i) ∈ σ.slots)

/-- The version at the specified key and lag. Use value zero for a missing cell. -/
def State.name (σ : State) (V k i : ℕ) : Version :=
  (k, ((σ.cell V k i).map Fin.val).getD 0)

/-- The source at an index. The writer and group indices use the window entries. -/
def State.source (σ : State) (V : ℕ) : Index d K S → Src
  | .inl s => .sess s
  | .inr (.inl (k, i)) => .ver (σ.name V k i)
  | .inr (.inr k) => .rg (σ.name V k 0)

/-- The window contains the value that a cell returns. -/
theorem State.cell_mem {v : Fin V} (he : σ.cell V k i = some v) :
    ((k, v.val), i) ∈ σ.slots :=
  of_decide_eq_true (List.find?_some
    (p := fun w : Fin V => decide (((k, w.val), i) ∈ σ.slots)) he)

namespace Inv

variable (h : Inv d l σ c)
include h

/-- Every row with a path starts at a retained version with a child. -/
theorem path_slot (hp : (x, q) ∈ σ.paths) :
    ∃ j, j < d - 1 ∧ (x, j + 1) ∈ σ.slots := by
  obtain ⟨hx, _, hr⟩ := (h.paths x q).mp hp
  obtain ⟨i, hi⟩ := State.mem_live.mp hx
  obtain ⟨u, _, hu, _⟩ := (h.model.reach x q).mp hr
  have hpos := (h.closed hi).mp ((h.model.closed x).mpr ⟨u, hu⟩)
  have hid := ((h.slots x i).mp hi).1
  cases i with
  | zero => omega
  | succ j => exact ⟨j, by omega, hi⟩

variable (hn : NamesBelow S K V l)
include hn

/-- All three coordinates of each stored entry satisfy the input limits. -/
theorem bounds (hx : (x, i) ∈ σ.slots) : x.1 < K ∧ i < d ∧ x.2 < V := by
  obtain ⟨hi, he⟩ := (h.slots x i).mp hx
  obtain ⟨a, ha, hw⟩ := Staleness.mem_versions.mp (List.mem_of_getElem? he)
  obtain ⟨hk, hv⟩ := hn.of_lastWrite ha hw
  exact ⟨hk, hi, hv⟩

/-- The window cell of each stored entry gives its value. -/
theorem cell (hx : (x, i) ∈ σ.slots) :
    ∃ v : Fin V, σ.cell V x.1 i = some v ∧ v.val = x.2 := by
  cases he : σ.cell V x.1 i with
  | none =>
    have hn' := List.find?_eq_none.mp he ⟨x.2, (h.bounds hn hx).2.2⟩ (List.mem_finRange _)
    simp [hx] at hn'
  | some v =>
    have hv := ((h.slots _ i).mp (State.cell_mem he)).2
    exact ⟨v, rfl, Option.some.inj (hv.symm.trans ((h.slots x i).mp hx).2)⟩

/-- The key and lag of each stored entry recover its version. -/
theorem name (hx : (x, i) ∈ σ.slots) : σ.name V x.1 i = x := by
  obtain ⟨v, he, hv⟩ := h.cell hn hx
  simp [State.name, he, hv]

/-- Every stored path ends at a source with an index. A group can occur only at lag zero. -/
theorem source_index (hp : (x, q) ∈ σ.paths) :
    ∃ u : Index d K S, σ.source V u = q := by
  obtain ⟨_, hq, hr⟩ := (h.paths x q).mp hp
  obtain ⟨_, t, _, ht, _⟩ := (h.model.reach x q).mp hr
  cases q with
  | sess s =>
    obtain ⟨a, ha, he, _⟩ := exists_arrival_of_mem_ofTrace ht.mem
    have hs : s < S := by rw [← ht.2, ← he]; exact (hn a ha).1
    exact ⟨.inl ⟨s, hs⟩, rfl⟩
  | ver y =>
    obtain ⟨j, hj⟩ := State.mem_live.mp (show y ∈ σ.live from of_decide_eq_true hq)
    obtain ⟨hk, hi, _⟩ := h.bounds hn hj
    exact ⟨.inr (.inl (⟨y.1, hk⟩, ⟨j, hi⟩)), congrArg Src.ver (h.name hn hj)⟩
  | rg y =>
    obtain ⟨j, hj⟩ := State.mem_live.mp (show y ∈ σ.live from of_decide_eq_true hq)
    have hzero : j = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      ht.1 ((h.model.closed y).mp ((h.closed hj).mpr hpos))
    subst j
    exact ⟨.inr (.inr ⟨y.1, (h.bounds hn hj).1⟩), congrArg Src.rg (h.name hn hj)⟩

end Inv

private theorem card_of_indices {α β : Type} [DecidableEq α] [Fintype β] {s : Finset α}
    (f : β → α) (h : ∀ x ∈ s, ∃ u, f u = x) : s.card ≤ Fintype.card β := by
  have hs : s ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨u, he⟩ := h x hx
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, he⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- On accepted inputs in `SI.Within d K V S`, there are at most `K * d` window entries.
The path table has at most `K * (d - 1) * (S + (K * d + K))` entries. -/
theorem state_size (hl : SI.Within d K V S l) (hr : (checker d).run l = some σ) :
    σ.slots.card ≤ K * d ∧ σ.paths.card ≤ K * (d - 1) * (S + (K * d + K)) := by
  obtain ⟨c, h⟩ := inv_run hl.1 hr
  constructor
  · let f := fun p : Fin K × Fin d => (σ.name V p.1 p.2, p.2.val)
    have hi : ∀ p ∈ σ.slots, ∃ u, f u = p := by
      rintro ⟨x, i⟩ hx
      obtain ⟨hk, hi, _⟩ := h.bounds hl.2 hx
      exact ⟨(⟨x.1, hk⟩, ⟨i, hi⟩), Prod.ext (h.name hl.2 hx) rfl⟩
    simpa using card_of_indices f hi
  · let f := fun p : (Fin K × Fin (d - 1)) × Index d K S =>
      (σ.name V p.1.1 (p.1.2.val + 1), σ.source V p.2)
    have hi : ∀ p ∈ σ.paths, ∃ u, f u = p := by
      rintro ⟨x, q⟩ hp
      obtain ⟨j, hj, hx⟩ := h.path_slot hp
      obtain ⟨u, hu⟩ := h.source_index hl.2 hp
      exact ⟨((⟨x.1, (h.bounds hl.2 hx).1⟩, ⟨j, hj⟩), u), Prod.ext (h.name hl.2 hx) hu⟩
    simpa [Index] using card_of_indices f hi

end IsolationMonitoring.Optimal.SER.Window
