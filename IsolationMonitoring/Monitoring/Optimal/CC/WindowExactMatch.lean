module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactChecker

/-!
# Marks preserved by probes for CC requests

A scope selects a window, a finite set of sessions and a finite set of keys.
Probe arrivals may use additional names. On the selected rows, sources and
tags, a read in a session with a copy of a row performs one request on that row.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys Projection

/-- A finite choice of cells, sessions and keys for a probe. -/
structure Scope where
  /-- The original window. -/
  cells : Finset Cell
  /-- The sessions used by the requests or the output test. -/
  sessions : Finset ℕ
  /-- Keys for output tags in addition to the keys of the window. -/
  extra : Finset ℕ

namespace Scope

/-- The keys of the window and any extra keys for the output. -/
def keys (F : Scope) := (live F.cells).image Prod.fst ∪ F.extra

/-- Select the specified sessions and the version rows of the window. -/
def row (F : Scope) : Index → Prop
  | .inl s => s ∈ F.sessions
  | .inr x => x ∈ live F.cells

/-- Select conflicts and the tags of the specified keys. -/
def tag (F : Scope) : Option ℕ → Prop
  | none => True
  | some k => k ∈ F.keys

/-- The selected marks of two rows agree. -/
def Same (F : Scope) (B : Table) (i : Index) (D : Table) (j : Index) : Prop :=
  ∀ a ∈ live F.cells, ∀ t, F.tag t → ((i,a,t) ∈ B ↔ (j,a,t) ∈ D)

/-- The window state keeps the original cells and agrees with the table on
each selected row, source and tag. -/
structure Matches (F : Scope) (B : Table) (σ : State) : Prop where
  /-- All original cells remain. -/
  cells : F.cells ⊆ σ.cells
  /-- The selected marks agree. -/
  rows : ∀ i, F.row i → F.Same B i σ.paths i

variable {F : Scope} {i j : Index} {a x : Version} {t : Option ℕ}
  {B D : Table} {σ : State} {A : Finset Version} {k : ℕ}

/-- Each key of a selected source is in the scope. -/
theorem key (ha : a ∈ live F.cells) : a.1 ∈ F.keys :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)

/-- Original sources remain live in a matching state. -/
theorem Matches.live_sub (h : F.Matches B σ) : live F.cells ⊆ live σ.cells :=
  Finset.image_mono _ h.cells

/-- The row of each selected version stays live if all selected sources do. -/
theorem kept (hi : F.row i) (hs : live F.cells ⊆ A) : keep A i = true := by
  cases i with
  | inl => rfl
  | inr y => exact decide_eq_true (hs hi)

/-- A tag that can produce a selected mark has a selected key. -/
theorem key_of_tag {p : Prop} (ha : a ∈ live F.cells) (ht : F.tag t)
    (hk : Tag a t k p) : k ∈ F.keys := by
  rcases hk with rfl | ⟨_,rfl,_⟩
  · exact ht
  exact key ha

private theorem same_incoming (h : F.Matches B σ) (hp : F.Same B i σ.paths j)
    (hx : x ∈ live F.cells) (ha : a ∈ live F.cells) :
    a ∈ incoming B (live F.cells) (lookup B i) x ↔
      a ∈ incoming σ.paths (live σ.cells) (lookup σ.paths j) x := by
  simp only [incoming,Finset.mem_filter,mem_lookup,ha,h.live_sub ha,true_and]
  rw [hp a ha (some x.1) (key hx),h.rows (.inr x) hx a ha (some x.1) (key hx)]

/-- A read from a copy of the request row gives the same spread on the
selected marks as the request. -/
theorem same_spread (h : F.Matches B σ) (hp : F.Same B i σ.paths j)
    (hx : x ∈ live F.cells) {r : Index} (hr : F.row r) :
    F.Same (spread B (incoming B (live F.cells) (lookup B i) x) x) r
      (spread σ.paths (incoming σ.paths (live σ.cells) (lookup σ.paths j) x) x) r := by
  intro a ha t ht
  rw [mem_spread,mem_spread,h.rows r hr a ha t ht,same_incoming h hp hx ha]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun k => ?_))
  exact and_congr_left fun hk => h.rows r hr x hx (some k) (key_of_tag ha ht hk)

end Scope

end IsolationMonitoring.Optimal.CC.Window.Query
