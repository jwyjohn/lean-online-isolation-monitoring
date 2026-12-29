module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowSize
public import Mathlib.Data.Finset.Max

/-!
# A finite code for the SER window checker

For each source and key, `State.front` stores the smallest lag of a child that reaches
the source from a retained row. The child of a version with lag `i + 1` has lag `i`.
`Inv.older` shows that each older retained row of the same key also reaches the source.

`Code` has a window array, a minimum lag array and a case for rejection.
`encode_inj` proves that the code determines the reached state on `SI.Within d K V S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Relation SI.Front

variable {d K V S i j : ℕ} {l l' : List (Arrival ℕ ℕ)} {σ τ : State} {c c' : Core}
  {x y : Version} {q : Src}

/-- The candidate child lags. The parent must be in the window and its row must reach `q`. -/
def State.lags (σ : State) (d k : ℕ) (q : Src) : Finset (Fin (d - 1)) :=
  Finset.univ.filter fun i =>
    ∃ p ∈ σ.slots, p.1.1 = k ∧ p.2 = i.val + 1 ∧ (p.1, q) ∈ σ.paths

/-- The least candidate lag for a key and source, if one exists. -/
def State.front (σ : State) (d k : ℕ) (q : Src) : Option (Fin (d - 1)) :=
  let s := σ.lags d k q
  if h : s.Nonempty then some (s.min' h) else none

/-- A path from the child of one version also gives a path from the child of each older
retained version of the key. The path uses the chain of writers. -/
theorem Inv.older (h : Inv d l σ c) (hx : (x, i + 1) ∈ σ.slots)
    (hy : (y, j + 1) ∈ σ.slots) (hk : x.1 = y.1) (hij : i ≤ j)
    (hp : (x, q) ∈ σ.paths) : (y, q) ∈ σ.paths := by
  obtain ⟨_, hq, hr⟩ := (h.paths x q).mp hp
  obtain ⟨u, v, hu, hv, hp⟩ := (h.model.reach x q).mp hr
  obtain ⟨i', he, hw⟩ := (h.target ((h.slots _ _).mp hx).2).mp hu
  obtain rfl := Nat.succ.inj he
  rw [hk] at hw
  have hy' := ((h.slots _ _).mp hy).2
  obtain ⟨_, hw'⟩ := writer_of_get hy'
  obtain ⟨t, ht⟩ := hw'.newer (Nat.le_succ j)
  have path := h.chains.path ht hw hij
  have hs : ReflTransGen (ofTrace l).toAbs.serGraph t u :=
    reflTransGen_closed
      (fun _ _ e => (AbsHistory.siGraph_le_transGen_serGraph _ _ e).to_reflTransGen) _ _ path
  exact (h.paths _ _).mpr ⟨State.mem_live.mpr ⟨_, hy⟩, hq, (h.model.reach _ _).mpr
    ⟨t, v, (h.target hy').mpr ⟨j, rfl, ht⟩, hv, hs.trans hp⟩⟩

/-- The minimum lag determines every path entry whose parent has positive lag. -/
theorem Inv.front_iff (h : Inv d l σ c) (hx : (x, i + 1) ∈ σ.slots) :
    (x, q) ∈ σ.paths ↔ ∃ j, σ.front d x.1 q = some j ∧ j.val ≤ i := by
  let s := σ.lags d x.1 q
  constructor
  · intro hp
    have hi := ((h.slots _ _).mp hx).1
    let z : Fin (d - 1) := ⟨i, by omega⟩
    have hz : z ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (x, i + 1), hx, rfl, rfl, hp⟩
    have hn : s.Nonempty := ⟨z, hz⟩
    exact ⟨s.min' hn, dite_eq_left hn, Finset.min'_le s z hz⟩
  · rintro ⟨j, hj, hji⟩
    have hj' : j ∈ s := by
      change (if hn : s.Nonempty then some (s.min' hn) else none) = some j at hj
      split at hj
      · rename_i hn
        rw [← Option.some.inj hj]
        exact Finset.min'_mem _ _
      · cases hj
    obtain ⟨⟨y, k⟩, hy, he, rfl, hp⟩ := (Finset.mem_filter.mp hj').2
    exact h.older hy hx he hji hp

/-- One value per key and lag, one minimum lag per source and key, or a violation. -/
abbrev Code (d K V S : ℕ) := Option ((Fin K × Fin d → Option (Fin V)) ×
  (Index d K S × Fin K → Option (Fin (d - 1))))

/-- Encode the windows and path minima. Use `none` for a violation. -/
def encode (d K V S : ℕ) (o : Option State) : Code d K V S :=
  o.map fun σ => (fun p => σ.cell V p.1 p.2, fun p => σ.front d p.2 (σ.source V p.1))

private theorem slots_sub (h : Inv d l σ c) (hn : NamesBelow S K V l)
    (he : encode d K V S (some σ) = encode d K V S (some τ)) : σ.slots ⊆ τ.slots := by
  rintro ⟨x, i⟩ hx
  obtain ⟨hk, hi, _⟩ := h.bounds hn hx
  obtain ⟨v, hv, hv'⟩ := h.cell hn hx
  have hw := congrFun (Prod.mk.inj (Option.some.inj he)).1 (⟨x.1, hk⟩, ⟨i, hi⟩)
  have ht := State.cell_mem (k := x.1) (i := i) (σ := τ) (hw.symm.trans hv)
  rw [hv'] at ht
  exact ht

private theorem source_eq (hs : σ.slots = τ.slots) (u : Index d K S) :
    σ.source V u = τ.source V u := by
  cases u with
  | inl => rfl
  | inr u => cases u <;> simp [State.source, State.name, State.cell, hs]

private theorem paths_sub (h : Inv d l σ c) (h' : Inv d l' τ c') (hn : NamesBelow S K V l)
    (hs : σ.slots = τ.slots) (he : encode d K V S (some σ) = encode d K V S (some τ)) :
    σ.paths ⊆ τ.paths := by
  rintro ⟨x, q⟩ hp
  obtain ⟨i, _, hx⟩ := h.path_slot hp
  obtain ⟨u, hu⟩ := h.source_index hn hp
  have hk := (h.bounds hn hx).1
  have hf := congrFun (Prod.mk.inj (Option.some.inj he)).2 (u, ⟨x.1, hk⟩)
  change σ.front d x.1 (σ.source V u) = τ.front d x.1 (τ.source V u) at hf
  rw [← source_eq hs, hu] at hf
  have hx' := hx
  rw [hs] at hx'
  rw [h'.front_iff hx', ← hf]
  exact (h.front_iff hx).mp hp

/-- Equal codes on two inputs in `SI.Within d K V S` give equal states. -/
theorem encode_inj (hl : SI.Within d K V S l) (hl' : SI.Within d K V S l')
    (he : encode d K V S ((checker d).run l) = encode d K V S ((checker d).run l')) :
    (checker d).run l = (checker d).run l' := by
  cases hr : (checker d).run l <;> cases ht : (checker d).run l' <;> rw [hr, ht] at he
  · cases he
  · cases he
  · rename_i σ τ
    obtain ⟨c, h⟩ := inv_run hl.1 hr
    obtain ⟨c', h'⟩ := inv_run hl'.1 ht
    have hs := Finset.Subset.antisymm (slots_sub h hl.2 he) (slots_sub h' hl'.2 he.symm)
    have hp := Finset.Subset.antisymm (paths_sub h h' hl.2 hs he)
      (paths_sub h' h hl'.2 hs.symm he.symm)
    exact congrArg some (congrArg₂ State.mk hs hp)

end IsolationMonitoring.Optimal.SER.Window
