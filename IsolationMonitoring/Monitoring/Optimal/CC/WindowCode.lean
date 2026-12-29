module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCorrect
public import IsolationMonitoring.Monitoring.Optimal.Size
public import Mathlib.Data.List.FinRange

/-!
# A finite code for the CC window checker

`fits_run` bounds the names and lags of every entry after a successful run.
`encode` stores a value for each key and lag in use. It uses these positions as indices
in a Boolean table of path marks. Each row has one bit per position and target key and
one more bit per position for the cycle test. `encode_inj` proves that equal codes give
equal states within the bounds.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys Staleness

/-- The cells have bounded names and lags and a unique value per key and lag.
All marks refer to bounded names or versions in the window. -/
structure Fits (d K V S : ℕ) (σ : State) : Prop where
  /-- The bounds and uniqueness for one cell. -/
  cell : ∀ {k i v}, ((k, v), i) ∈ σ.cells → k < K ∧ i < d ∧ v < V ∧
    ∀ w, ((k, w), i) ∈ σ.cells → v = w
  /-- The bounds on row indices, sources and tags. -/
  path : ∀ {j a t}, (j, a, t) ∈ σ.paths →
    (match j with
     | .inl s => s < S
     | .inr x => x ∈ σ.cells.image Prod.fst) ∧
    a ∈ σ.cells.image Prod.fst ∧ ∀ k ∈ t, k < K

variable {d K V S k i v : ℕ} {σ τ : State} {l : List (Arrival ℕ ℕ)} {x : Version}

/-- On inputs with bounded names and arrival staleness at most `d`, each successful run
gives a state within the bounds. -/
theorem fits_run (hw : Admissible.stale d l) (hn : NamesBelow S K V l)
    (hs : (windowChecker d).run l = some σ) : Fits d K V S σ := by
  by_cases hd : d ≤ 1
  · rw [run_small hd] at hs
    obtain rfl := Option.some.inj hs
    constructor <;> simp [State.empty]
  have h := sim_run (by omega) hw
  rw [hs] at h
  cases he : checker.run l with
  | none => rw [he] at h; exact False.elim h
  | some g =>
    rw [he, Sim] at h
    obtain ⟨hc, ht⟩ := h
    have hg := inv_run hw.1.noLateWriter he
    constructor
    · intro k i v hm
      obtain ⟨hi, hv⟩ := (hc (k, v) i).mp hm
      obtain ⟨a, ha, ha'⟩ := mem_versions.mp (List.mem_of_getElem? hv)
      obtain ⟨hk, hval⟩ := hn.of_lastWrite ha ha'
      exact ⟨hk, hi, hval, fun w hw' => Option.some.inj
        (hv.symm.trans ((hc (k, w) i).mp hw').2)⟩
    · intro j a t hm
      obtain ⟨hj, ha, y, hy, _, htag⟩ := (ht j a t).mp hm
      refine ⟨?_, ha, ?_⟩
      · cases j with
        | inl s =>
          obtain ⟨b, hb, rfl⟩ := hg.sess_used hy
          exact (hn b hb).1
        | inr z => exact of_decide_eq_true hj
      · intro k hk
        obtain ⟨b, hb, hb'⟩ := (vers_run he y).mp (frontier_mem hg hy)
        have hkey := (hn.of_lastWrite hb hb').1
        rcases htag with rfl | ⟨rfl, _⟩
        · obtain rfl : y.1 = k := Option.some.inj hk
          exact hkey
        · cases hk

/-- A window position given by a key and a lag. -/
abbrev Slot (d K : ℕ) := Fin K × Fin d

/-- A row index given by a session number or a window position. -/
abbrev Address (d K S : ℕ) := Fin S ⊕ Slot d K

/-- One optional value per window position and one bit per row, source and tag. -/
abbrev Code (d K V S : ℕ) := (Slot d K → Option (Fin V)) ×
  (Address d K S × Slot d K × Option (Fin K) → Bool)

/-- Read a bounded value from a window position. -/
def value (V : ℕ) (σ : State) (p : Slot d K) : Option (Fin V) :=
  (List.finRange V).find? fun v => decide (((p.1.val, v.val), p.2.val) ∈ σ.cells)

/-- The version at a window position, if the position has a value. -/
def version (V : ℕ) (σ : State) (p : Slot d K) : Option Version :=
  (value V σ p).map fun v => (p.1.val, v.val)

/-- A session address always gives its row index. A version address gives a row index
only if its position contains a value. -/
def index (V : ℕ) (σ : State) : Address d K S → Option Index
  | .inl s => some (.inl s.val)
  | .inr p => (version V σ p).map Sum.inr

/-- Encode the cells by position. Use the same positions for each occurrence of a version
in the table of marks. -/
def encode (d K V S : ℕ) (σ : State) : Code d K V S :=
  (value V σ, fun p => decide (∃ j ∈ index V σ p.1, ∃ a ∈ version V σ p.2.1,
    (j, a, p.2.2.map Fin.val) ∈ σ.paths))

theorem mem_value {p : Slot d K} {w : Fin V} (he : value V σ p = some w) :
    ((p.1.val, w.val), p.2.val) ∈ σ.cells := by
  unfold value at he
  have h := List.find?_some he
  exact of_decide_eq_true h

theorem Fits.slot (h : Fits d K V S σ) (hm : ((k, v), i) ∈ σ.cells) :
    ∃ (p : Slot d K) (w : Fin V),
      p.1.val = k ∧ p.2.val = i ∧ w.val = v ∧ value V σ p = some w := by
  obtain ⟨hk, hi, hv, hu⟩ := h.cell hm
  let p : Slot d K := (⟨k, hk⟩, ⟨i, hi⟩)
  have he : (value V σ p).isSome := by
    rw [value, List.find?_isSome]
    exact ⟨⟨v, hv⟩, List.mem_finRange _, decide_eq_true hm⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he
  exact ⟨p, w, rfl, rfl, (hu _ (mem_value hw)).symm, hw⟩

theorem Fits.version (h : Fits d K V S σ) (hx : x ∈ σ.cells.image Prod.fst) :
    ∃ p : Slot d K, version V σ p = some x := by
  obtain ⟨⟨⟨k, v⟩, i⟩, hm, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨p, w, hk, _, hv, he⟩ := h.slot hm
  exact ⟨p, by simp [Window.version, he, hk, hv]⟩

theorem Fits.cells_subset (h : Fits d K V S σ) (he : encode d K V S σ = encode d K V S τ) :
    σ.cells ⊆ τ.cells := by
  rintro ⟨⟨k, v⟩, i⟩ hm
  obtain ⟨p, w, rfl, rfl, rfl, hw⟩ := h.slot hm
  exact mem_value ((congrFun (congrArg Prod.fst he) p).symm.trans hw)

theorem Fits.paths_subset (h : Fits d K V S σ) (he : encode d K V S σ = encode d K V S τ)
    (hc : σ.cells = τ.cells) : σ.paths ⊆ τ.paths := by
  rintro ⟨j, a, t⟩ hm
  obtain ⟨hj, ha, ht⟩ := h.path hm
  obtain ⟨p, hp⟩ := h.version ha
  have hrow : ∃ u : Address d K S, index V σ u = some j := by
    cases j with
    | inl s => exact ⟨.inl ⟨s, hj⟩, rfl⟩
    | inr x =>
      obtain ⟨q, hq⟩ := h.version hj
      exact ⟨.inr q, by simp [index, hq]⟩
  obtain ⟨u, hu⟩ := hrow
  have htag : ∃ z : Option (Fin K), z.map Fin.val = t := by
    cases t with
    | none => exact ⟨none, rfl⟩
    | some k => exact ⟨some ⟨k, ht k rfl⟩, rfl⟩
  obtain ⟨z, hz⟩ := htag
  have ev : @Window.version d K V σ = @Window.version d K V τ := by
    funext q
    simp [Window.version, value, hc]
  have ei : @index d K S V σ = @index d K S V τ := by
    funext j
    cases j <;> simp [index, ev]
  have e := congrFun (congrArg Prod.snd he) (u, p, z)
  simpa [encode, ← ei, ← ev, hu, hp, hz, hm] using e

/-- On states within the bounds, the two arrays determine the state. -/
theorem encode_inj (h : Fits d K V S σ) (h' : Fits d K V S τ)
    (he : encode d K V S σ = encode d K V S τ) : σ = τ := by
  have hc := Finset.Subset.antisymm (h.cells_subset he) (h'.cells_subset he.symm)
  have hp := Finset.Subset.antisymm (h.paths_subset he hc) (h'.paths_subset he.symm hc.symm)
  cases σ
  cases τ
  exact congrArg₂ State.mk hc hp

end IsolationMonitoring.Optimal.CC.Window
