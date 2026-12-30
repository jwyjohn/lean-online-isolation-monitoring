module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowBits
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# A shorter code when all versions fit in the CC window

For each row and version, the tag of the version's own key gives membership in
the frontier. In the row of a version, the tag of its key gives the sources that
reach its writer. If all versions fit, these two tables determine every path mark.

`compactEncode` reads both tables from the window state. It also stores the value
at each position. `usesBits_compact` bounds the code size when the value limit is
the window size. The checker keeps its original state. For comparisons across
window sizes, `retainingChecker` uses the same step with room for all versions.
For `2 ≤ d`, `run_retaining` gives equal states on `Admissible.stale d`
with `NamesBelow S K d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Staleness

variable {d K V S : ℕ} {l : List (Arrival ℕ ℕ)} {σ τ : State} {g : Graph}
  {i : Index} {a y : Version}

/-- A mark is present exactly when a version `y` satisfies the two mark tests
and `Tag`. The first test checks frontier membership. The second checks the path
to the writer of `y`. The separate predicate `Fits` supplies the cell conditions. -/
def Recoverable (σ : State) : Prop :=
  ∀ i a t, (i, a, t) ∈ σ.paths ↔ ∃ y : Version, (i, y, some y.1) ∈ σ.paths ∧
    (.inr y, a, some y.1) ∈ σ.paths ∧ Tag a t y.1 (y ≠ a)

private theorem frontier_own {H : History ℕ ℕ} (hg : Inv H g) :
    Hits g.le (frontier g i) y (some y.1) ↔ y ∈ frontier g i := by
  rw [hits_key]
  constructor
  · rintro ⟨z, hz, hk, he⟩
    cases i with
    | inl s => exact (hg.sess s).down hg hz hk he
    | inr x => exact (hg.past x).down hg hz hk he
  · exact fun hy => ⟨y, hy, rfl, hg.refl (frontier_mem hg hy)⟩

private theorem recover {H : History ℕ ℕ} (hg : Inv H g)
    (ht : Tracks g g.vers g.le σ.paths) : Recoverable σ := by
  intro i a t
  rw [ht]
  constructor
  · rintro ⟨hi, ha, y, hy, he, hk⟩
    have hv := frontier_mem hg hy
    refine ⟨y, (ht _ _ _).mpr ⟨hi, hv, (frontier_own hg).mpr hy⟩,
      (ht _ _ _).mpr ⟨by simp [keep, hv], ha, ?_⟩, hk⟩
    exact (hits_past hg (extends_old hg) hv).mpr he
  · rintro ⟨y, hy, he, hk⟩
    obtain ⟨hi, hv, hy⟩ := (ht _ _ _).mp hy
    obtain ⟨_, ha, he⟩ := (ht _ _ _).mp he
    exact ⟨hi, ha, y, (frontier_own hg).mp hy, (hits_past hg (extends_old hg) hv).mp he, hk⟩

/-- If each key has at most `d` versions, each state after a successful run on
`Admissible.stale d` satisfies the recovery rule for all tags. -/
theorem recoverable_run (hw : Admissible.stale d l)
    (hlen : ∀ k, (versions l k).length ≤ d)
    (hs : (windowChecker d).run l = some σ) : Recoverable σ := by
  by_cases hd : d ≤ 1
  · rw [run_small hd] at hs
    obtain rfl := Option.some.inj hs
    simp [Recoverable, State.empty]
  have h := sim_run (by omega) hw
  rw [hs] at h
  cases he : checker.run l with
  | none => rw [he] at h; exact False.elim h
  | some g =>
    rw [he, Sim] at h
    obtain ⟨hc, ht⟩ := h
    have hall : σ.cells.image Prod.fst = g.vers := by
      ext x
      rw [hc.mem, List.take_of_length_le (hlen _), mem_versions, vers_run he]
    rw [hall] at ht
    exact recover (inv_run hw.1.noLateWriter he) ht

/-- A value array, a frontier matrix and a writer order matrix. -/
abbrev CompactCode (d K V S : ℕ) :=
  (Slot d K → Option (Fin V)) × (Address d K S × Slot d K → Bool) ×
    (Slot d K × Slot d K → Bool)

/-- Store the values and only the key tags that determine the two matrices. -/
def compactEncode (d K V S : ℕ) (σ : State) : CompactCode d K V S :=
  ⟨value V σ,
    fun p => decide (∃ i ∈ index V σ p.1, ∃ y ∈ version V σ p.2,
      (i, y, some y.1) ∈ σ.paths),
    fun p => decide (∃ y ∈ version V σ p.1, ∃ a ∈ version V σ p.2,
      (.inr y, a, some y.1) ∈ σ.paths)⟩

/-- If `σ` fits the depth and name limits and both value arrays agree at depth
`d` and limits `K,V`, then each cell of `σ` is a cell of `τ`. -/
theorem cells_subset (h : Fits d K V S σ)
    (he : @value d K V σ = @value d K V τ) : σ.cells ⊆ τ.cells := by
  rintro ⟨⟨k, v⟩, j⟩ hm
  obtain ⟨p, w, rfl, rfl, rfl, hw⟩ := h.slot hm
  exact mem_value ((congrFun he p).symm.trans hw)

private theorem paths_subset (h : Fits d K V S σ) (hr : Recoverable σ)
    (hr' : Recoverable τ) (hc : σ.cells = τ.cells)
    (he : compactEncode d K V S σ = compactEncode d K V S τ) : σ.paths ⊆ τ.paths := by
  rintro ⟨i, a, t⟩ hm
  obtain ⟨hi, ha, _⟩ := h.path hm
  obtain ⟨y, hy, ho, ht⟩ := (hr _ _ _).mp hm
  obtain ⟨p, hp⟩ := h.version ha
  obtain ⟨q, hq⟩ := h.version (h.path hy).2.1
  have hu : ∃ u : Address d K S, index V σ u = some i := by
    cases i with
    | inl s => exact ⟨.inl ⟨s, hi⟩, rfl⟩
    | inr x =>
      obtain ⟨w, hw⟩ := h.version hi
      exact ⟨.inr w, by simp [index, hw]⟩
  obtain ⟨u, hu⟩ := hu
  have ev : @version d K V σ = @version d K V τ := by
    funext w
    simp [version, value, hc]
  have ei : @index d K S V σ = @index d K S V τ := by
    funext j
    cases j <;> simp [index, ev]
  refine (hr' _ _ _).mpr ⟨y, ?_, ?_, ht⟩
  · have e := congrFun (congrArg (fun z => z.2.1) he) (u, q)
    simpa [compactEncode, ← ei, ← ev, hu, hq, hy] using e
  · have e := congrFun (congrArg (fun z => z.2.2) he) (q, p)
    simpa [compactEncode, ← ev, hp, hq, ho] using e

/-- The compact code determines each state within the limits that satisfies the
recovery rule. This includes both the cells and all marks of the original state. -/
theorem compactEncode_inj (h : Fits d K V S σ) (h' : Fits d K V S τ)
    (hr : Recoverable σ) (hr' : Recoverable τ)
    (he : compactEncode d K V S σ = compactEncode d K V S τ) : σ = τ := by
  have ev := congrArg Prod.fst he
  have hc := Finset.Subset.antisymm (cells_subset h ev) (cells_subset h' ev.symm)
  have hp := Finset.Subset.antisymm (paths_subset h hr hr' hc he)
    (paths_subset h' hr' hr hc.symm he.symm)
  cases σ
  cases τ
  exact congrArg₂ State.mk hc hp

/-- Bits for the value array, both matrices and the violation state. -/
def compactBits (d K V S : ℕ) : ℕ :=
  K * d * Nat.clog 2 (V + 1) + (S + 2 * (K * d)) * (K * d) + 1

/-- Each position has an optional value. Each frontier row and each row of
the writer order has one bit per position. -/
theorem card_compactCode (d K V S : ℕ) :
    Fintype.card (Option (CompactCode d K V S)) =
      (V + 1) ^ (K * d) * 2 ^ ((S + 2 * (K * d)) * (K * d)) + 1 := by
  simp only [CompactCode, Address, Slot, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum, ← Nat.pow_add]
  rw [show (S + K * d) * (K * d) + K * d * (K * d) =
    (S + 2 * (K * d)) * (K * d) by ring]

private theorem card_le (d K V S : ℕ) :
    Fintype.card (Option (CompactCode d K V S)) ≤ 2 ^ compactBits d K V S := by
  have hv : (V + 1) ^ (K * d) ≤ 2 ^ (K * d * Nat.clog 2 (V + 1)) := by
    rw [Nat.mul_comm (K * d), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have h := Nat.mul_le_mul_right (2 ^ ((S + 2 * (K * d)) * (K * d))) hv
  rw [← Nat.pow_add] at h
  rw [card_compactCode, compactBits, Nat.pow_succ]
  have := Nat.two_pow_pos (K * d * Nat.clog 2 (V + 1) + (S + 2 * (K * d)) * (K * d))
  omega

private theorem fits_length {n : ℕ} (hw : Admissible.stale d l) (hn : NamesBelow S K V l)
    (hl : ∀ k, (versions l k).length ≤ n) (hs : (windowChecker d).run l = some σ) :
    Fits n K V S σ := by
  have h := fits_run hw hn hs
  refine ⟨?_, h.path⟩
  intro k j v hm
  refine ⟨(h.cell hm).1, ?_, (h.cell hm).2.2⟩
  by_cases hd : d ≤ 1
  · rw [run_small hd] at hs
    obtain rfl := Option.some.inj hs
    simp [State.empty] at hm
  have ht := sim_run (by omega) hw
  rw [hs] at ht
  cases he : checker.run l with
  | none => rw [he] at ht; exact False.elim ht
  | some g =>
    rw [he, Sim] at ht
    exact (List.getElem?_eq_some_iff.mp ((ht.1 (k, v) j).mp hm).2).1.trans_le (hl k)

private theorem compact_of_length (d K V S n : ℕ) (hnd : n ≤ d) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l ∧
      ∀ k, (versions l k).length ≤ n) (compactBits n K V S) := by
  have hc := card_le n K V S
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun o => e (Option.map (compactEncode n K V S) o), ?_⟩
  rintro l l' ⟨hw, hn, hl⟩ ⟨hw', hn', hl'⟩ he
  have h := e.injective he
  cases hs : (windowChecker d).run l <;> cases ht : (windowChecker d).run l' <;>
    rw [hs, ht] at h
  · cases h
  · cases h
  · exact congrArg some (compactEncode_inj (fits_length hw hn hl hs)
      (fits_length hw' hn' hl' ht) (recoverable_run hw (fun k => (hl k).trans hnd) hs)
      (recoverable_run hw' (fun k => (hl' k).trans hnd) ht) (Option.some.inj h))

/-- On inputs in `Admissible.stale d` with `NamesBelow S K V` and at most `d`
versions of each key, the original window states have a code of `compactBits d K V S`
bits. The number of arrivals has no effect on the bound. -/
theorem usesBits_all_versions (d K V S : ℕ) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l ∧
      ∀ k, (versions l k).length ≤ d) (compactBits d K V S) :=
  compact_of_length d K V S d le_rfl

private theorem length_le_values (hd : (ofTrace l).Differentiated)
    (hn : NamesBelow S K V l) (k : ℕ) : (versions l k).length ≤ V := by
  rw [← List.toFinset_card_of_nodup (versions_nodup hd k)]
  refine (Finset.card_le_card (t := Finset.range V) ?_).trans (Finset.card_range V).le
  intro v hv
  obtain ⟨a, ha, he⟩ := mem_versions.mp (List.mem_toFinset.mp hv)
  exact Finset.mem_range.mpr (hn.of_lastWrite ha he).2

/-- For `V ≤ d`, each key has at most `V` versions on inputs in `Admissible.stale d`
with `NamesBelow S K V`. The compact code needs only `V` positions per key. -/
theorem usesBits_compact_of_le (d K V S : ℕ) (hv : V ≤ d) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (compactBits V K V S) :=
  (compact_of_length d K V S V hv).mono fun _ h =>
    ⟨h.1, h.2, length_le_values h.1.1.1 h.2⟩

/-- For the full class of inputs in `Admissible.stale d` with `NamesBelow S K d`,
differentiation limits each key to `d` versions. Thus `compactBits d K d S` bits
suffice for the reached states of the window checker. -/
theorem usesBits_compact (d K S : ℕ) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K d l)
      (compactBits d K d S) :=
  usesBits_compact_of_le d K d S le_rfl

/-! ### A single machine for different window sizes -/

/-- Use the window step with a limit two above the greatest current lag.
Each successful step retains all versions. Rejection gives `none`.
The state type and the verdict are those of the window checker. -/
def retainingChecker : OnlineChecker ℕ ℕ where
  State := Option State
  init := some State.empty
  step o a := o.bind fun σ => σ.step (σ.cells.sup Prod.snd + 2) a
  verdict o := o.isSome

instance : DecidableEq retainingChecker.State :=
  inferInstanceAs (DecidableEq (Option State))

private theorem slide_all {C : Finset Cell} {a : Arrival ℕ ℕ}
    (hc : Recent d l C) (hl : ∀ k, (versions (l ++ [a]) k).length ≤ d) :
    slide (C.sup Prod.snd + 2) C a.txn = slide d C a.txn := by
  ext ⟨x, j⟩
  constructor
  · intro hm
    obtain ⟨_, h⟩ := mem_slide.mp hm
    refine mem_slide.mpr ⟨?_, h⟩
    have he : (versions (l ++ [a]) x.1)[j]? = some x.2 := by
      rw [versions_concat]
      rcases h with ⟨i, hi, rfl⟩ | ⟨hw, rfl⟩
      · have e := ((hc x i).mp hi).2
        cases hv : a.txn.lastWrite x.1 with
        | none => simp [Txn.lastWrite_eq_none.mp hv, e]
        | some v => simp [Txn.writes_of_lastWrite hv, e]
      · rw [Txn.mem_writes.mp hw]
        rfl
    exact (List.getElem?_eq_some_iff.mp he).1.trans_le (hl _)
  · intro hm
    obtain ⟨_, h⟩ := mem_slide.mp hm
    refine mem_slide.mpr ⟨?_, h⟩
    rcases h with ⟨i, hi, rfl⟩ | ⟨_, rfl⟩
    · have hu : i ≤ C.sup Prod.snd := Finset.le_sup (f := Prod.snd) hi
      split <;> omega
    · omega

private theorem run_all (hd : 2 ≤ d) (hw : Admissible.stale d l)
    (hl : ∀ k, (versions l k).length ≤ d) :
    retainingChecker.run l = (windowChecker d).run l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have hp := hw.of_prefix (List.prefix_append l [a])
    have hv (k : ℕ) : (versions l k).length ≤ d := by
      have h := hl k
      rw [versions_concat, List.length_append] at h
      omega
    rw [OnlineChecker.run_concat, OnlineChecker.run_concat, ih hp hv]
    have hn : ¬ d ≤ 1 := by omega
    have h := sim_run hd hp
    cases he : (windowChecker d).run l with
    | none => simp [retainingChecker, windowChecker, hn]
    | some σ =>
      rw [he] at h
      cases hg : checker.run l with
      | none => rw [hg] at h; exact False.elim h
      | some g =>
        rw [hg, Sim] at h
        have ep : σ.push (σ.cells.sup Prod.snd + 2) a = σ.push d a := by
          funext B
          simp only [State.push, slide_all h.1 hl]
        simp only [retainingChecker, windowChecker, ite_eq_right hn, Option.bind_some,
          State.step, ep]

/-- For `2 ≤ d` and `NamesBelow S K d`, the machine that retains all versions and
the window checker reach the same state on each input in `Admissible.stale d`. -/
theorem run_retaining (hd : 2 ≤ d) (hw : Admissible.stale d l) (hn : NamesBelow S K d l) :
    retainingChecker.run l = (windowChecker d).run l :=
  run_all hd hw (length_le_values hw.1.1 hn)

/-- The machine that retains all versions monitors CC on all writer-first inputs. -/
theorem monitors_retaining : retainingChecker.Monitors .cc Admissible.writerFirst := by
  intro l hw
  let d := l.length + 2
  have len {p : List (Arrival ℕ ℕ)} (hp : p <+: l) (k : ℕ) : (versions p k).length ≤ d := by
    refine (List.length_filterMap_le _ _).trans ?_
    rw [List.length_reverse]
    exact hp.length_le.trans (Nat.le_add_right _ _)
  have hs : Admissible.stale d l := by
    refine ⟨hw, fun p a hp x hx => ?_⟩
    rw [List.take_of_length_le (len ((List.prefix_append p [a]).trans hp) _)]
    exact mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (hw.2.2 p a hp x hx))
  rw [← monitors d _ hs, OnlineChecker.verdictAfter, OnlineChecker.verdictAfter,
    run_all (show 2 ≤ d by unfold d; omega) hs (len (List.prefix_refl l))]
  rfl

end IsolationMonitoring.Optimal.CC.Window
