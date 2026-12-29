module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountCode
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.WellFounded

/-!
# The columns of writers and readers in the SI front checker

For a fixed source key, the minimum lag for a path to a writer can only increase
as the target writer gets older. The reader group contains the newest writer.
Put this group before the writers and assign lag `d` to a missing entry.
Add the position to each lag. This gives a strictly increasing sequence.
Its range is a subset of `Fin (2 * d + 1)` and determines the sequence.

If all versions fit in the windows, the columns also determine the order of the
sources for each key. The code then needs no separate table of ranks.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Optimal Relation

variable {d K V S : ℕ} {l r : List (Arrival ℕ ℕ)} {σ τ : Core ℕ ℕ}

/-- With bounded values, the number of versions of a key is at most the value limit. -/
theorem length_versions_le (hd : (ofTrace l).Differentiated)
    (hn : NamesBelow S K V l) (k : ℕ) : (versions l k).length ≤ V := by
  have ht : (versions l k).Nodup := by
    clear hn
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      obtain ⟨h, ha⟩ := differentiated_ofTrace_concat_iff.mp hd
      rw [versions_concat]
      cases he : a.txn.lastWrite k with
      | none => exact ih h
      | some v =>
        refine List.nodup_cons.mpr ⟨fun hv => ?_, ih h⟩
        obtain ⟨b, hb, hw⟩ := mem_versions.mp hv
        exact ha b hb k v hw he
  rw [← List.toFinset_card_of_nodup ht]
  refine (Finset.card_le_card (t := Finset.range V) ?_).trans (Finset.card_range V).le
  exact fun _ hv => Finset.mem_range.mpr (version_bounds hn (List.mem_toFinset.mp hv)).2

/-- Put the reader group first and the versions in order of increasing lag. -/
def targetRole (u : ℕ) : ℕ → Role ℕ
  | 0 => .readers u
  | j+1 => .version u j

private theorem target_valid (u : ℕ) {j : ℕ} (hj : j < d + 1) :
    (targetRole u j).valid d = true := by
  cases j with
  | zero => rfl
  | succ j => exact decide_eq_true (show j < d by omega)

private theorem target_reach {u i j : ℕ} {a : TxnId} (hc : Chains l) (hij : i < j)
    (h : Reach (graph l) a (Group l (targetRole u j))) :
    Reach (graph l) a (Group l (targetRole u i)) := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨t, ht, hw⟩ := h
    change Writer l u j t at hw
    cases i with
    | zero =>
      obtain ⟨b, hb⟩ := hw.newer (Nat.zero_le j)
      exact ⟨b, ht.trans (hc.path hw hb (Nat.zero_le _)), Or.inl hb⟩
    | succ i =>
      obtain ⟨b, hb⟩ := hw.newer (show i ≤ j by omega)
      exact ⟨b, ht.trans (hc.path hw hb (by omega)), hb⟩

/-- The minimum lag at position `j`, with `d` for no path. -/
def columnLag (σ : Core ℕ ℕ) (d k u j : ℕ) : ℕ :=
  (σ.front (targetRole u j) k).getD d

private theorem columnLag_le (hs : (checker ℕ ℕ d).run l = some σ) (k u j : ℕ) :
    columnLag σ d k u j ≤ d := by
  unfold columnLag
  cases he : σ.front (targetRole u j) k with
  | none => exact le_rfl
  | some t =>
    have := (stored hs he).2.1
    change t ≤ d
    omega

/-- Along a column, each earlier position has a minimum lag at most that of a later
position. -/
theorem columnLag_mono (h : Inv d l σ) (hs : (checker ℕ ℕ d).run l = some σ)
    (k u : ℕ) {i j : ℕ} (hij : i < j) (hj : j < d + 1) :
    columnLag σ d k u i ≤ columnLag σ d k u j := by
  cases he : σ.front (targetRole u j) k with
  | none => simpa [columnLag, he] using columnLag_le hs k u i
  | some t =>
    obtain ⟨hj', _, ht⟩ := stored hs he
    rw [h.window] at ht
    have hw : t < (versions l k).length := by rw [List.length_take] at ht; omega
    obtain ⟨w, hw⟩ := writer_of_get (List.getElem?_eq_getElem hw)
    have hp := (h.covers hw ht hj').mp (by simp [Core.covers, he])
    have hi := (h.covers hw ht (target_valid u (hij.trans hj))).mpr
      (target_reach h.chains hij hp)
    cases e : σ.front (targetRole u i) k with
    | none => simp [Core.covers, e] at hi
    | some z => simpa [columnLag, Core.covers, he, e] using hi

/-- Store position plus lag. The minimum makes this a finite code on all states. -/
def columnIndex (σ : Core ℕ ℕ) (d k u : ℕ) (j : Fin (d + 1)) : Fin (2 * d + 1) :=
  ⟨j.val + min d (columnLag σ d k u j.val), by omega⟩

theorem column_strict (h : Inv d l σ) (hs : (checker ℕ ℕ d).run l = some σ) (k u : ℕ) :
    StrictMono (columnIndex σ d k u) := by
  intro i j hij
  change i.val < j.val at hij
  have := columnLag_mono h hs k u hij j.isLt
  apply Fin.mk_lt_mk.mpr
  omega

private theorem front_of_column (h : Inv d l σ) (h' : Inv d r τ)
    (hs : (checker ℕ ℕ d).run l = some σ) (ht : (checker ℕ ℕ d).run r = some τ)
    {k u : ℕ} (he : Set.range (columnIndex σ d k u) = Set.range (columnIndex τ d k u))
    {j : ℕ} (hj : j < d + 1) :
    σ.front (targetRole u j) k = τ.front (targetRole u j) k := by
  have hf := ((column_strict h hs k u).range_inj_of_wellFoundedLT
    (column_strict h' ht k u)).mp he
  have hl := congrArg Fin.val (congrFun hf ⟨j, hj⟩)
  simp only [columnIndex, min_eq_right (columnLag_le hs k u j),
    min_eq_right (columnLag_le ht k u j), Nat.add_left_cancel_iff] at hl
  unfold columnLag at hl
  cases e : σ.front (targetRole u j) k <;> cases f : τ.front (targetRole u j) k <;>
    simp [e, f] at hl ⊢
  · have := (stored ht f).2.1
    omega
  · have := (stored hs e).2.1
    omega
  · exact hl

/-- The windows and the sets of positions for the columns. -/
abbrev ColumnCode (d K V : ℕ) :=
  (Fin K × Fin d → Option (Fin V)) × (Fin K × Fin K → Set (Fin (2 * d + 1)))

/-- Encode the windows and all roles except sessions. -/
def columns (d K V : ℕ) (σ : Core ℕ ℕ) : ColumnCode d K V :=
  (fun p => entry V ((σ.window p.1)[p.2.val]?),
    fun p => Set.range (columnIndex σ d p.1 p.2))

theorem columns_front (h : Inv d l σ) (h' : Inv d r τ)
    (hs : (checker ℕ ℕ d).run l = some σ) (ht : (checker ℕ ℕ d).run r = some τ)
    (he : columns d K V σ = columns d K V τ) (k u : Fin K) {j : ℕ} (hj : j < d + 1) :
    σ.front (targetRole u j) k = τ.front (targetRole u j) k :=
  front_of_column h h' hs ht (congrFun (congrArg Prod.snd he) (k, u)) hj

theorem columns_encode (h : Inv d l σ) (h' : Inv d r τ)
    (hs : (checker ℕ ℕ d).run l = some σ) (ht : (checker ℕ ℕ d).run r = some τ)
    (he : columns d K V σ = columns d K V τ) :
    encode d K V 0 (some σ) = encode d K V 0 (some τ) := by
  apply congrArg some
  have hw := congrArg Prod.fst he
  refine Prod.ext hw ?_
  funext ⟨a,k⟩
  rcases a with s | ⟨u,j⟩ | u
  · exact Fin.elim0 s
  · exact congrArg (entry _) (columns_front h h' hs ht he k u (Nat.succ_lt_succ j.isLt))
  · exact congrArg (entry _) (columns_front h h' hs ht he k u (Nat.zero_lt_succ d))

private theorem columns_window (h : Fits d K V S σ) (h' : Fits d K V S τ)
    (he : encode d K V 0 (some σ) = encode d K V 0 (some τ)) (k : ℕ) :
    σ.window k = τ.window k := by
  obtain ⟨hw, _⟩ := Prod.mk.inj (Option.some.inj he)
  apply List.ext_getElem?
  intro i
  apply Option.ext
  intro v
  constructor
  · intro hv
    obtain ⟨hk, hi, hb⟩ := h.window hv
    exact entry_eq (congrFun hw (⟨k, hk⟩, ⟨i, hi⟩)) hv hb
  · intro hv
    obtain ⟨hk, hi, hb⟩ := h'.window hv
    exact entry_eq (congrFun hw.symm (⟨k, hk⟩, ⟨i, hi⟩)) hv hb

/-- A valid source with a path to the writer at the given lag. -/
def versionHit (σ : Core ℕ ℕ) (k : Fin K) (x : Source d K) (j : Fin d) : Prop :=
  x.2.val + 1 < (σ.window x.1).length ∧ σ.covers (.version k j) x.1 x.2 = true

private theorem versionHit_iff (h : Inv d l σ) (k : Fin K) (x : Source d K) (j : Fin d) :
    versionHit σ k x j ↔ ∃ w, Writer l k j w ∧ Feeds l x w := by
  unfold versionHit
  rw [h.window]
  have hr : (Role.version k.val j.val).valid d = true := decide_eq_true j.isLt
  constructor
  · rintro ⟨hi, he⟩
    have hj : x.2.val < (versions l x.1.val).length := by
      rw [List.length_take] at hi
      omega
    obtain ⟨a, ha⟩ := writer_of_get (List.getElem?_eq_getElem hj)
    obtain ⟨w, hp, hw⟩ := (h.covers ha hi hr).mp he
    exact ⟨w, hw, hi, a, ha, hp⟩
  · rintro ⟨w, hw, hi, a, ha, hp⟩
    exact ⟨hi, (h.covers ha hi hr).mpr ⟨w, hp, hw⟩⟩

private theorem earlier_iff (hv : V ≤ d) (hl : SI.Within d K V S l) (h : Inv d l σ)
    (k : Fin K) (x y : Source d K) :
    Earlier l k x y ↔ ∀ j : Fin d, versionHit σ k y j → versionHit σ k x j := by
  simp only [versionHit_iff h]
  constructor
  · rintro he j ⟨w, hw, hy⟩
    refine ⟨w, hw, he w ?_ hy⟩
    obtain ⟨_, _, ht⟩ := hw
    exact Txn.writes_of_lastWrite (lastWrite_of_writer? ht)
  · intro he w hw hy
    have hd := hl.1.1.writerFirst.1
    obtain ⟨j, hj⟩ := lag_of_writes hd hw
    have hb : j < d := by
      obtain ⟨_, he, _⟩ := hj
      exact (List.getElem?_eq_some_iff.mp he).1.trans_le ((length_versions_le hd hl.2 k).trans hv)
    obtain ⟨b, hb, hx⟩ := he ⟨j, hb⟩ ⟨w, hj, hy⟩
    exact hj.unique hb ▸ hx

/-- When all values fit in the window, equal column codes give equal ranks. -/
theorem columns_rank (hv : V ≤ d) (hl : SI.Within d K V S l) (hr : SI.Within d K V S r)
    (h : Inv d l σ) (h' : Inv d r τ)
    (hs : (checker ℕ ℕ d).run l = some σ) (ht : (checker ℕ ℕ d).run r = some τ)
    (he : columns d K V σ = columns d K V τ) (k : Fin K) (x : Source d K) :
    sourceRank l k x = sourceRank r k x := by
  classical
  have hw := columns_window (fits_run hl.1.1 hl.1.2 hl.2 hs) (fits_run hr.1.1 hr.1.2 hr.2 ht)
    (columns_encode h h' hs ht he)
  have eq (y : Source d K) (j : Fin d) : versionHit σ k y j ↔ versionHit τ k y j := by
    have hf : σ.front (.version k j) y.1 = τ.front (.version k j) y.1 :=
      columns_front h h' hs ht he y.1 k (Nat.succ_lt_succ j.isLt)
    unfold versionHit Core.covers
    rw [hw, hf]
  unfold sourceRank
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter, earlier_iff hv hl h, earlier_iff hv hr h', eq]

end IsolationMonitoring.SI.Front
