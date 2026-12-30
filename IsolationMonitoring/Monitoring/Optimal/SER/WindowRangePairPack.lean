module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePair
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairPorts
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactProbes
public import Mathlib.Data.Finset.Max

/-!
# Packing the SER window state at depth two

The function `toFront` converts the slots and paths to the two finite maps
of the expanded input. At depth two, each parent with a path has lag one.
Its child has lag zero. Thus each path supplies a role and a key at lag zero.
The function `pack` also replaces the windows by tags. On `Admissible.updateStale 2`,
`run` gives the state of the checker with bit tests directly from the SER window state.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window.Pair

open History Staleness Admissible
open SI.Front (Role Writer writer_of_get)
open SI.Front.Core (table lookup_table)

variable {l : List (Arrival ℕ ℕ)} {σ : State} {c : Core} {τ : SI.Front.Core ℕ ℕ}
  {k i v : ℕ} {r : Role ℕ} {q : Src}

/-- The least value at a key and lag, if present. Under the SER window invariant
the key and lag determine at most one value. -/
def entry (σ : State) (k i : ℕ) : Option ℕ :=
  let s := (σ.slots.filter fun p => p.1.1 = k ∧ p.2 = i).image fun p => p.1.2
  if h : s.Nonempty then some (s.min' h) else none

/-- The labels and keys of the paths in the SER state. -/
def links (σ : State) : Finset (Role ℕ × ℕ) :=
  σ.paths.biUnion fun p => (labels σ p.2).image fun r => (r,p.1.1)

/-- Build the two finite maps from the SER slots at lags zero and one and the
labels of retained paths. Each stored child lag is zero. -/
def toFront (σ : State) : SI.Front.Core ℕ ℕ :=
  let keys := σ.slots.image fun p => p.1.1
  let windows := table keys fun k => (entry σ k 0).map fun v => (v,(entry σ k 1).toList)
  ⟨windows,table (links σ) (fun _ => some 0)⟩

/-- Keep the path labels and replace each window by the tag of its values. -/
def pack (σ : State) : SI.Front.Core ℕ ℕ := SI.Front.Pair.pack (toFront σ)

private theorem entry_eq (h : Inv 2 l σ c) (k i : ℕ) :
    entry σ k i = ((versions l k).take 2)[i]? := by
  let s := (σ.slots.filter fun p => p.1.1 = k ∧ p.2 = i).image fun p => p.1.2
  have mem (v : ℕ) : v ∈ s ↔ ((k,v),i) ∈ σ.slots := by
    constructor
    · intro hv
      obtain ⟨⟨⟨u,w⟩,j⟩,hp,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨he,rfl,rfl⟩ := Finset.mem_filter.mp hp
      exact he
    · exact fun hv => Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hv,rfl,rfl⟩,rfl⟩
  change (if hn : s.Nonempty then some (s.min' hn) else none) = _
  split
  · rename_i hn
    obtain ⟨hi,hv⟩ := (h.slots _ _).mp ((mem _).mp (s.min'_mem hn))
    rw [List.getElem?_take_of_lt hi]
    exact hv.symm
  · rename_i hn
    cases he : ((versions l k).take 2)[i]? with
    | none => rfl
    | some v => exact (hn ⟨v,(mem v).mpr ((h.slots _ _).mpr (get_version he))⟩).elim

private theorem window (h : Inv 2 l σ c) (k : ℕ) :
    (toFront σ).window k = (versions l k).take 2 := by
  simp only [SI.Front.Core.window,toFront,lookup_table,entry_eq h]
  by_cases hn : k ∈ σ.slots.image (fun p => p.1.1)
  · rw [ite_eq_left hn]
    cases versions l k with
    | nil => rfl
    | cons v vs => cases vs <;> rfl
  · rw [ite_eq_right hn]
    cases he : versions l k with
    | nil => rfl
    | cons v vs =>
      have hm : ((k,v),0) ∈ σ.slots :=
        (h.slots _ _).mpr ⟨by decide,show (versions l k)[0]? = some v by rw [he]; rfl⟩
      exact (hn (Finset.mem_image.mpr ⟨_,hm,rfl⟩)).elim

private theorem covers (hl : updateStale 2 l) (h : Inv 2 l σ c)
    (ht : SI.Front.Inv 2 (expand l) τ) (hv : ((k,v),1) ∈ σ.slots) (hr : r ∈ labels σ q) :
    ((k,v),q) ∈ σ.paths ↔ τ.covers r k 0 = true := by
  have he : (versions l k)[1]? = some v := ((h.slots _ _).mp hv).2
  obtain ⟨_,hp⟩ := writer_of_get he
  obtain ⟨x,hx⟩ := hp.newer (show 0 ≤ 1 by decide)
  have hx' : Writer (expand l) k 0 (first x) := by
    obtain ⟨b,hb,hw⟩ := hx
    exact ⟨b,by rwa [versions_expand],writer_first hl hw⟩
  have hi : 0+1 < ((versions (expand l) k).take 2).length := by
    rw [versions_expand,List.length_take]
    exact lt_min (by decide) (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨valid,hq,hg⟩ := label_spec (x := x) hl h hr
  rw [ht.covers hx' hi valid,hg,h.paths]
  constructor
  · rintro ⟨_,_,ha⟩
    obtain ⟨y,t,hy,ht,p⟩ := (h.model.reach _ _).mp ha
    obtain ⟨j,hj,hw⟩ := (h.target he).mp hy
    obtain rfl : j = 0 := by omega
    obtain rfl := hx.unique hw
    exact ⟨t,p,ht⟩
  · rintro ⟨y,p,hy⟩
    exact ⟨State.mem_live.mpr ⟨_,hv⟩,hq,(h.model.reach _ _).mpr
      ⟨x,y,(h.target he).mpr ⟨0,rfl,hx⟩,hy,p⟩⟩

private theorem links_iff (hl : updateStale 2 l) (h : Inv 2 l σ c)
    (ht : SI.Front.Inv 2 (expand l) τ)
    (he : (SI.Front.checker ℕ ℕ 2).run (expand l) = some τ) :
    (r,k) ∈ links σ ↔ τ.front r k = some 0 := by
  constructor
  · intro hm
    obtain ⟨⟨⟨u,v⟩,q⟩,hp,hr⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨j,hj,hv⟩ := h.path_slot hp
    obtain rfl : j = 0 := by omega
    have hc := (covers hl h ht hv hs).mp hp
    cases ef : τ.front s u with
    | none => simp [SI.Front.Core.covers,ef] at hc
    | some i =>
      have := (SI.Front.stored he ef).2.1
      rw [show i = 0 by omega]
  · intro ef
    obtain ⟨hr,_,hi⟩ := SI.Front.stored he ef
    rw [ht.window] at hi
    have hc : τ.covers r k 0 = true := by simp [SI.Front.Core.covers,ef]
    obtain ⟨_,hg⟩ := ht.member_of_covers hi hr hc
    obtain ⟨q,hq⟩ := exists_label h hr hg
    rw [versions_expand] at hi
    let v := ((versions l k).take 2)[1]
    have hv : ((k,v),1) ∈ σ.slots :=
      (h.slots _ _).mpr (get_version (List.getElem?_eq_getElem hi))
    exact Finset.mem_biUnion.mpr
      ⟨_,(covers hl h ht hv hq).mpr hc,Finset.mem_image.mpr ⟨_,hq,rfl⟩⟩

/-- On `Admissible.updateStale 2`, converting the SER window state to two maps
gives the SI front state on the expansion. Both runs reject the same inputs. -/
theorem run_front (hl : updateStale 2 l) :
    (SI.Front.checker ℕ ℕ 2).run (expand l) = ((checker 2).run l).map toFront := by
  have hu := updateStale_expand hl
  have ht := SI.Front.run_spec hu.1 hu.2
  have ha := SI.Front.monitors 2 (expand l) hu
  rw [sat_expand_iff hl,← Window.monitors 2 l hl] at ha
  change ((SI.Front.checker ℕ ℕ 2).run (expand l) : Option (SI.Front.Core ℕ ℕ)).isSome =
    true ↔ ((checker 2).run l : Option State).isSome = true at ha
  cases he : (SI.Front.checker ℕ ℕ 2).run (expand l) <;>
    cases hs : (checker 2).run l <;> rw [he,hs] at ha
  · rfl
  · simp at ha
  · simp at ha
  rename_i τ σ
  obtain ⟨c,h⟩ := inv_run hl hs
  rw [he] at ht
  change SI.Front.Inv 2 (expand l) τ at ht
  refine congrArg some (SI.Front.Core.ext ?_ ?_)
  · funext k
    rw [ht.window,versions_expand,window h]
  · funext r k
    simp only [toFront,SI.Front.Core.front,lookup_table]
    split
    · exact (links_iff hl h ht he).mp (by assumption)
    · rename_i hn
      change τ.front r k = none
      cases ef : τ.front r k with
      | none => rfl
      | some i =>
        have := (SI.Front.stored he ef).2.1
        obtain rfl : i = 0 := by omega
        exact (hn ((links_iff hl h ht he).mpr ef)).elim

/-- On inputs without blind overwrites and with arrival staleness at most two,
the checker with bit tests reaches exactly the packed SER window state. -/
theorem run (hl : updateStale 2 l) :
    pairChecker.run l = ((checker 2).run l).map pack := by
  rw [run_tags hl,run_front hl]
  cases (checker 2).run l <;> rfl

end IsolationMonitoring.Optimal.SER.Window.Pair
