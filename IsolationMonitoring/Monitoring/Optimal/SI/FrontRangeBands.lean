module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountFull

/-!
# Groups of ranks for the SI front checker

For each source, count the sources with smaller rank and those with at most
the same rank. Divide both counts by the key limit and add the quotients.
Equal sums imply equal quotients because both counts increase with the rank.
Thus a group with more elements than the key limit contains a single rank.

Use zero for each inactive source. Assume `Chains l`. For each fixed pair of keys,
the group numbers decrease weakly with lag. A set of positions records these numbers.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Finset

variable {d K : ℕ} {l r : List (Arrival ℕ ℕ)} {k : Fin K} {x y : Source d K}

namespace Band

/-- Number of sources of strictly smaller rank divided by the key limit. -/
def lower (f : Source d K → ℕ) (x : Source d K) :=
  (univ.filter fun y => f y < f x).card / K

/-- Number of sources of at most this rank divided by the key limit. -/
def upper (f : Source d K → ℕ) (x : Source d K) :=
  (univ.filter fun y => f y ≤ f x).card / K

private theorem limits {f : Source d K → ℕ} (h : f x ≤ f y) :
    lower f x ≤ lower f y ∧ upper f x ≤ upper f y := by
  constructor
  · apply Nat.div_le_div_right
    exact card_le_card fun _ e => mem_filter.mpr
      ⟨mem_univ _,Nat.lt_of_lt_of_le (mem_filter.mp e).2 h⟩
  · apply Nat.div_le_div_right
    exact card_le_card fun _ e => mem_filter.mpr ⟨mem_univ _,Nat.le_trans (mem_filter.mp e).2 h⟩

private theorem small (f : Source d K → ℕ) (t : Finset (Source d K)) (h : x ∈ t)
    (he : ∀ y ∈ t, lower f y + upper f y = lower f x + upper f x)
    (hy : y ∈ t) (hne : f y ≠ f x) : t.card ≤ K := by
  obtain ⟨a,ha,hm⟩ := t.exists_min_image f ⟨x,h⟩
  obtain ⟨b,hb,hn⟩ := t.exists_max_image f ⟨x,h⟩
  have hlt : f a < f b := by
    have := hm x h
    have := hn x h
    have := hm y hy
    have := hn y hy
    omega
  have he' : upper f a ≤ lower f b := by
    apply Nat.div_le_div_right
    exact card_le_card fun _ e => mem_filter.mpr
      ⟨mem_univ _,Nat.lt_of_le_of_lt (mem_filter.mp e).2 hlt⟩
  have hf : upper f b ≤ lower f a := by
    have := he a ha
    have := he b hb
    have := limits (f := f) hlt.le
    omega
  let A := univ.filter fun z => f z < f a
  let B := univ.filter fun z => f z ≤ f b
  have hu : t ⊆ B \ A := by
    intro z hz
    simpa [A,B] using And.intro (hn z hz) (hm z hz)
  have hh := card_le_card hu
  have hs : A ⊆ B := fun _ e => mem_filter.mpr
    ⟨mem_univ _,(Nat.lt_trans (mem_filter.mp e).2 hlt).le⟩
  rw [card_sdiff_of_subset hs] at hh
  change B.card / K ≤ A.card / K at hf
  have hk : 0 < K := x.1.pos
  have hi := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le hf)
  rw [Nat.succ_mul] at hi
  have := Nat.div_mul_le_self A.card K
  omega

end Band

open Band

/-- The window contains the source lag and the next older lag. -/
def Active (l : List (Arrival ℕ ℕ)) (x : Source d K) : Prop :=
  x.2.val + 1 < ((versions l x.1.val).take d).length

/-- An active source gets a positive group number. Other sources get zero. -/
def band (l : List (Arrival ℕ ℕ)) (k : Fin K) (x : Source d K) : ℕ :=
  if x.2.val + 1 < ((versions l x.1.val).take d).length then
    lower (sourceRank l k) x + upper (sourceRank l k) x + 1
  else 0

/-- Only active sources have a positive group number. -/
theorem band_pos : 0 < band l k x ↔ Active l x := by
  unfold band Active
  split <;> omega

/-- If `y` is active, a source of at most its rank has at most its group number. -/
theorem band_le (hy : Active l y) (h : sourceRank l k x ≤ sourceRank l k y) :
    band l k x ≤ band l k y := by
  obtain ⟨ha,hb⟩ := limits (f := sourceRank l k) h
  unfold Active at hy
  rw [band,band,ite_eq_left hy]
  split <;> omega

/-- The group of a source on one key. -/
def bandSet (f : Source d K → ℕ) (x : Source d K) : Finset (Source d K) :=
  univ.filter fun y => f y = f x

/-- A group with two different ranks has at most `K` members. -/
theorem band_small (he : band l k y = band l k x)
    (hne : sourceRank l k y ≠ sourceRank l k x) : (bandSet (band l k) x).card ≤ K := by
  have hx : Active l x := by
    by_contra hn
    have hy : ¬ Active l y := by rwa [← band_pos (k := k), he, band_pos]
    exact hne (le_antisymm (Earlier.le fun _ _ h => (hn h.1).elim)
      (Earlier.le fun _ _ h => (hy h.1).elim))
  apply small (sourceRank l k) _ (show x ∈ bandSet (band l k) x by simp [bandSet]) _
    (show y ∈ bandSet (band l k) x by simp [bandSet,he]) hne
  intro z hz
  have h := (mem_filter.mp hz).2
  have hz' : Active l z := by rwa [← band_pos (k := k), h, band_pos]
  unfold Active at hz' hx
  rw [band,band,ite_eq_left hz',ite_eq_left hx] at h
  exact Nat.succ.inj h

private theorem band_bound (l : List (Arrival ℕ ℕ)) (k : Fin K) (x : Source d K) :
    band l k x ≤ 2*d+1 := by
  have h (t : Finset (Source d K)) : t.card / K ≤ d := by
    have hh := t.card_le_univ
    simp only [Source,Fintype.card_prod,Fintype.card_fin] at hh
    have := Nat.mul_le_mul_left K (Nat.sub_le d 1)
    have hk : 0 < K := k.pos
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hk,Nat.succ_mul,Nat.mul_comm d]
    omega
  unfold band lower upper
  split
  · exact Nat.succ_le_succ ((Nat.add_le_add (h _) (h _)).trans (Nat.two_mul _).ge)
  · exact Nat.zero_le _

private theorem lag_band (hc : Chains l) (u : Fin K) {i j : Fin (d-1)} (h : i ≤ j) :
    band l k (u,j) ≤ band l k (u,i) := by
  by_cases hj : Active l (u,j)
  case neg => exact le_trans (Nat.le_of_not_gt (mt band_pos.mp hj)) (Nat.zero_le _)
  have hi : Active l (u,i) := Nat.lt_of_le_of_lt (Nat.succ_le_succ h) hj
  apply band_le hi
  apply Earlier.le
  rintro t _ ⟨_,w,hw,hp⟩
  have hlen : j.val < (versions l u.val).length := by
    change j.val + 1 < ((versions l u.val).take d).length at hj
    rw [List.length_take] at hj
    omega
  obtain ⟨v,hv⟩ := writer_of_get (List.getElem?_eq_getElem hlen)
  exact ⟨hj,v,hv,(hc.path hv hw h).trans hp⟩

/-- Complement a group number and add its lag. With writer chains the positions increase. -/
def bandIndex (l : List (Arrival ℕ ℕ)) (k u : Fin K) (i : Fin (d-1)) : Fin (3*d+1) :=
  ⟨i.val + (2*d+1 - band l k (u,i)),by omega⟩

private theorem increasing (hc : Chains l) (k u : Fin K) :
    StrictMono (bandIndex (d := d) l k u) := by
  intro i j h
  have := lag_band (k := k) hc u h.le
  apply Fin.mk_lt_mk.mpr
  omega

/-- One set of positions for each ordered pair of keys. -/
abbrev BandCode (d K : ℕ) := Fin K × Fin K → Set (Fin (3*d+1))

/-- Record the set of positions. With writer chains this set determines the sequence. -/
def bands (d K : ℕ) (l : List (Arrival ℕ ℕ)) : BandCode d K :=
  fun p => Set.range (bandIndex (d := d) l p.1 p.2)

/-- For two histories with writer chains, equal codes give the same group numbers. -/
theorem bands_eq (hl : Chains l) (hr : Chains r) (he : bands d K l = bands d K r) :
    (band (d := d) (K := K) l) = band r := by
  funext k ⟨u,i⟩
  have hf := ((increasing (d := d) hl k u).range_inj_of_wellFoundedLT
    (increasing hr k u)).mp (congrFun he (k,u))
  have hi := congrArg Fin.val (congrFun hf i)
  simp only [bandIndex] at hi
  have := band_bound l k (u,i)
  have := band_bound r k (u,i)
  omega

end IsolationMonitoring.SI.Front
