module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBands

/-!
# Two records per session

Use the first of the last witnesses as in `session_code`. Compare group numbers.
The first record includes a tie only on the first key and only when the group
has more than `K` members. In that case all ranks in the group agree.

For each source that this test misses, take its last witness. At the latest of
these positions, the writer receives the source at that position. Each earlier
source that the test misses reaches this writer or each of its children on this
key. All the missed sources belong to one group of at most `K` members. The second
record specifies a subset of this group. The theorem `band_session` recovers
all the sources of the session from the two records and the group numbers.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Optimal Finset

variable {d K V S s : ℕ} {l : List (Arrival ℕ ℕ)} {x y : Source d K} {k : Fin K}

/-- Use strict comparisons of group numbers. Include a tie on the first key
when the group has more than `K` members. -/
def certain (f : Fin K → Source d K → ℕ) (c : SessionCode d K) (y : Source d K) : Prop :=
  match c with
  | none => False
  | some (x,k,m) =>
    (0 < f k y ∧ (f k y < f k x ∨ (f k y = f k x ∧ K < (bandSet (f k) x).card))) ∨
      ∃ u, m u = true ∧ 0 < f u y ∧ f u y < f u x

/-- Give each member of a group of size at most `K` a distinct bit. -/
noncomputable def address (t : Finset (Source d K)) (h : t.card ≤ K) : ↥t ↪ Fin K :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact h)).some

/-- The second record selects a subset of one group with at most `K` members. -/
def selectedBand (f : Fin K → Source d K → ℕ) (c : SessionCode d K) (y : Source d K) : Prop :=
  match c with
  | none => False
  | some (x,k,m) =>
    let t := bandSet (f k) x
    ∃ h : t.card ≤ K, ∃ hy : y ∈ t, m (address t h ⟨y,hy⟩) = true

private theorem select_subset (f : Fin K → Source d K → ℕ) (P : Source d K → Prop)
    (hs : (bandSet (f k) x).card ≤ K) (hp : ∀ y, P y → f k y = f k x) :
    ∃ c : SessionCode d K, ∀ y, selectedBand f c y ↔ P y := by
  classical
  let t := bandSet (f k) x
  let flag (i : Fin K) := ∃ z : ↥t, address t hs z = i ∧ P z.val
  refine ⟨some (x,k,fun i => decide (flag i)),fun y => ?_⟩
  simp only [selectedBand,decide_eq_true_eq]
  constructor
  · rintro ⟨_,hy,z,hz,hp⟩
    obtain rfl := (address t hs).injective hz
    exact hp
  · intro hy
    have hm : y ∈ t := mem_filter.mpr ⟨mem_univ _,hp y hy⟩
    exact ⟨hs,hm,⟨y,hm⟩,rfl,hy⟩

private theorem pivot (h : ∃ n, ∃ x : Source d K, LastVisit l s x n) :
    ∃ (x : Source d K) (p : TxnId × Fin K), Visit l s x p ∧ LastVisit l s x (position p) ∧
      (∀ (y : Source d K) (m : ℕ), LastVisit l s y m → position p ≤ m) ∧
      ∀ y : Source d K, LastVisit l s y (position p) →
        sourceRank l p.2 y ≤ sourceRank l p.2 x := by
  classical
  let n := Nat.find h
  obtain ⟨z,hz⟩ : ∃ z : Source d K, LastVisit l s z n := Nat.find_spec h
  obtain ⟨q,_,hq⟩ := hz.1
  let f := univ.filter (fun y : Source d K => LastVisit l s y n)
  have mem (y) : y ∈ f ↔ LastVisit l s y n := by simp [f]
  obtain ⟨x,hx,hm⟩ := f.exists_max_image (sourceRank l q.2) ⟨z,(mem z).mpr hz⟩
  have hl := (mem x).mp hx
  obtain ⟨p,hp,he⟩ := hl.1
  refine ⟨x,p,hp,?_⟩
  rw [he,key_of_position_eq (he.trans hq.symm)]
  exact ⟨hl,fun y _ hy => Nat.find_min' h ⟨y,hy⟩,fun y hy => hm y ((mem y).mpr hy)⟩

private theorem active_seen (h : Seen l s x) : Active l x := by
  obtain ⟨_,_,hf⟩ := h
  exact hf.1

private theorem strict_rank (hx : Active l x) (hy : 0 < band l k y)
    (h : band l k y < band l k x) : sourceRank l k y < sourceRank l k x :=
  lt_of_not_ge fun he => h.not_ge (band_le hx (band_pos.mp hy) he)

private def later (l : List (Arrival ℕ ℕ)) (s : ℕ) (p : TxnId × Fin K) (u : Fin K) :=
  ∃ q w, Touch l s q w ∧ position p < position q ∧ q.2 = u

private noncomputable def first (l : List (Arrival ℕ ℕ)) (s : ℕ) (x : Source d K)
    (p : TxnId × Fin K) : SessionCode d K := by
  classical
  exact some (x,p.2,fun u => decide (later l s p u))

variable {p q : TxnId × Fin K}

private theorem certain_seen (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hp : Visit l s x p) (hl : LastVisit l s x (position p))
    (h : certain (band l) (first l s x p) y) : Seen l s y := by
  have hx := active_seen hp.seen
  simp only [first,certain,decide_eq_true_eq] at h
  rcases h with ⟨hy,he⟩ | ⟨u,⟨q,w,hq,hlt,rfl⟩,hy,he⟩
  · obtain ⟨w,hw,hf⟩ := hp
    refine Visit.seen (p := p) ⟨w,hw,feeds_of_rank_le hd hc hw.writes hf ?_⟩
    rcases he with he | ⟨he,ht⟩
    · exact (strict_rank hx hy he).le
    · exact le_of_not_gt fun h => ht.not_ge (band_small hx he h.ne')
  · have hn : ¬ Feeds l x w := fun h => hlt.not_ge (hl.2 q ⟨w,hq,h⟩)
    exact Visit.seen (p := q) ⟨w,hq,(hp.later hd hc hq hlt hn).mpr (strict_rank hx hy he)⟩

private theorem missed (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hp : Visit l s x p) (hl : LastVisit l s x (position p))
    (hm : ∀ y : Source d K, LastVisit l s y (position p) →
      sourceRank l p.2 y ≤ sourceRank l p.2 x)
    (h : ¬ certain (band l) (first l s x p) y) (hy : LastVisit l s y (position q))
    (hq : Visit l s y q) (hle : position p ≤ position q) :
    band l q.2 y = band l q.2 x ∧ (bandSet (band l q.2) x).card ≤ K := by
  have hx := active_seen hp.seen
  have ha := active_seen hq.seen
  have hb (u : Fin K) : 0 < band l u y := band_pos.mpr ha
  simp only [first,certain,decide_eq_true_eq] at h
  rcases lt_or_eq_of_le hle with he | he
  · obtain ⟨w,hw,hf⟩ := hq
    have hn : ¬ Feeds l x w := fun ht => he.not_ge (hl.2 q ⟨w,hw,ht⟩)
    have hr := (hp.later hd hc hw he hn).mp hf
    have e := (band_le ha hx hr.le).antisymm (le_of_not_gt fun ht =>
      h (Or.inr ⟨q.2,⟨q,w,hw,he,rfl⟩,hb _,ht⟩))
    exact ⟨e,band_small hx e hr.ne⟩
  · rw [← key_of_position_eq he]
    have hr := hm y (he.symm ▸ hy)
    have e := (band_le ha hx hr).antisymm (le_of_not_gt fun ht =>
      h (Or.inl ⟨hb _,Or.inl ht⟩))
    exact ⟨e,le_of_not_gt fun ht => h (Or.inl ⟨hb _,Or.inr ⟨e,ht⟩⟩)⟩

private theorem earlier_missed (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hp : Visit l s x p) (hl : LastVisit l s x (position p))
    (h : ¬ certain (band l) (first l s x p) y)
    {a : TxnId × Fin K} (ha : Visit l s y a) (hle : position p ≤ position a)
    (he : position a < position q) {w : TxnId} (hq : Touch l s q w) :
    band l q.2 y = band l q.2 x := by
  have hlt := lt_of_le_of_lt hle he
  have hn : ¬ Feeds l x w := fun ht => hlt.not_ge (hl.2 q ⟨w,hq,ht⟩)
  have hr : sourceRank l q.2 y ≤ sourceRank l q.2 x := by
    by_cases hf : Feeds l y w
    · exact ((hp.later hd hc hq hlt hn).mp hf).le
    · exact le_of_not_gt fun ht => hn ((ha.later hd hc hq he hf).mpr ht)
  have hy := active_seen ha.seen
  apply (band_le hy (active_seen hp.seen) hr).antisymm
  simp only [first,certain,decide_eq_true_eq] at h
  exact le_of_not_gt fun ht =>
    h (Or.inr ⟨q.2,⟨q,w,hq,hlt,rfl⟩,band_pos.mpr hy,ht⟩)

private theorem last_missed (hd : (ofTrace l).Differentiated) (hn : NamesBelow S K V l)
    (P : Source d K → Prop) (hs : ∀ y, P y → Seen l s y) (he : ∃ y, P y) :
    ∃ q y, P y ∧ Visit l s y q ∧ LastVisit l s y (position q) ∧
      ∀ z, P z → ∃ a, Visit l s z a ∧ LastVisit l s z (position a) ∧
        position a ≤ position q := by
  classical
  let t := (((ofTrace l).ids.toFinset ×ˢ (univ : Finset (Fin K))).filter
    fun q => ∃ y, P y ∧ Visit l s y q ∧ LastVisit l s y (position q))
  have get (z) (hz : P z) :
      ∃ a ∈ t, Visit l s z a ∧ LastVisit l s z (position a) := by
    obtain ⟨n,h⟩ := (hs z hz).lastVisit hd hn
    obtain ⟨a,ha,rfl⟩ := h.1
    refine ⟨a,mem_filter.mpr ⟨mem_product.mpr ⟨?_,mem_univ _⟩,z,hz,ha,h⟩,ha,h⟩
    obtain ⟨_,hw,_⟩ := ha
    exact List.mem_toFinset.mpr (mem_ids.mpr hw.group.1)
  obtain ⟨y,hy⟩ := he
  obtain ⟨a,ha,_⟩ := get y hy
  obtain ⟨q,hq,hm⟩ := t.exists_max_image position ⟨a,ha⟩
  obtain ⟨z,hz,hv,hl⟩ := (mem_filter.mp hq).2
  refine ⟨q,z,hz,hv,hl,fun u hu => ?_⟩
  obtain ⟨b,hb,hb',ht⟩ := get u hu
  exact ⟨b,hb',ht,hm b hb⟩

private theorem second_record (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hn : NamesBelow S K V l) (hp : Visit l s x p) (hl : LastVisit l s x (position p))
    (hmin : ∀ y : Source d K, ∀ n, LastVisit l s y n → position p ≤ n)
    (hmax : ∀ y : Source d K, LastVisit l s y (position p) →
      sourceRank l p.2 y ≤ sourceRank l p.2 x) :
    ∃ c : SessionCode d K, ∀ y, selectedBand (band l) c y ↔
      Seen l s y ∧ ¬ certain (band l) (first l s x p) y := by
  let P (y) := Seen l s y ∧ ¬ certain (band l) (first l s x p) y
  by_cases he : ∃ y, P y
  case neg => exact ⟨none,fun y => iff_of_false id (fun hy => he ⟨y,hy⟩)⟩
  obtain ⟨q,z,hz,hq,hq',hm⟩ := last_missed hd hn P (fun _ h => h.1) he
  have ht := (missed hd hc hp hl hmax hz.2 hq' hq (hmin z _ hq')).2
  apply select_subset (band l) P ht
  intro y hy
  obtain ⟨a,ha,ha',hle⟩ := hm y hy
  rcases lt_or_eq_of_le hle with he | he
  · obtain ⟨w,hw,_⟩ := hq
    exact earlier_missed hd hc hp hl hy.2 ha (hmin y _ ha') he hw
  · rw [← key_of_position_eq he]
    exact (missed hd hc hp hl hmax hy.2 ha' ha (hmin y _ ha')).1

/-- In a differentiated history with writer chains and names below `S`, `K` and `V`,
two records and the group numbers identify exactly the sources that reach session `s`.
The first record uses comparisons. The second selects a subset of one group. -/
theorem band_session (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hn : NamesBelow S K V l) (s : ℕ) :
    ∃ c : SessionCode d K × SessionCode d K, ∀ y,
      (certain (band l) c.1 y ∨ selectedBand (band l) c.2 y) ↔ Seen l s y := by
  by_cases he : ∃ y : Source d K, Seen l s y
  case neg =>
    exact ⟨(none,none),fun y => iff_of_false (fun h => h.elim id id) (fun hy => he ⟨y,hy⟩)⟩
  obtain ⟨y,hy⟩ := he
  obtain ⟨n,h⟩ := hy.lastVisit hd hn
  obtain ⟨x,p,hp,hl,hmin,hmax⟩ := pivot ⟨n,y,h⟩
  obtain ⟨c,hc'⟩ := second_record hd hc hn hp hl hmin hmax
  refine ⟨(first l s x p,c),fun z => ?_⟩
  constructor
  · exact fun h => h.elim (certain_seen hd hc hp hl) (fun ht => ((hc' z).mp ht).1)
  · intro hz
    by_cases ht : certain (band l) (first l s x p) z
    · exact Or.inl ht
    · exact Or.inr ((hc' z).mpr ⟨hz,ht⟩)

end IsolationMonitoring.SI.Front
