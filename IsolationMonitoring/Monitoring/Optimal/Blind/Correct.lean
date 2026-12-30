module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Rank
public import IsolationMonitoring.Monitoring.ArrivalOrder
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Correctness of the writer search

Give a writer the rank of each version that it writes. Give a transaction without
writes the maximum rank of its sources, with zero for the empty set. Order by these
numbers and use arrival order for ties. A strict total extension gives a commit order.
For each level, the proof uses both snapshot tests to verify its axiom for this commit order.

`monitors_writerFirst` gives correctness on all writer-first inputs for SI and SER.
`monitors` gives correctness on `Admissible.stale d` for every depth.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History Relation Incremental
open CC.ManyKeys (Writer)

variable {H : History ℕ ℕ} {σ : State} {x y z : Version} {t u v : TxnId}
  {I : Level} {co : TxnId → TxnId → Prop} {f : Version → ℕ} {l : List (Arrival ℕ ℕ)}

private def stamp (H : History ℕ ℕ) (f : Version → ℕ) (t : TxnId) :=
  (sources H t ∪ (H.txn t).writes).sup f

private theorem stamp_writer (h : Tracks H σ) (hf : σ.Valid I f) (hx : Writer H x t) :
    stamp H f t = f x := by
  have ht := mem_of_writer? hx
  have hw : x ∈ (H.txn t).writes := Txn.mem_writes.mpr (lastWrite_of_writer? hx)
  apply le_antisymm _ (Finset.le_sup (Finset.mem_union_right _ hw))
  apply Finset.sup_le_iff.mpr
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · exact (hf.2.1 (y,x) ((h.prior y x).mpr ⟨t,ht,hy,hw⟩)).le
  · have hm : y ∈ σ.domain := h.domain.mpr ⟨t,ht,hy⟩
    exact ((hf.1 y hm x (h.mem hx)).mpr ((h.same y x).mpr ⟨t,ht,hy,hw⟩)).le

private theorem stamp_rel (h : Tracks H σ) (hf : σ.Valid I f) (hr : H.toAbs.rel u t) :
    stamp H f u ≤ (sources H t).sup f := by
  rcases hr with hs | hw
  · apply Finset.sup_mono
    intro x hx
    apply mem_sources.mpr
    left
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases mem_sources.mp hx with ⟨a,ha,hm⟩ | hm
      · exact ⟨a, so_trans ha hs, hm⟩
      · exact ⟨u,hs,Finset.mem_union_left _ (List.mem_toFinset.mpr hm)⟩
    · exact ⟨u,hs,Finset.mem_union_right _ hx⟩
  · obtain ⟨k,hk⟩ := AbsHistory.wr_iff.mp hw
    obtain ⟨v,hv,he⟩ := mem_toAbs_reads.mp hk
    rw [stamp_writer (x := (k,v)) h hf he]
    exact Finset.le_sup (mem_sources.mpr (.inr hv))

private theorem extend (hw : Admissible.writerFirst l) (h : Tracks (ofTrace l) σ)
    (hf : σ.Valid I f) :
    ∃ co : TxnId → TxnId → Prop, IsStrictTotalOrder TxnId co ∧
      (ofTrace l).toAbs.rel ≤ co ∧
      ∀ u v, co u v → stamp (ofTrace l) f u ≤ stamp (ofTrace l) f v := by
  let s := stamp (ofTrace l) f
  let r := fun a b => s a < s b ∨ (s a = s b ∧ arrivalPos l a < arrivalPos l b)
  have : IsStrictOrder TxnId r :=
    { irrefl := by intro a; unfold r; omega
      trans := by intro a b c; unfold r; omega }
  obtain ⟨co,ho,he⟩ := Acyclic.exists_strictTotalOrder
    (acyclic_of_le_strictOrder (r := r) (s := r) le_rfl)
  refine ⟨co,ho,?_,?_⟩
  · intro a b hab
    have hle : s a ≤ s b := (stamp_rel h hf hab).trans (Finset.sup_mono
      (Finset.subset_union_left (s₂ := ((ofTrace l).txn b).writes)))
    exact he _ _ (hle.lt_or_eq.imp_right fun e => ⟨e,rel_forward hw hab⟩)
  · intro a b hab
    by_contra! hlt
    exact Std.Irrefl.irrefl (r := co) a (IsTrans.trans _ _ _ hab (he b a (.inl hlt)))

private theorem observed_le (h : Tracks H σ) (hf : σ.Valid I f)
    (ht : t ∈ H) (hx : x ∈ (H.txn t).extReads) (hz : z ∈ σ.domain) (hk : z.1 = x.1)
    (hle : f z ≤ (sources H t).sup f) : f z ≤ f x := by
  by_contra! hlt
  have hs : f z - 1 < (sources H t).sup f := by omega
  obtain ⟨y,hy,hy'⟩ := Finset.lt_sup_iff.mp hs
  exact hlt.not_ge (hf.2.2.1 (y,x) ((h.observed y x).mpr ⟨t,ht,hy,hx⟩)
    z hz hk (show f z ≤ f y by omega))

private theorem level_cases (hi : .si ≤ I) : I = .si ∨ I = .ser := by
  cases I <;> simp_all [Level.le_def,Level.rank]

private theorem version_order (h : Tracks H σ) (hd : H.Differentiated) (hf : σ.Valid I f)
    [IsStrictTotalOrder TxnId co] (hm : ∀ a b, co a b → stamp H f a ≤ stamp H f b)
    (hx : Writer H x u) (hy : Writer H y v) : co u v ↔ f x < f y := by
  have eq := (hf.1 x (h.mem hx) y (h.mem hy)).trans (h.same_iff hd hx hy)
  constructor
  · intro he
    have hle := hm _ _ he
    rw [stamp_writer h hf hx,stamp_writer h hf hy] at hle
    exact hle.lt_of_ne fun e => Std.Irrefl.irrefl (r := co) v (eq.mp e ▸ he)
  · intro hlt
    by_contra hn
    apply hlt.ne
    apply eq.mpr
    apply Std.Trichotomous.trichotomous (r := co) u v hn
    intro he
    have hle := hm _ _ he
    rw [stamp_writer h hf hx,stamp_writer h hf hy] at hle
    exact hlt.not_ge hle

private theorem read_limit (hi : .si ≤ I) (h : Tracks H σ) (hd : H.Differentiated)
    (hf : σ.Valid I f) [IsStrictTotalOrder TxnId co]
    (hm : ∀ a b, co a b → stamp H f a ≤ stamp H f b)
    (ht : t ∈ H) (hx : x ∈ (H.txn t).extReads) (hz : Writer H z v)
    (hk : z.1 = x.1) {j : ℕ} (hp : I.premise H.toAbs co v t j) : f z ≤ f x := by
  have hstar {a : TxnId} (ha : ReflTransGen co v a) : f z ≤ stamp H f a := by
    rw [← stamp_writer h hf hz]
    induction ha with
    | refl => exact le_rfl
    | tail _ he ih => exact ih.trans (hm _ _ he)
  have bound := observed_le h hf ht hx (h.mem hz) hk
  have pair (w : Version) (hw : Writer H w t) : (x,w) ∈ σ.update :=
    (h.update _ _).mpr ⟨t,ht,hx,Txn.mem_writes.mpr (lastWrite_of_writer? hw)⟩
  rcases level_cases hi with rfl | rfl
  · rcases hp with ⟨a,ha,he⟩ | ⟨a,k,ha,he,h₁,h₂⟩
    · exact bound ((hstar ha).trans (stamp_rel h hf he))
    obtain ⟨b,hb⟩ := exists_writer_of_writes hd h₁
    obtain ⟨c,hc⟩ := exists_writer_of_writes hd h₂
    have hle := hstar ha
    rw [stamp_writer (x := (k,b)) h hf hb] at hle
    apply hf.2.2.2 _ (pair (k,c) hc) z (h.mem hz) hk
    exact ⟨(k,b),h.mem (x := (k,b)) hb,rfl,hle,
      (version_order (x := (k,b)) (y := (k,c)) h hd hf hm hb hc).mp he⟩
  · by_cases hw : (H.txn t).writes = ∅
    · have hle := hm v t hp
      rw [stamp_writer h hf hz] at hle
      exact bound (by simpa [stamp, hw] using hle)
    obtain ⟨w,hw⟩ := Finset.ne_empty_iff_nonempty.mp hw
    have he : Writer H w t := (writer?_eq_some_iff hd).mpr ⟨ht,Txn.mem_writes.mp hw⟩
    exact hf.2.2.2 _ (pair w he) z (h.mem hz) hk
      ((version_order h hd hf hm hz he).mp hp)

/-- For SI and SER, a valid assignment for the tables of a writer-first input
gives a commit order for its history. -/
theorem sat_of_valid (hi : .si ≤ I) (hw : Admissible.writerFirst l)
    (h : Tracks (ofTrace l) σ) (hf : σ.Valid I f) : ofTrace l ⊨ I := by
  obtain ⟨co,ho,hr,hm⟩ := extend hw h hf
  refine ⟨co,ho,hr,?_⟩
  intro t j k u v hread hn hwrite hp
  have hmem := List.mem_of_getElem? hread
  obtain ⟨b,hb,hu⟩ := mem_toAbs_reads.mp hmem
  obtain ⟨c,hv⟩ := exists_writer_of_writes hw.1 hwrite
  have hle := read_limit (z := (k,c)) hi h hw.1 hf hm (mem_of_mem_reads hmem) hb hv rfl hp
  apply (version_order (x := (k,c)) (y := (k,b)) h hw.1 hf hm hv hu).mpr
  apply hle.lt_of_ne
  exact fun e => hn ((h.same_iff (x := (k,c)) (y := (k,b)) hw.1 hv hu).mp
    ((hf.1 _ (h.mem (x := (k,c)) hv) _ (h.mem (x := (k,b)) hu)).mp e))

/-- The checker monitors SI or SER on all writer-first inputs, with any number
of sessions and any arrival staleness. -/
theorem monitors_writerFirst (hi : .si ≤ I) :
    (checker I).Monitors I Admissible.writerFirst := by
  intro l hw
  have h := tracks_run I l
  constructor
  · intro he
    obtain ⟨f,hf⟩ := State.valid_of_accepts (σ := (checker I).run l) (I := I) he
    exact sat_of_valid hi hw h hf
  · exact accepts_of_sat hi h hw.1 hw.readsResolved

/-- At each depth `d`, the checker monitors SI or SER on all of `stale d`. -/
theorem monitors (hi : .si ≤ I) (d : ℕ) :
    (checker I).Monitors I (Admissible.stale d) :=
  fun l hl => monitors_writerFirst hi l hl.1

end IsolationMonitoring.Optimal.Blind
