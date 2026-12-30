module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRanks

/-!
# Recover CC marks from the shared writer order

Store two tables for the complements of paths in CC saturation and one table
for causal paths. For each session, store a prefix length on each writer chain.
On each chain, count the prefix tests that pass at each position. Store the
count when it costs less than a position. The key lists and tables give the marks
through that key. The size of the three tables depends on the live layout.
`exists_marks` gives the representation for successful window runs.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open History ManyKeys Few Relation

variable {K V S L B d h r : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State}

/-- A live layout, the positions of each key, two tables for CC saturation,
one causal table and the prefix lengths of each session on each writer chain. -/
abbrev Marks (d K V S L B h r : ℕ) :=
  Layout K d S L × (Fin K → Sequence V r) × (Bool → Table S L h) × Table S L h ×
    (Fin S × Fin (2*S) → Fin (B+1))

/-- The tests at a writer position are the session prefixes and three
path prefixes per live position. The latter use both saturation tables
and the causal table. -/
def queries (a : Layout K d S L) (r : Bool → Table S L h) (c : Table S L h)
    (f : Fin S × Fin (2*S) → Fin (B+1)) (q : Fin (2*S)) (j : Fin B) :
    Fin S ⊕ Option Bool × Slot d K → Prop
  | .inl s => j.val < (f (s,q)).val
  | .inr (none,p) => InCut a c (q,j) p
  | .inr (some b,p) => InCut a (r b) (q,j) p

private theorem prefixes (a : Layout K d S L) (r : Bool → Table S L h) (c : Table S L h)
    (f : Fin S × Fin (2*S) → Fin (B+1)) : Prefixes (queries a r c f) := by
  intro q i j t he ht
  rcases t with s | ⟨_ | b,p⟩
  · exact Nat.lt_of_le_of_lt he ht
  · obtain ⟨u,v,hv,x,hx,hj⟩ := ht
    exact ⟨u,v,hv,x,hx,Nat.lt_of_le_of_lt he hj⟩
  · obtain ⟨u,v,hv,x,hx,hj⟩ := ht
    exact ⟨u,v,hv,x,hx,Nat.lt_of_le_of_lt he hj⟩

/-- The writer rank occurs on the requested key and the position lies outside the
complement of the requested path relation. It belongs to the session prefix
or the causal prefix of the version row. -/
def Marked (c : Marks d K V S L B h r) (p : Slot d K) (i : Address d K S)
    (t : Option (Fin K)) : Prop :=
  let f := queries c.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  ∃ z : Fin (2*S) × Fin B, Lists (c.2.1 (t.getD p.1)) (z.1,rank f z.1 z.2) ∧
    ¬ InCut c.1 (c.2.2.1 t.isNone) z p ∧
    match i with
    | .inl s => z.2.val < (c.2.2.2.2 (s,z.1)).val
    | .inr q => InCut c.1 c.2.2.2.1 z q

private def Miss (l : List (Arrival ℕ ℕ)) (strict : Bool) (z u : TxnId) :=
  ¬ (ReflTransGen (satRel (ofTrace l)) u z ∧ (strict = true → u ≠ z))

private theorem miss_ordered (hc : Acyclic (satRel (ofTrace l))) (s : Bool) :
    Ordered l (Miss l s) := by
  rintro a b u v hab h huv ⟨hp,hn⟩
  apply h
  have step {x y} (h : (ofTrace l).so x y) : satRel (ofTrace l) x y :=
    Or.inl (Or.inl h)
  rcases hab with rfl | h₁ <;> rcases huv with rfl | h₂
  · exact ⟨hp,hn⟩
  · refine ⟨hp.head (step h₂),fun _ e => ?_⟩
    subst u
    exact hc.irrefl a ((TransGen.single (step h₂)).trans_left hp)
  · refine ⟨hp.tail (step h₁),fun _ e => ?_⟩
    subst b
    exact hc.irrefl u (TransGen.tail' hp (step h₁))
  · refine ⟨(hp.head (step h₂)).tail (step h₁),fun _ e => ?_⟩
    subst b
    exact hc.irrefl u (TransGen.tail' (hp.head (step h₂)) (step h₁))

private theorem causal_ordered (l : List (Arrival ℕ ℕ)) :
    Ordered l (ReflTransGen (ofTrace l).toAbs.rel) := by
  intro a b u v hab hp huv
  have step {x y} (h : x = y ∨ (ofTrace l).so x y) :
      ReflTransGen (ofTrace l).toAbs.rel x y := by
    rcases h with rfl | h
    · exact .refl
    · exact .single (Or.inl h)
  exact (step hab).trans (hp.trans (step huv))

private def Seen (l : List (Arrival ℕ ℕ)) (z : TxnId) (s : Fin S) :=
  ∃ v, (v ∈ ofTrace l ∧ v.sid = s.val) ∧ ReflTransGen (ofTrace l).toAbs.rel z v

private theorem sessions {b : Layout K V S B} (hb : Placed l (Writer (ofTrace l)) b) :
    ∃ f : Fin S × Fin (2*S) → Fin (B+1), ∀ s i j z,
      At (Writer (ofTrace l)) b i j z → (j.val < (f (s,i)).val ↔ Seen l z s) := by
  classical
  let t (s : Fin S) (i : Fin (2*S)) := Finset.univ.filter fun j : Fin B =>
    ∃ z, At (Writer (ofTrace l)) b i j z ∧ Seen l z s
  let f (s i) := (t s i).sup fun j => j.val+1
  have h (s i) : f s i ≤ B := Finset.sup_le fun j _ => j.isLt
  refine ⟨fun p => ⟨f p.1 p.2,Nat.lt_succ_of_le (h _ _)⟩,?_⟩
  intro s i j z hz
  simp only [f,t,Finset.lt_sup_iff,Finset.mem_filter,Finset.mem_univ,true_and,
    Nat.lt_succ_iff,← Fin.le_def]
  constructor
  · rintro ⟨k,⟨u,hu,v,hv,hp⟩,hk⟩
    refine ⟨v,hv,?_⟩
    rcases hb.ordered hz hu hk with rfl | he
    · exact hp
    · exact hp.head (Or.inl he)
  · exact fun he => ⟨j,⟨z,hz,he⟩,le_rfl⟩

private theorem graph_marks {g : Graph} (hg : Inv (ofTrace l) g)
    (hc : Acyclic (satRel (ofTrace l))) (hn : NamesBelow S K V l) (hf : Fits d K V S σ)
    (hL : 0 < L) (hN : K*d ≤ S*L) (hB : 0 < B) (hV : K*V ≤ S*B)
    (hh : B ≤ L*2^h) (hr : 2*S*min B (S+3*(K*d)+1) ≤ V*2^r) :
    ∃ c : Marks d K V S L B h r, ∀ (p : Slot d K) (i : Address d K S) (t : Option (Fin K)) x j,
      version V σ p = some x → index V σ i = some j → (∃ u, Writer (ofTrace l) x u) →
      (∀ y, j = Sum.inr y → ∃ v, Writer (ofTrace l) y v) →
      (Hits g.le (frontier g j) x (t.map Fin.val) ↔ Marked c p i t) := by
  let H := ofTrace l
  have bounds {x z} (hz : Writer H x z) : z ∈ H ∧ z.sid < S ∧ x.1 < K ∧ x.2 < V := by
    obtain ⟨c,hm,he,ht⟩ := exists_arrival_of_mem_ofTrace (mem_of_writer? hz)
    have hw := lastWrite_of_writer? hz
    rw [ht] at hw
    exact ⟨mem_of_writer? hz,he ▸ (hn c hm).1,hn.of_lastWrite hm hw⟩
  obtain ⟨a,ha⟩ := place (live_bounds hn hf) (live_unique hf) hL hN
  obtain ⟨b,hb⟩ := place bounds writer_unique hB hV
  have into (s) := paths ha hb (miss_ordered hc s) hh
  obtain ⟨out,hout⟩ := paths ha hb (causal_ordered l) hh
  obtain ⟨f,hf'⟩ := sessions hb
  let tests := queries a (fun s => (into s).choose) out f
  have pref : Prefixes tests := prefixes _ _ _ _
  have keys := compressed b pref (r := r) (by
    simpa only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_option,Fintype.card_bool] using hr)
  refine ⟨(a,fun k => (keys k).choose,fun s => (into s).choose,out,f),?_⟩
  intro p i t x j hp hj hx hy
  obtain ⟨u,hu⟩ := hx
  let k := t.getD p.1
  have ht : (t.map Fin.val).getD x.1 = k.val := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hp
    cases t <;> rfl
  have listed (q w) : (∃ v, b (k,v) = some (q,w)) ↔
      ∃ v z, Located b (k.val,v) q w ∧ Writer H (k.val,v) z := by
    constructor
    · rintro ⟨v,hv⟩
      have he : Located b (k.val,v.val) q w := ⟨(k,v),rfl,hv⟩
      obtain ⟨z,hz⟩ := (hb.used _).mp ⟨_,_,he⟩
      exact ⟨v.val,z,he,hz⟩
    · rintro ⟨v,z,⟨⟨k',v'⟩,e,he⟩,_⟩
      obtain rfl : k' = k := Fin.ext (Prod.mk.inj e).1
      exact ⟨v',he⟩
  have path (q w z) (hz : At (Writer H) b q w z) :
      ¬ InCut a (into t.isNone).choose (q,w) p ↔
        ReflTransGen (satRel H) u z ∧ (t.isNone = true → u ≠ z) := by
    rw [(into t.isNone).choose_spec p u q w z ((live_iff hf hp).mpr hu) hz,Miss,not_not]
  unfold Marked
  erw [(keys k).choose_spec]
  case a =>
    intro q v w h
    refine and_congr (not_congr (h (.inr (some t.isNone,p)))) ?_
    cases i with
    | inl s => exact h (.inl s)
    | inr y => exact h (.inr (none,y))
  cases i with
  | inl s =>
    obtain rfl : Sum.inl s.val = j := Option.some.inj hj
    rw [frontier,hits_from hg hc hu (hg.sess _),ht,Option.isNone_map]
    constructor
    · rintro ⟨z,v,hz,he,hd,hs⟩
      obtain ⟨q,w,hw⟩ := (hb.used _).mpr ⟨z,hz⟩
      have atz : At (Writer H) b q w z := ⟨_,hw,hz⟩
      exact ⟨(q,w),(listed q w).mpr ⟨v,z,hw,hz⟩,(path q w z atz).mpr ⟨he,hd⟩,
        (hf' s q w z atz).mpr hs⟩
    · rintro ⟨⟨q,w⟩,ht',he,hs⟩
      obtain ⟨v,z,hw,hz⟩ := (listed q w).mp ht'
      have atz : At (Writer H) b q w z := ⟨_,hw,hz⟩
      obtain ⟨hp',hd⟩ := (path q w z atz).mp he
      exact ⟨z,v,hz,hp',hd,(hf' s q w z atz).mp hs⟩
  | inr y =>
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨u',hu'⟩ := hy v rfl
    have back (q w z) := hout y u' q w z ((live_iff hf hv).mpr hu')
    rw [frontier,hits_via hg hc hu hu',ht,Option.isNone_map]
    constructor
    · rintro ⟨z,v,hz,he,hd,hs⟩
      obtain ⟨q,w,hw⟩ := (hb.used _).mpr ⟨z,hz⟩
      have atz : At (Writer H) b q w z := ⟨_,hw,hz⟩
      exact ⟨(q,w),(listed q w).mpr ⟨v,z,hw,hz⟩,(path q w z atz).mpr ⟨he,hd⟩,
        (back q w z atz).mpr hs⟩
    · rintro ⟨⟨q,w⟩,ht',he,hs⟩
      obtain ⟨v,z,hw,hz⟩ := (listed q w).mp ht'
      have atz : At (Writer H) b q w z := ⟨_,hw,hz⟩
      obtain ⟨hp',hd⟩ := (path q w z atz).mp he
      exact ⟨z,v,hz,hp',hd,(back q w z atz).mp hs⟩

/-- Assume a successful window run on `Admissible.stale d` with `NamesBelow S K V`
and `2 ≤ d`. Take positive lengths `L,B` with `K*d ≤ S*L`, `K*V ≤ S*B`,
`B ≤ L*2^h` and `2*S*min B (S+3*(K*d)+1) ≤ V*2^r`.
One code gives all marks at occupied positions. -/
theorem exists_marks (hd : 2 ≤ d) (hw : Admissible.stale d l) (hn : NamesBelow S K V l)
    (hs : (windowChecker d).run l = some σ)
    (hL : 0 < L) (hN : K*d ≤ S*L) (hB : 0 < B) (hV : K*V ≤ S*B)
    (hh : B ≤ L*2^h) (hr : 2*S*min B (S+3*(K*d)+1) ≤ V*2^r) :
    ∃ c : Marks d K V S L B h r, ∀ (p : Slot d K) (i : Address d K S) (t : Option (Fin K)) x j,
      version V σ p = some x → index V σ i = some j →
      ((j,x,t.map Fin.val) ∈ σ.paths ↔ Marked c p i t) := by
  have ht := sim_run hd hw
  rw [hs] at ht
  obtain ⟨g,he⟩ : ∃ g, checker.run l = some g := by
    cases he : checker.run l with
    | none => rw [he] at ht; exact False.elim ht
    | some g => exact ⟨_,rfl⟩
  rw [he,Sim] at ht
  obtain ⟨hsat,hg⟩ := (ManyKeys.run_spec hw.1).2 g he
  obtain ⟨c,hc⟩ := graph_marks hg ((sat_iff_acyclic le_rfl).mp hsat) hn
    (fits_run hw hn hs) hL hN hB hV hh hr
  refine ⟨c,?_⟩
  intro p i t x j hp hj
  have mem {p : Slot d K} {x} (e : version V σ p = some x) :
      x ∈ σ.cells.image Prod.fst := by
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp e
    exact Finset.mem_image.mpr ⟨_,mem_value hw,rfl⟩
  have row : keep (σ.cells.image Prod.fst) j = true := by
    cases i with
    | inl s => obtain rfl : Sum.inl s.val = j := Option.some.inj hj; rfl
    | inr q =>
      obtain ⟨y,hq,rfl⟩ := Option.map_eq_some_iff.mp hj
      exact decide_eq_true (mem hq)
  rw [ht.2,and_iff_right row,and_iff_right (mem hp)]
  refine hc p i t x j hp hj ((hg.vers x).mp (ht.1.subset he (mem hp))) ?_
  rintro y rfl
  exact (hg.vers y).mp (ht.1.subset he (of_decide_eq_true row))

end IsolationMonitoring.Optimal.CC.Window.All
