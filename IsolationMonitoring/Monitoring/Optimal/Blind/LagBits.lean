module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Bounds
public import IsolationMonitoring.Monitoring.Optimal.Blind.Lag
public import IsolationMonitoring.Monitoring.Optimal.Blind.Narrow
public import IsolationMonitoring.Monitoring.Optimal.Blind.Schedule

/-!
# Linear space in the value limit at fixed depth

Between writes the window stays fixed. A block of read-only arrivals needs two
relations on the sessions and the window positions. The first gives the versions
read by each session. The second gives the observations from within the block.
The first relation and the tables before the block determine observations whose
source is a version that the reading session had already read or written before
the block.

There are at most `K*V` arrivals with writes. Count each by the session, the read
positions and the written keys. Count the last window separately. This gives
`Lag.bits` bits under the name limits on `stale d`. The bound counts states after
each prefix. It gives no bound on the time or extra space of a step or verdict.

`monitors_tightBits` fixes `d ≥ 2`, `K ≥ 4` and `S ≥ 1` and varies `V ≥ 2`.
`monitors_tightBits_narrow` uses `d ≥ 2`, `K ≥ 3`, and `S ≥ 2`.
Both statements give correctness and a comparison with lower bound `V-1` for
SI and SER.

`usesBits_packed` counts the session of each writer with a ceiling logarithm.
For each block it also permits a code by first and last reads. `wide_bounds`
uses this code and the lower bound `(K-3)*(V-1)`.
For `K ≥ 5` and `V ≥ 4`, `schedule_bounds` includes the cost of choosing the
position of each data key in each round. The ratio bound is linear in `K`
for fixed `d` and `S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.Lag

open Finset History Staleness OnlineChecker
open CC.Window (Cell Recent)
open CC.Table (row mem_row)

variable {d S K V n : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ}
  {s : ℕ} {R : Finset Version} {I : Level}

private abbrev Block := Finset (ℕ × Version) × Finset (Version × Version)

private def cross (σ : State) (D : Finset (ℕ × Version)) :=
  D.biUnion fun p => σ.past p.1 ×ˢ {p.2}

private def fill (σ : State) (B : Block) : State :=
  { σ with seen := σ.seen ∪ B.1, observed := σ.observed ∪ B.2 ∪ cross σ B.1 }

private def add (B : Block) (s : ℕ) (R : Finset Version) : Block :=
  (B.1 ∪ ({s} ×ˢ R), B.2 ∪ ((row B.1 s ∪ R) ×ˢ R))

private theorem blank (σ : State) : fill σ (∅,∅) = σ := by
  simp [fill,cross]

private theorem read_only (σ : State) (B : Block) (s : ℕ) (R : Finset Version) :
    advance (fill σ B) s R ∅ = fill σ (add B s R) := by
  have sh : shift ∅ = id := by funext x; simp [shift]
  have eq (τ : State) : rename τ id = τ := by
    have e : Prod.map (id : Version → Version) (id : Version → Version) = id := rfl
    have g : Prod.map (id : ℕ → ℕ) (id : Version → Version) = id := rfl
    simp [rename,e,g]
  have past : (fill σ B).past s = σ.past s ∪ row B.1 s := by
    ext x
    simp [fill,row,State.past]
  have join : cross σ (B.1 ∪ ({s} ×ˢ R)) = cross σ B.1 ∪ (σ.past s ×ˢ R) := by
    unfold cross
    rw [union_biUnion]
    congr 1
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨t,z⟩,ht,hz⟩ := mem_biUnion.mp h
      simp only [mem_product,mem_singleton] at ht hz
      obtain ⟨rfl,hr⟩ := ht
      obtain ⟨hx,rfl⟩ := hz
      exact mk_mem_product hx hr
    · intro h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      exact mem_biUnion.mpr ⟨(s,y),mk_mem_product (mem_singleton_self _) hy,
        mk_mem_product hx (mem_singleton_self _)⟩
  rw [advance,sh,eq,image_id,image_empty]
  simp only [record,past,add,union_empty,product_empty]
  simp only [fill,join,union_product]
  simp only [union_assoc,union_left_comm,union_comm]

private abbrev window (d K : ℕ) := range K ×ˢ range d

/- In a block, number each read by the number of distinct versions that
its session has read up to and including the transaction. A first read
strictly increases this number. Use zero for an absent version. -/
private def Times (B : Block) (t : ℕ → Version → ℕ × ℕ) : Prop :=
  (∀ s x, (s,x) ∈ B.1 ↔ 0 < (t s x).1) ∧
  (∀ s x, (t s x).1 ≤ (row B.1 s).card ∧ (t s x).2 ≤ (row B.1 s).card) ∧
  ∀ x y, (x,y) ∈ B.2 ↔ ∃ s, (s,x) ∈ B.1 ∧ (s,y) ∈ B.1 ∧ (t s x).1 ≤ (t s y).2

private theorem add_times {B : Block} {t : ℕ → Version → ℕ × ℕ} (ht : Times B t)
    (s : ℕ) (R : Finset Version) : ∃ u, Times (add B s R) u := by
  let c := (row B.1 s ∪ R).card
  have row_add : row (add B s R).1 s = row B.1 s ∪ R := by
    ext x
    simp [mem_row,add]
  let u := fun (a : ℕ) (x : Version) =>
    if a = s ∧ x ∈ R then (if (s,x) ∈ B.1 then (t s x).1 else c,c) else t a x
  have mono (a : ℕ) : (row B.1 a).card ≤ (row (add B s R).1 a).card :=
    card_le_card fun _ hx => mem_row.mpr (mem_union_left _ (mem_row.mp hx))
  have old (x : Version) : (t s x).1 ≤ c := (ht.2.1 s x).1.trans
    (card_le_card subset_union_left)
  have keep {a x} (h : (a,x) ∈ B.1) : (u a x).1 = (t a x).1 := by
    by_cases ha : a = s
    · subst a
      by_cases hx : x ∈ R <;> simp [u,hx,h]
    simp [u,ha]
  have new (x : Version) : (u s x).1 ≤ c := by
    unfold u
    split_ifs <;> first | exact le_rfl | exact old x
  refine ⟨u,?_,?_,?_⟩
  · intro a x
    by_cases h : a = s ∧ x ∈ R
    · obtain ⟨rfl,hx⟩ := h
      have hc : 0 < c := card_pos.mpr ⟨x,mem_union_right _ hx⟩
      by_cases he : (a,x) ∈ B.1 <;> simp [add,u,hx,he,hc,← ht.1]
    simp only [add,mem_union,mem_product,mem_singleton,h,or_false,u,ite_false,ht.1]
  · intro a x
    by_cases h : a = s ∧ x ∈ R
    · obtain ⟨rfl,hx⟩ := h
      rw [row_add]
      exact ⟨new x,by simp [u,hx,c]⟩
    simpa [u,h] using And.intro ((ht.2.1 a x).1.trans (mono a))
      ((ht.2.1 a x).2.trans (mono a))
  · intro x y
    change (x,y) ∈ B.2 ∪ ((row B.1 s ∪ R) ×ˢ R) ↔ _
    rw [mem_union,ht.2.2,mem_product]
    constructor
    · rintro (⟨a,hx,hy,he⟩ | ⟨hx,hy⟩)
      · refine ⟨a,mem_union_left _ hx,mem_union_left _ hy,?_⟩
        rw [keep hx]
        by_cases h : a = s ∧ y ∈ R
        · obtain ⟨rfl,hy⟩ := h
          simpa [u,hy] using old x
        simpa [u,h] using he
      · refine ⟨s,?_,mem_union_right _ (mk_mem_product (mem_singleton_self _) hy),?_⟩
        · rwa [← mem_row,row_add]
        · exact (new x).trans (by simp [u,hy])
    · rintro ⟨a,hx,hy,he⟩
      by_cases ha : a = s
      · subst a
        by_cases h : y ∈ R
        · exact .inr ⟨by rwa [← row_add,mem_row],h⟩
        have hy' : (s,y) ∈ B.1 := by simpa [add,h] using hy
        have he' : (u s x).1 ≤ (t s y).2 := by simpa [u,h] using he
        by_cases hx' : (s,x) ∈ B.1
        · rw [keep hx'] at he'
          exact .inl ⟨s,hx',hy',he'⟩
        have hr : x ∈ R := by simpa [add,hx'] using hx
        have lt : (row B.1 s).card < c := card_lt_card
          ⟨subset_union_left,fun sub => hx' (mem_row.mp (sub (mem_union_right _ hr)))⟩
        have he'' : c ≤ (t s y).2 := by simpa [u,hx',hr] using he'
        exact (not_le.mpr lt (he''.trans (ht.2.1 s y).2)).elim
      exact .inl ⟨a,by simpa [add,Ne.symm ha] using hx,by simpa [add,Ne.symm ha] using hy,
        by simpa [u,ha] using he⟩

private def pairs (d K S : ℕ) : Finset Block :=
  (range S ×ˢ window d K).powerset ×ˢ (window d K ×ˢ window d K).powerset

private noncomputable def blocks (d K S : ℕ) : Finset Block := by
  classical
  exact (pairs d K S).filter fun B => ∃ t, Times B t

private def writers (d K S : ℕ) :=
  range S ×ˢ (window d K).powerset ×ˢ (range K).powerset

private theorem add_mem {B : Block} (hb : B ∈ blocks d K S) (hs : s < S)
    (hr : R ⊆ window d K) : add B s R ∈ blocks d K S := by
  classical
  unfold blocks at hb ⊢
  obtain ⟨hb,t,ht⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨?_,add_times ht s R⟩
  simp only [pairs,mem_product,mem_powerset] at hb ⊢
  have sub : row B.1 s ⊆ window d K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hb.1 (mem_filter.mp hp).1)).2
  exact ⟨union_subset hb.1 (product_subset_product (singleton_subset_iff.mpr
    (mem_range.mpr hs)) hr),union_subset hb.2 (product_subset_product (union_subset sub hr) hr)⟩

private noncomputable def bases (d K S : ℕ) : ℕ → Finset State
  | 0 => {State.empty}
  | n+1 => insert State.empty
      ((bases d K S n ×ˢ blocks d K S ×ˢ writers d K S).image fun p =>
        advance (fill p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2)

private def written (l : List (Arrival ℕ ℕ)) :=
  State.domain ((Blind.checker .ser).run l)

private theorem mem_written {x : Version} :
    x ∈ written l ↔ ∃ b ∈ l, x ∈ b.txn.writes :=
  (tracks_run .ser l).domain.trans (exists_mem_ofTrace_iff (P := fun T => x ∈ T.writes))

private theorem written_le (hn : NamesBelow S K V l) : (written l).card ≤ K*V := by
  have sub : written l ⊆ range K ×ˢ range V := by
    intro x hx
    obtain ⟨b,hb,hw⟩ := mem_written.mp hx
    simpa only [mem_product,mem_range] using hn.of_lastWrite hb (Txn.mem_writes.mp hw)
  simpa only [card_product,card_range] using card_le_card sub

private theorem written_mono (l : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) :
    written l ⊆ written (l ++ [a]) := by
  intro x hx
  obtain ⟨b,hb,hw⟩ := mem_written.mp hx
  exact mem_written.mpr ⟨b,List.mem_append_left _ hb,hw⟩

private theorem written_lt (hl : Admissible.stale d (l ++ [a]))
    (hw : a.txn.writeKeys.toFinset ≠ ∅) : (written l).card < (written (l ++ [a])).card := by
  obtain ⟨k,hk⟩ := ne_empty_iff_nonempty.mp hw
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp
    (Txn.lastWrite_isSome.mpr (List.mem_toFinset.mp hk))
  refine card_lt_card ⟨written_mono _ _,fun h => ?_⟩
  have hx : (k,v) ∈ written (l ++ [a]) :=
    mem_written.mpr ⟨a,by simp,Txn.mem_writes.mpr hv⟩
  obtain ⟨b,hb,he⟩ := mem_written.mp (h hx)
  exact (differentiated_ofTrace_concat_iff.mp hl.1.1).2 b hb k v (Txn.mem_writes.mp he) hv

private theorem cell_bound {C : Finset Cell} (hc : Recent d l C)
    (hn : NamesBelow S K V l) : C ⊆ (range K ×ˢ range V) ×ˢ range d := by
  rintro ⟨x,i⟩ h
  obtain ⟨hi,hx⟩ := (hc x i).mp h
  obtain ⟨b,hb,hw⟩ := mem_versions.mp (List.mem_of_getElem? hx)
  simp only [mem_product,mem_range]
  exact ⟨hn.of_lastWrite hb hw,hi⟩

private theorem represent (I : Level) (hl : Admissible.stale d l) (hn : NamesBelow S K V l)
    (hm : (written l).card ≤ n) :
    ∃ σ ∈ bases d K S n, ∃ B ∈ blocks d K S,
      ((checker d I).run l : Finset Cell × State).2 = fill σ B := by
  have empty : (∅,∅) ∈ blocks d K S := by
    classical
    unfold blocks
    exact mem_filter.mpr ⟨by simp [pairs],fun _ _ => (0,0),by simp [Times]⟩
  induction l using List.reverseRecOn generalizing n with
  | nil =>
    refine ⟨State.empty,?_,(∅,∅),empty,(blank _).symm⟩
    cases n <;> simp [bases]
  | append_singleton l a ih =>
    have hp := hl.of_prefix (List.prefix_append _ _)
    have ⟨hn',hs,_⟩ := namesBelow_concat.mp hn
    let p : Finset Cell × State := (checker d I).run l
    let R := reads p.1 a.txn
    let W := a.txn.writeKeys.toFinset
    have hr : R ⊆ window d K := by
      intro x hx
      obtain ⟨⟨y,i⟩,hy,rfl⟩ := mem_image.mp hx
      have h := cell_bound (run_spec I hp).1 hn' (mem_filter.mp hy).1
      exact mk_mem_product (mem_product.mp (mem_product.mp h).1).1 (mem_product.mp h).2
    rw [OnlineChecker.run_concat]
    change ∃ σ ∈ _, ∃ B ∈ _, advance p.2 a.sid R W = fill σ B
    by_cases hw : W = ∅
    · obtain ⟨σ,hσ,B,hb,he⟩ := ih hp hn' ((card_le_card (written_mono l a)).trans hm)
      change p.2 = fill σ B at he
      exact ⟨σ,hσ,add B a.sid R,add_mem hb hs hr,by rw [he,hw,read_only]⟩
    · have hlt := (written_lt hl hw).trans_le hm
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨σ,hσ,B,hb,he⟩ := ih hp hn' (Nat.le_of_lt_succ hlt)
        have sub : W ⊆ range K := by
          intro k hk
          obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp
            (Txn.lastWrite_isSome.mpr (List.mem_toFinset.mp hk))
          exact mem_range.mpr (hn.of_lastWrite (a := a) (by simp) hv).1
        have h : (a.sid,R,W) ∈ writers d K S :=
          mk_mem_product (mem_range.mpr hs) (mk_mem_product (mem_powerset.mpr hr)
            (mem_powerset.mpr sub))
        refine ⟨advance p.2 a.sid R W,?_,(∅,∅),empty,(blank _).symm⟩
        rw [bases]
        refine mem_insert_of_mem (mem_image.mpr ⟨(σ,B,a.sid,R,W),
          mk_mem_product hσ (mk_mem_product hb h),?_⟩)
        exact congrArg (fun τ => advance τ a.sid R W) he.symm

/-- Count a window, at most `K*V` blocks each followed by a writer, and one last block.
Each block uses `B = S*(K*d)+(K*d)*(K*d)` bits. A writer uses `S+K*d+K` bits.
One extra bit per writer permits a shorter sequence. -/
def bits (d K V S : ℕ) :=
  let D := K*d
  let B := S*D + D*D
  K*V*d + ((B + (S + (D + K)) + 1)*(K*V) + B)

private theorem pairs_bound (d K S : ℕ) :
    (blocks d K S).card ≤ 2^(S*(K*d) + K*d*(K*d)) := by
  classical
  unfold blocks
  apply (card_filter_le _ _).trans
  simp [pairs,window,Nat.pow_add]

private theorem restricted {B : Block} (h : B ∈ blocks d K S) :
    B.1 ⊆ range S ×ˢ window d K ∧ ∃ t, Times B t := by
  classical
  unfold blocks at h
  obtain ⟨hp,ht⟩ := mem_filter.mp h
  exact ⟨mem_powerset.mp (mem_product.mp hp).1,ht⟩

private theorem time_bound (d K S : ℕ) :
    (blocks d K S).card ≤ 2^(2*(S*(K*d))*Nat.clog 2 (K*d+1)) := by
  let T := range S ×ˢ window d K
  let A := ↥(blocks d K S)
  have exists_t (B : A) : ∃ t, Times B.val t := (restricted B.property).2
  choose t ht using exists_t
  have bound (B : A) (s : ℕ) : (row B.val.1 s).card ≤ K*d := by
    have sub : row B.val.1 s ⊆ window d K := fun _ hx =>
      (mem_product.mp ((restricted B.property).1 (mem_row.mp hx))).2
    simpa only [window,card_product,card_range] using card_le_card sub
  let F := Fin (K*d+1)
  let code (B : A) (p : ↥T) : F × F :=
    let h := (ht B).2.1 p.val.1 p.val.2
    (⟨_,Nat.lt_succ_of_le (h.1.trans (bound B _))⟩,
      ⟨_,Nat.lt_succ_of_le (h.2.trans (bound B _))⟩)
  have inj : Function.Injective code := by
    intro B C he
    have same {s x} (hx : (s,x) ∈ T) : t B s x = t C s x :=
      congrArg (fun q : F × F => (q.1.val,q.2.val)) (congrFun he ⟨(s,x),hx⟩)
    have seen (s x) : (s,x) ∈ B.val.1 ↔ (s,x) ∈ C.val.1 := by
      by_cases h : (s,x) ∈ T
      · rw [(ht B).1,(ht C).1,same h]
      exact ⟨fun hx => (h ((restricted B.property).1 hx)).elim,
        fun hx => (h ((restricted C.property).1 hx)).elim⟩
    apply Subtype.ext
    apply Prod.ext
    · ext ⟨s,x⟩
      exact seen s x
    ext ⟨x,y⟩
    rw [(ht B).2.2,(ht C).2.2]
    apply exists_congr
    intro s
    rw [seen,seen]
    by_cases hx : (s,x) ∈ C.val.1
    · by_cases hy : (s,y) ∈ C.val.1
      · rw [same ((restricted C.property).1 hx),same ((restricted C.property).1 hy)]
      simp [hy]
    simp [hx]
  have size := Fintype.card_le_of_injective code inj
  simp only [A,T,F,window,Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,card_product,card_range,← Nat.pow_two,← Nat.pow_mul] at size
  exact size.trans (pow_le_two_pow_clog _ _)

/-- Count one read-only block for `S` sessions and `D` positions.
Use the smaller of two costs. One records the two relations. The other records
the counts of distinct versions at the first and last reads of each position
by each session, with zero for a position that the session does not read. -/
def blockBits (D S : ℕ) := min (S*D+D*D) (2*(S*D)*Nat.clog 2 (D+1))

private theorem blocks_card (d K S : ℕ) :
    (blocks d K S).card ≤ 2^blockBits (K*d) S := by
  unfold blockBits
  rcases le_total (S*(K*d)+K*d*(K*d)) (2*(S*(K*d))*Nat.clog 2 (K*d+1)) with h | h
  · rw [min_eq_left h]
    exact pairs_bound d K S
  rw [min_eq_right h]
  exact time_bound d K S

/-- Count the window, up to `K*V` blocks with writers and a final block.
Each block uses `blockBits (K*d) S` bits. A writer uses `Nat.clog 2 S` bits for
the session, `K*d+K` for its reads and writes and one bit for a shorter sequence. -/
def packedBits (d K V S : ℕ) :=
  let D := K*d
  let B := blockBits D S
  K*V*d + ((B + (Nat.clog 2 S + (D + K)) + 1)*(K*V) + B)

private theorem writers_card (d K S : ℕ) :
    (writers d K S).card ≤ 2^(Nat.clog 2 S + (K*d + K)) := by
  simp only [writers,window,card_product,card_powerset,card_range,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two _)

private theorem bases_card (d K S n : ℕ) :
    (bases d K S n).card ≤ 2^((blockBits (K*d) S + (Nat.clog 2 S + (K*d + K)) + 1)*n) := by
  induction n with
  | zero => simp [bases]
  | succ n ih =>
    rw [bases]
    apply (card_insert_le _ _).trans
    apply (Nat.succ_le_succ card_image_le).trans
    rw [card_product,card_product]
    apply (Nat.succ_le_succ
      (Nat.mul_le_mul ih (Nat.mul_le_mul (blocks_card d K S) (writers_card d K S)))).trans
    rw [Nat.mul_succ,← Nat.pow_add,← Nat.pow_add]
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr (by omega)

/-- For all depths, name limits and level parameters, the lag checker has a code of
`packedBits d K V S` bits on `stale d` with `NamesBelow S K V`. -/
theorem usesBits_packed (I : Level) (d K V S : ℕ) :
    (checker d I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (packedBits d K V S) := by
  let D := (bases d K S (K*V) ×ˢ blocks d K S).image fun p => fill p.1 p.2
  let U := ((range K ×ˢ range V) ×ˢ range d).powerset ×ˢ D
  have mem (l) (hl : Admissible.stale d l ∧ NamesBelow S K V l) :
      ((checker d I).run l : Finset Cell × State) ∈ U := by
    obtain ⟨σ,hσ,B,hb,he⟩ := represent I hl.1 hl.2 (written_le hl.2)
    exact mem_product.mpr ⟨mem_powerset.mpr (cell_bound (run_spec I hl.1).1 hl.2),
      mem_image.mpr ⟨(σ,B),mk_mem_product hσ hb,he.symm⟩⟩
  have size : Fintype.card U ≤ Fintype.card (Fin (2 ^ packedBits d K V S)) := by
    rw [Fintype.card_coe,Fintype.card_fin,card_product,card_powerset,card_product,card_product,
      card_range,card_range,card_range]
    simp only [packedBits,Nat.pow_add]
    apply Nat.mul_le_mul_left
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (bases_card d K S _) (blocks_card d K S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let enc (p : Finset Cell × State) : Fin (2 ^ packedBits d K V S) :=
    if h : p ∈ U then e ⟨p,h⟩ else ⟨0,Nat.two_pow_pos _⟩
  have eq (p) (h : p ∈ U) : enc p = e ⟨p,h⟩ := dite_eq_left h
  refine ⟨enc, fun l r hl hr he => ?_⟩
  rw [eq _ (mem l hl),eq _ (mem r hr)] at he
  exact congrArg Subtype.val (e.injective he)

/-- For all depths and name limits, `packedBits` is at most `bits`. -/
theorem packedBits_le_bits (d K V S : ℕ) : packedBits d K V S ≤ bits d K V S := by
  have hc : Nat.clog 2 S ≤ S := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hb : blockBits (K*d) S ≤ S*(K*d)+K*d*(K*d) := min_le_left _ _
  simp only [packedBits,bits]
  gcongr

/-- At every depth, for all name limits and any level parameter, the window and lag
tables of `Lag.checker d I` on `stale d` with `NamesBelow S K V` have a code of
`Lag.bits d K V S` bits. Its size is independent of the number of read-only arrivals. -/
theorem usesBits (I : Level) (d K V S : ℕ) :
    (checker d I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (bits d K V S) :=
  (usesBits_packed I d K V S).mono_bits (packedBits_le_bits d K V S)

/-- For SI or SER with `d,V ≥ 2`, `K ≥ 4` and `S ≥ 1`, the checker with lag tables
monitors all of `stale d`. On this set with `NamesBelow S K V`, its states fit in
`Lag.bits d K V S` bits. Every checker correct on all of `stale d` needs at least
the maximum of `Blind.lower d K V S` and `V-1` bits there. The family for `V-1`
uses session 0 for its inputs and session 1 for its probes. -/
theorem linear_bounds (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 4 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S) :
    (checker d I).Monitors I (Admissible.stale d) ∧
    (checker d I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (bits d K V S) ∧
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (max (lower d K V S) (V-1)) := by
  refine ⟨monitors hi d,usesBits I d K V S,fun C hc b hb => ?_⟩
  exact max_le ((bounds hi hd (by omega) hv hs).2.2 C hc b hb)
    (needsBits_slots hi hd hk (by omega) hs C hc b hb)

/-- Let `I` be SI or SER. Fix `d ≥ 2`, `K ≥ 4` and `S ≥ 1`. The lag checker monitors
`I` on all of `stale d`. For every `V ≥ 2`, each checker correct there needs at least `V-1` bits
on that set with `NamesBelow S K V`. The lag code uses `K*(d+B+S+D+K+1)` times this
bound plus `bits d K 1 S`, where `D = K*d` and `B = S*D+D*D`.
The inputs use session 0 and the separating probes use session 1. -/
theorem monitors_tightBits (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 4 ≤ K) (hs : 1 ≤ S) :
    let D := K*d
    let B := S*D + D*D
    (checker d I).Monitors I (Admissible.stale d) ∧
    (checker d I).TightBits I (Admissible.stale d)
      (fun (V : {v : ℕ // 2 ≤ v}) l => Admissible.stale d l ∧ NamesBelow S K V.val l)
      (fun V => V.val-1) (K*(d+B+S+D+K+1)) (bits d K 1 S) := by
  refine ⟨monitors hi d,fun V => (usesBits I d K V.val S).mono_bits ?_,
    fun V => needsBits_slots hi hd hk (by have := V.property; omega) hs⟩
  obtain ⟨_ | v,hv⟩ := V
  · omega
  simp only [bits,Nat.succ_sub_one]
  exact le_of_eq (by ring)

/-- Let `I` be SI or SER. Fix `d ≥ 2`, `K ≥ 3`, and `S ≥ 2`. The lag checker monitors
`I` on all of `stale d`. For every `V ≥ 2`, each checker correct there needs at least
`V-1` bits on `NamesBelow S K V`. The lag code uses
`K*(d+B+S+D+K+1)` times this bound plus `bits d K 1 S`, where
`D = K*d` and `B = S*D+D*D`. -/
theorem monitors_tightBits_narrow (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hs : 2 ≤ S) :
    let D := K*d
    let B := S*D + D*D
    (checker d I).Monitors I (Admissible.stale d) ∧
    (checker d I).TightBits I (Admissible.stale d)
      (fun (V : {v : ℕ // 2 ≤ v}) l => Admissible.stale d l ∧ NamesBelow S K V.val l)
      (fun V => V.val-1) (K*(d+B+S+D+K+1)) (bits d K 1 S) := by
  refine ⟨monitors hi d,fun V => (usesBits I d K V.val S).mono_bits ?_,
    fun V => Narrow.needsBits_narrow hi hd hk (by have := V.property; omega) hs⟩
  obtain ⟨_ | v,hv⟩ := V
  · omega
  simp only [bits,Nat.succ_sub_one]
  exact le_of_eq (by ring)

/-- For SI or SER, `d,V ≥ 2`, `K ≥ 4` and `S ≥ 1`, the lag checker monitors all of
`stale d`. On this set with `NamesBelow S K V`, it uses `packedBits d K V S` bits.
Every checker correct on all of `stale d` needs at least the maximum of `lower`
and `(K-3)*(V-1)` there. For the latter bound session 0 carries the inputs and
session 1 the probes. The last inequality bounds the code by a multiple of
this product plus the cost of one block. -/
theorem wide_bounds (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 4 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S) :
    let D := K*d
    let B := blockBits D S
    let W := (K-3)*(V-1)
    (checker d I).Monitors I (Admissible.stale d) ∧
    (checker d I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (packedBits d K V S) ∧
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (max (lower d K V S) W) ∧
    packedBits d K V S ≤ 8*(d+B+Nat.clog 2 S+D+K+1)*W+B := by
  refine ⟨monitors hi d,usesBits_packed I d K V S,fun C hc b hb =>
    max_le ((bounds hi hd (by omega) hv hs).2.2 C hc b hb)
      (needsBits_wide hi hd hk hv hs C hc b hb),?_⟩
  have h := Nat.mul_le_mul (show K ≤ 4*(K-3) by omega) (show V ≤ 2*(V-1) by omega)
  simp only [packedBits]
  calc
    _ = (d+blockBits (K*d) S+Nat.clog 2 S+K*d+K+1)*(K*V)+blockBits (K*d) S := by ring
    _ ≤ (d+blockBits (K*d) S+Nat.clog 2 S+K*d+K+1)*(4*(K-3)*(2*(V-1)))+
        blockBits (K*d) S := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = _ := by ring

private theorem compare_schedule {m n : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ S)
    (hm : 2 ≤ m) (hk : 1 ≤ K) (hu : K ≤ 3*m) (hv : 1 ≤ V) (hw : V ≤ 5*n) :
    packedBits d K V S ≤
      15*(S*(K*d))*(13+4*Nat.clog 2 (3*d+1)) * Nat.clog 2 (m^(m*n)) := by
  let D := K*d
  let A := S*D
  let L := Nat.log 2 m
  let C := Nat.clog 2 (3*d+1)
  have hl : 1 ≤ L := Nat.log_pos Nat.one_lt_two hm
  have cost : m*n*L ≤ Nat.clog 2 (m^(m*n)) := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    rw [Nat.mul_comm,Nat.pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : m ≠ 0)) _).trans
      (Nat.le_pow_clog Nat.one_lt_two _)
  have hD : Nat.clog 2 (D+1) ≤ (2+C)*L := by
    have hx : D+1 ≤ m*(3*d+1) := by
      have h := Nat.mul_le_mul_right d hu
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm m 3]
      exact Nat.add_le_add h (by omega)
    have he : Nat.clog 2 m ≤ L+1 := Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le
    have hc : C ≤ C*L := Nat.le_mul_of_pos_right C hl
    refine (clog_factor hx).trans ?_
    rw [Nat.add_mul]
    change Nat.clog 2 m+C ≤ _
    omega
  have hb : blockBits D S ≤ 2*A*((2+C)*L) :=
    (min_le_right _ _).trans (Nat.mul_le_mul_left _ hD)
  have h₁ : D ≤ A := Nat.le_mul_of_pos_left D hs
  have h₂ : d ≤ D := Nat.le_mul_of_pos_left _ hk
  have h₃ : K ≤ D := Nat.le_mul_of_pos_right _ (by omega)
  have h₄ : Nat.clog 2 S ≤ A := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans
    (Nat.le_mul_of_pos_right S (by omega))
  have small : d+Nat.clog 2 S+D+K+1 ≤ 5*A*L :=
    le_trans (by omega : d+Nat.clog 2 S+D+K+1 ≤ 5*A) (Nat.le_mul_of_pos_right _ hl)
  have extra : blockBits D S ≤ blockBits D S*(K*V) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hk hv)
  have kv := Nat.mul_le_mul hu hw
  calc
    packedBits d K V S = (d+Nat.clog 2 S+D+K+1 + blockBits D S)*(K*V) + blockBits D S := by
      simp only [packedBits,D]
      ring
    _ ≤ (d+Nat.clog 2 S+D+K+1 + blockBits D S)*(K*V) + blockBits D S*(K*V) :=
      Nat.add_le_add_left extra _
    _ = (d+Nat.clog 2 S+D+K+1 + 2*blockBits D S)*(K*V) := by ring
    _ ≤ (5*A*L + 2*(2*A*((2+C)*L)))*(3*m*(5*n)) :=
      Nat.mul_le_mul (Nat.add_le_add small (Nat.mul_le_mul_left _ hb)) kv
    _ = 15*A*(13+4*C)*(m*n*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost

/-- For SI or SER with `d ≥ 2`, `S ≥ 1`, `K ≥ 5` and `V ≥ 4`, let `m = (K-1)/2`
and `n = (V-2)/2`. The lag checker monitors all of `stale d`. On this set with
`NamesBelow S K V`, its code uses `packedBits d K V S` bits. Each checker correct
on all of `stale d` needs at least `Nat.clog 2 (m^(m*n))` bits there. The inputs
use session 0 and the probes use session 1. The code costs at most
`15*S*K*d*(13+4*Nat.clog 2 (3*d+1))` times this lower bound. -/
theorem schedule_bounds (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 5 ≤ K)
    (hv : 4 ≤ V) (hs : 1 ≤ S) :
    let m := (K-1)/2
    let n := (V-2)/2
    let L := Nat.clog 2 (m^(m*n))
    (checker d I).Monitors I (Admissible.stale d) ∧
    (checker d I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (packedBits d K V S) ∧
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l) L ∧
    packedBits d K V S ≤ 15*(S*(K*d))*(13+4*Nat.clog 2 (3*d+1))*L := by
  exact ⟨monitors hi d,usesBits_packed I d K V S,
    needsBits_schedule (m := (K-1)/2) (n := (V-2)/2) hi hd
      (by omega) (by omega) (by omega) hs,
    compare_schedule hd hs (by omega) (by omega) (by omega) (by omega) (by omega)⟩

end IsolationMonitoring.Optimal.Blind.Lag
