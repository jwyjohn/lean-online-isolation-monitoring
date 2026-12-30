module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Bounds
public import IsolationMonitoring.Monitoring.Optimal.Blind.Lag

/-!
# Linear space in the value limit at fixed depth

Between writes the window stays fixed. A block of read-only arrivals needs two
relations on the sessions and the window positions. The first gives the versions
read by each session. The second gives the observations from within the block.
The first relation and the tables before the block determine all observations
whose sources precede the block.

There are at most `K*V` arrivals with writes. Count each by the session, the read
positions and the written keys. Count the last window separately. This gives
`Lag.bits` bits under the name limits on `stale d`. The bound counts states after
each prefix. It gives no bound on the time or extra space of a step or verdict.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.Lag

open Finset History Staleness OnlineChecker
open CC.Window (Cell Recent)

variable {d S K V n : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ}
  {s : ℕ} {R : Finset Version} {I : Level}

private abbrev Block := Finset (ℕ × Version) × Finset (Version × Version)

private def row (D : Finset (ℕ × Version)) (s : ℕ) :=
  (D.filter fun p => p.1 = s).image Prod.snd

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

private def blocks (d K S : ℕ) : Finset Block :=
  (range S ×ˢ window d K).powerset ×ˢ (window d K ×ˢ window d K).powerset

private def writers (d K S : ℕ) :=
  range S ×ˢ (window d K).powerset ×ˢ (range K).powerset

private theorem add_mem {B : Block} (hb : B ∈ blocks d K S) (hs : s < S)
    (hr : R ⊆ window d K) : add B s R ∈ blocks d K S := by
  simp only [blocks,mem_product,mem_powerset] at hb ⊢
  have sub : row B.1 s ⊆ window d K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hb.1 (mem_filter.mp hp).1)).2
  exact ⟨union_subset hb.1 (product_subset_product (singleton_subset_iff.mpr
    (mem_range.mpr hs)) hr),union_subset hb.2 (product_subset_product (union_subset sub hr) hr)⟩

private def bases (d K S : ℕ) : ℕ → Finset State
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
  have empty : (∅,∅) ∈ blocks d K S := by simp [blocks]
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

private theorem blocks_card (d K S : ℕ) :
    (blocks d K S).card = 2^(S*(K*d) + K*d*(K*d)) := by
  simp only [blocks,window,card_product,card_powerset,card_range,Nat.pow_add]

private theorem writers_card (d K S : ℕ) :
    (writers d K S).card ≤ 2^(S + (K*d + K)) := by
  simp only [writers,window,card_product,card_powerset,card_range,Nat.pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private theorem bases_card (d K S n : ℕ) :
    (bases d K S n).card ≤ 2^((S*(K*d) + K*d*(K*d) + (S + (K*d + K)) + 1)*n) := by
  induction n with
  | zero => simp [bases]
  | succ n ih =>
    rw [bases]
    apply (card_insert_le _ _).trans
    apply (Nat.succ_le_succ card_image_le).trans
    rw [card_product,card_product,blocks_card]
    apply (Nat.succ_le_succ
      (Nat.mul_le_mul ih (Nat.mul_le_mul_left _ (writers_card d K S)))).trans
    rw [Nat.mul_succ,← Nat.pow_add,← Nat.pow_add]
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr (by omega)

/-- At every depth, for all name limits and any level parameter, the window and lag
tables of `Lag.checker d I` on `stale d` with `NamesBelow S K V` have a code of
`Lag.bits d K V S` bits. The number of read-only arrivals has no limit. -/
theorem usesBits (I : Level) (d K V S : ℕ) :
    (checker d I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (bits d K V S) := by
  let D := (bases d K S (K*V) ×ˢ blocks d K S).image fun p => fill p.1 p.2
  let U := ((range K ×ˢ range V) ×ˢ range d).powerset ×ˢ D
  have mem (l) (hl : Admissible.stale d l ∧ NamesBelow S K V l) :
      ((checker d I).run l : Finset Cell × State) ∈ U := by
    obtain ⟨σ,hσ,B,hb,he⟩ := represent I hl.1 hl.2 (written_le hl.2)
    exact mem_product.mpr ⟨mem_powerset.mpr (cell_bound (run_spec I hl.1).1 hl.2),
      mem_image.mpr ⟨(σ,B),mk_mem_product hσ hb,he.symm⟩⟩
  have size : Fintype.card U ≤ Fintype.card (Fin (2 ^ bits d K V S)) := by
    rw [Fintype.card_coe,Fintype.card_fin,card_product,card_powerset,card_product,card_product,
      card_range,card_range,card_range]
    simp only [bits,Nat.pow_add]
    apply Nat.mul_le_mul_left
    apply card_image_le.trans
    rw [card_product,blocks_card,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (bases_card d K S _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let enc (p : Finset Cell × State) : Fin (2 ^ bits d K V S) :=
    if h : p ∈ U then e ⟨p,h⟩ else ⟨0,Nat.two_pow_pos _⟩
  have eq (p) (h : p ∈ U) : enc p = e ⟨p,h⟩ := dite_eq_left h
  refine ⟨enc, fun l r hl hr he => ?_⟩
  rw [eq _ (mem l hl),eq _ (mem r hr)] at he
  exact congrArg Subtype.val (e.injective he)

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

end IsolationMonitoring.Optimal.Blind.Lag
