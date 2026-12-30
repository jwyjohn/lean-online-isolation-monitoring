module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactBatch

/-!
# Move requests across a CC row update

Suppose a request reads a key that the update does not write. The request
can use the old rows before the update. A row that the update replaces
contributes one request for each parent row. `apply_store` proves this
change of order for a list of requests.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys
open Projection (parent_iff)

/-- The rows before the update that contribute to a request after the update. -/
def pull (s : ℕ) (rs : List Version) (W : Finset Version) (e : Request) :=
  if e.1 ∈ indices s W then batch s rs e.2 else [e]

/-- A window update keeps old versions or inserts fresh versions.
Each external read belongs to the old window. -/
structure Update (L N W : Finset Version) (rs : List Version) : Prop where
  /-- The new window contains only old or new versions. -/
  sub : N ⊆ L ∪ W
  /-- The new versions are fresh. -/
  fresh : ∀ x ∈ L, x ∉ W
  /-- All reads are live. -/
  live : ∀ x ∈ rs, x ∈ L

/-- No new version has the read key. -/
def Untouched (W : Finset Version) (x : Version) : Prop := ∀ y ∈ W, y.1 ≠ x.1

variable {g : Graph} {r : Order} {L N W I J : Finset Version} {M : Finset Mark}
  {s : ℕ} {rs : List Version} {a x : Version} {i : Index} {B : Table} {t : Option ℕ}
  {es : List Request}

/-- A version in the new window on an untouched key was live before the update. -/
theorem Update.old (h : Update L N W rs) (hx : x ∈ N) (hu : Untouched W x) : x ∈ L :=
  (Finset.mem_union.mp (h.sub hx)).resolve_right fun hw => hu x hw rfl

/-- For a valid update, expanding legal requests on untouched keys gives
requests with live rows and targets before the update. -/
theorem Update.legal (h : Update L N W rs) (he : Legal N es)
    (ht : ∀ e ∈ es, Untouched W e.2) (s : ℕ) :
    Legal L (es.flatMap (pull s rs W)) := by
  intro f hf
  obtain ⟨e,hm,hf⟩ := List.mem_flatMap.mp hf
  have hx := h.old (he e hm).2 (ht e hm)
  unfold pull at hf
  split at hf
  · exact legal_batch h.live s hx f hf
  next hn =>
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨keep_old h.sub (he _ hm).1 hn,hx⟩

private theorem fresh_tag (ha : a ∉ W) :
    (∃ z ∈ W, Tag a t z.1 (z ≠ a)) ↔ ∃ z ∈ W, Tag a t z.1 True := by
  refine exists_congr fun z => and_congr_right fun hz => ?_
  simp [show z ≠ a from fun e => ha (e ▸ hz)]

private theorem parent_spread :
    (a,t) ∈ parents (spread B I x) s rs ↔ (a,t) ∈ parents B s rs ∨
      a ∈ I ∧ ∃ k, (x,some k) ∈ parents B s rs ∧ Tag a t k True := by
  simp only [parent_iff,mem_spread]
  constructor
  · rintro ((h | ⟨ha,k,hk,ht⟩) | ⟨y,hy,h | ⟨ha,k,hk,ht⟩⟩)
    · exact .inl (.inl h)
    · exact .inr ⟨ha,k,.inl hk,ht⟩
    · exact .inl (.inr ⟨y,hy,h⟩)
    · exact .inr ⟨ha,k,.inr ⟨y,hy,hk⟩,ht⟩
  · rintro ((h | ⟨y,hy,h⟩) | ⟨ha,k,hk | ⟨y,hy,hk⟩,ht⟩)
    · exact .inl (.inl h)
    · exact .inr ⟨y,hy,.inl h⟩
    · exact .inl (.inr ⟨ha,k,hk,ht⟩)
    · exact .inr ⟨y,hy,.inr ⟨ha,k,hk,ht⟩⟩

private theorem key_of_mark (h : Valid g L r B) (hr : ∀ y ∈ rs, y ∈ L)
    (hm : (a,t) ∈ parents B s rs) : ∃ k, (a,some k) ∈ parents B s rs := by
  obtain ⟨ha,z,hz,he,_⟩ := (h.tracks.parents hr).mp hm
  exact ⟨z.1,(h.tracks.parents hr).mpr ⟨ha,z,hz,he,.inl rfl⟩⟩

private theorem source_iff :
    a ∈ M.image Prod.fst ↔ ∃ t, (a,t) ∈ M := by
  simp [Finset.mem_image]

private theorem sources_spread (h : Valid g L r B) (hr : ∀ y ∈ rs, y ∈ L) :
    a ∈ (parents (spread B I x) s rs).image Prod.fst ↔
      a ∈ (parents B s rs).image Prod.fst ∨ a ∈ I ∧ x ∈ (parents B s rs).image Prod.fst := by
  simp only [source_iff,parent_spread]
  constructor
  · rintro ⟨t,m | ⟨ha,k,hk,_⟩⟩
    · exact .inl ⟨t,m⟩
    · exact .inr ⟨ha,_,hk⟩
  · rintro (⟨t,m⟩ | ⟨ha,t,ht⟩)
    · exact ⟨t,.inl m⟩
    obtain ⟨k,hk⟩ := key_of_mark h hr ht
    exact ⟨_,.inr ⟨ha,k,hk,.inl rfl⟩⟩

private theorem through_written (hx : x ∉ W) :
    (∃ k, (x,some k) ∈ written M W ∧ Tag a t k True) ↔
    (∃ k, (x,some k) ∈ M ∧ Tag a t k True) ∨
      x ∈ M.image Prod.fst ∧ ∃ z ∈ W, Tag a t z.1 True := by
  simp only [mem_written,hx,false_or]
  constructor
  · rintro ⟨k,h | ⟨hp,z,hz,he⟩,ht⟩
    · exact .inl ⟨k,h,ht⟩
    obtain rfl : k = z.1 := by simpa [Tag] using he
    exact .inr ⟨hp,z,hz,ht⟩
  · rintro (h | ⟨hp,z,hz,ht⟩)
    · obtain ⟨k,hk,ht⟩ := h
      exact ⟨k,.inl hk,ht⟩
    exact ⟨_,.inr ⟨hp,z,hz,.inl rfl⟩,ht⟩

private theorem written_spread (h : Valid g L r B) (hr : ∀ y ∈ rs, y ∈ L)
    (hx : x ∉ W) (hi : ∀ a ∈ I, a ∉ W) :
    (a,t) ∈ written (parents (spread B I x) s rs) W ↔
    (a,t) ∈ written (parents B s rs) W ∨ a ∈ I ∧
      ∃ k, (x,some k) ∈ written (parents B s rs) W ∧ Tag a t k True := by
  rw [through_written hx,mem_written,mem_written,parent_spread,sources_spread h hr]
  by_cases ha : a ∈ I
  · rw [fresh_tag (hi a ha)]
    simp [ha, or_and_right,or_left_comm,or_assoc]
  simp [ha]

private theorem spread_store (h : Valid g L r B) (u : Update L N W rs)
    (hx : x ∈ N) (hu : Untouched W x) (hi : I ⊆ L)
    (hj : ∀ a, a ∈ J ↔ a ∈ N ∧ a ∈ I) :
    spread (store B s rs W N) J x = store (spread B I x) s rs W N := by
  ext ⟨i,a,t⟩
  have hn : x ∉ W := fun m => hu x m rfl
  simp only [mem_spread,store,mem_replaceRows,hx,hj]
  by_cases hk : keep N i = true
  · by_cases ha : a ∈ N
    · by_cases hit : i ∈ indices s W
      · simp only [hk,ha,hit,ite_true,true_and]
        exact (written_spread h u.live hn (fun a hm => u.fresh a (hi hm))).symm
      simp [hk,ha,hit]
    simp [ha]
  simp [hk]

private theorem lookup_store (hi : keep N i = true)
    (hu : Untouched W x) (ht : t = some x.1 ∨ t = none ∧ a = x) :
    (a,t) ∈ lookup (store B s rs W N) i ↔ a ∈ N ∧
      (a,t) ∈ (if i ∈ indices s W then parents B s rs else lookup B i) := by
  have hn : ¬ ∃ z ∈ W, Tag a t z.1 (z ≠ a) := by
    rintro ⟨z,hz,he⟩
    rcases ht with rfl | ⟨rfl,rfl⟩ <;> simp [Tag,hu z hz,Ne.symm (hu z hz)] at he
  rw [mem_lookup,store,mem_replaceRows,and_iff_right hi]
  split <;> simp [mem_written,hn,mem_lookup]

private theorem link_store (h : Valid g L r B) (u : Update L N W rs)
    (hi : keep N i = true) (hx : x ∈ N) (hu : Untouched W x) (s : ℕ) :
    link N (store B s rs W N) (lookup (store B s rs W N) i) x =
      (applyRows L B (pull s rs W (i,x))).map fun D => store D s rs W N := by
  let M := if i ∈ indices s W then parents B s rs else lookup B i
  have ho := u.old hx hu
  have he : applyRows L B (pull s rs W (i,x)) = link L B M x := by
    by_cases hit : i ∈ indices s W
    · simp only [pull,M,hit,ite_true,apply_batch h u.live s ho]
    simp [pull,M,hit,applyRows]
  have hM : (if i ∈ indices s W then parents B s rs else lookup B i) = M := rfl
  simp only [he,link,lookup_store (B := B) hi hu (a := x) (.inr ⟨rfl,rfl⟩),hx,true_and,hM]
  split
  · rfl
  rw [Option.map_some]
  apply congrArg some
  apply spread_store h u hx hu (Finset.filter_subset _ _)
  intro a
  have hr : Sum.inr x ∉ indices s W := by
    simp [indices, show x ∉ W from fun m => hu x m rfl]
  have hk : keep N (.inr x) = true := decide_eq_true hx
  have ha : (a,some x.1) ∈ M → a ∈ L := by
    unfold M
    split
    · exact fun m => ((h.tracks.parents u.live).mp m).1
    exact fun m => ((h.tracks _ _ _).mp (mem_lookup.mp m)).2.1
  rw [incoming,Finset.mem_filter,Finset.mem_filter,
    lookup_store hi hu (.inl rfl),lookup_store hk hu (.inl rfl),ite_eq_right hr,hM]
  by_cases hn : a ∈ N
  · simp only [hn,true_and]
    exact ⟨fun z => ⟨ha z.1,z⟩,And.right⟩
  simp [hn]

/-- On a valid table, legal requests on untouched keys commute with the
update after expansion of the rows. -/
theorem apply_store (h : Valid g L r B) (u : Update L N W rs)
    (he : Legal N es) (ht : ∀ e ∈ es, Untouched W e.2) (s : ℕ) :
    applyRows N (store B s rs W N) es =
      (applyRows L B (es.flatMap (pull s rs W))).map fun D => store D s rs W N := by
  induction es generalizing B r with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,x⟩ := e
    have hi := he _ List.mem_cons_self
    have hu := ht _ List.mem_cons_self
    rw [applyRows,link_store h u hi.1 hi.2 hu,List.flatMap_cons,apply_append,
      Option.bind_map,Option.map_bind]
    apply Option.bind_congr
    intro D hd
    have hl := u.legal (es := [(i,x)]) (fun e m =>
      (List.mem_singleton.mp m).symm ▸ hi) (fun e m => (List.mem_singleton.mp m).symm ▸ hu) s
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hl
    obtain ⟨_,hv⟩ := h.after hl hd
    exact ih hv (he.sub fun _ m => List.mem_cons_of_mem _ m) fun e m =>
      ht e (List.mem_cons_of_mem _ m)

end IsolationMonitoring.Optimal.CC.Window.Query
