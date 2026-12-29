module

public import IsolationMonitoring.Foundations.FinRel
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontBits
public import Mathlib.Data.Finset.Max

/-!
# Orders of sources for the SI front checker

Assume a differentiated history with `Chains l`. For each key, order the sources
by the first writer of that key that they reach. Each source reaches a suffix
of the chain of writers of that key.
`sourceRank` counts the sources with a superset of this suffix. It also applies to
sources that reach no writer of the key.
The rank calculation uses the finite SI graph of the input.

A session can see a source at a write or at a read in a transaction without writes.
If a later read misses this source, an SI edge sends the source to the child of the
version of the read, if that child exists. Thus the writer of this version receives
exactly the sources of strictly smaller rank on this key.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Optimal Relation

variable {d K V S s : ℕ} {l : List (Arrival ℕ ℕ)}

/-- A key and the lag of a possible writer with a parent in the window. -/
abbrev Source (d K : ℕ) := Fin K × Fin (d - 1)

/-- The source has a parent in the window and a path to the transaction. -/
def Feeds (l : List (Arrival ℕ ℕ)) (x : Source d K) (w : TxnId) : Prop :=
  x.2.val + 1 < ((versions l x.1.val).take d).length ∧
    ∃ t, Writer l x.1.val x.2.val t ∧ ReflTransGen (graph l) t w

/-- Each writer of the key that receives `y` also receives `x`. -/
def Earlier (l : List (Arrival ℕ ℕ)) (k : Fin K) (x y : Source d K) : Prop :=
  ∀ w, (ofTrace l).toAbs.Writes w k.val → Feeds l y w → Feeds l x w

/-- Test session order or a write-read edge between two transactions. -/
local instance (l : List (Arrival ℕ ℕ)) (a b : TxnId) :
    Decidable ((ofTrace l).toAbs.rel a b) :=
  inferInstanceAs (Decidable ((ofTrace l).so a b ∨ a ∈ ((ofTrace l).toAbs.reads b).map Prod.snd))

/-- Test an SI edge by a search over identifiers and reads in the history. -/
local instance (l : List (Arrival ℕ ℕ)) (a b : TxnId) : Decidable (graph l a b) :=
  decidable_of_iff ((ofTrace l).toAbs.rel a b ∨
    ∃ t ∈ (ofTrace l).ids, (ofTrace l).toAbs.rel a t ∧
      ∃ p ∈ (ofTrace l).toAbs.reads t, p ∈ (ofTrace l).toAbs.reads b ∧
        p.1 ∈ (ofTrace l).toAbs.writeKeys b ∧ b ≠ t) (by
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨t, _, ht, ⟨k,w⟩, hp, hb, hw, hne⟩
      exact ⟨t, ht, k, w, hp, ⟨hb, hw⟩, hne⟩
    · rintro ⟨t, ht, k, w, hp, hc, hne⟩
      exact ⟨t, mem_ids.mpr (mem_of_rel ht).2, ht, (k,w), hp, hc.1, hc.2, hne⟩)

/-- Enumerate the edges of the SI graph on the identifiers of the history. -/
def rankEdges (l : List (Arrival ℕ ℕ)) : FinRel TxnId :=
  ((ofTrace l).ids ×ˢ (ofTrace l).ids).filter fun p => decide (graph l p.1 p.2)

private theorem rankEdges_eq (l : List (Arrival ℕ ℕ)) : (rankEdges l).toRel = graph l := by
  funext a b
  apply propext
  simp only [rankEdges, FinRel.toRel_apply, List.mem_filter, List.mem_product,
    mem_ids, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨graph_mem h, h⟩⟩

/-- Test whether a source has a parent in the window and a path to a transaction. -/
local instance (l : List (Arrival ℕ ℕ)) (x : Source d K) (w : TxnId) :
    Decidable (Feeds l x w) :=
  decidable_of_iff (x.2.val + 1 < ((versions l x.1.val).take d).length ∧
    ∃ t ∈ (ofTrace l).ids, (∃ v ∈ versions l x.1, (versions l x.1)[x.2.val]? = some v ∧
      (ofTrace l).writer? x.1 v = some t) ∧ (rankEdges l).reachable t w = true) (by
    simp only [FinRel.reachable_iff, rankEdges_eq, mem_ids]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t, _, ⟨v, _, he, hw⟩, h⟩
      exact ⟨t, ⟨v, he, hw⟩, h⟩
    · rintro ⟨t, ⟨v, he, hw⟩, h⟩
      exact ⟨t, mem_of_writer? hw, ⟨v, List.mem_of_getElem? he, he, hw⟩, h⟩)

/-- Compare two sources on a key by a search over the writers of the key. -/
local instance (l : List (Arrival ℕ ℕ)) (k : Fin K) (x y : Source d K) :
    Decidable (Earlier l k x y) :=
  decidable_of_iff (∀ w ∈ (ofTrace l).ids, k.val ∈ (ofTrace l).toAbs.writeKeys w →
    Feeds l y w → Feeds l x w)
    ⟨fun h w hw => h w (mem_ids.mpr (mem_of_toAbs_writes hw)) hw, fun h w _ => h w⟩

/-- Count the sources that reach at least the same writers of the key as `x`. -/
def sourceRank (l : List (Arrival ℕ ℕ)) (k : Fin K) (x : Source d K) : ℕ :=
  (Finset.univ.filter fun y => Earlier l k y x).card

variable {x y : Source d K} {w t : TxnId} {k : Fin K}

/-- A source that reaches a node also reaches each node at the end of a path from it. -/
theorem Feeds.path (h : Feeds l x w) (p : ReflTransGen (graph l) w t) : Feeds l x t := by
  obtain ⟨hi, a, ha, hp⟩ := h
  exact ⟨hi, a, ha, hp.trans p⟩

/-- The number of possible sources bounds the rank on each key. -/
theorem sourceRank_le (l : List (Arrival ℕ ℕ)) (k : Fin K) (x : Source d K) :
    sourceRank l k x ≤ K * (d - 1) := by
  classical
  unfold sourceRank
  simpa [Source] using Finset.card_filter_le (s := Finset.univ) (fun y => Earlier l k y x)

private theorem earlier_subset (h : Earlier l k x y) :
    ∀ z, Earlier l k z x → Earlier l k z y :=
  fun _ hz a ha hy => hz a ha (h a ha hy)

/-- If `x` reaches every writer of the key that `y` reaches, its rank is at most that of `y`. -/
theorem Earlier.le (h : Earlier l k x y) : sourceRank l k x ≤ sourceRank l k y := by
  classical
  exact Finset.card_le_card fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, earlier_subset h z (Finset.mem_filter.mp hz).2⟩

/-- In a differentiated history, each writer has a lag for each key that it writes. -/
theorem lag_of_writes (hd : (ofTrace l).Differentiated) {u : ℕ}
    (hw : (ofTrace l).toAbs.Writes w u) : ∃ i, Writer l u i w := by
  obtain ⟨_, hv⟩ := exists_writer_of_writes hd hw
  exact writer_lag hv

/-- Assume a differentiated history with `Chains l`. If a writer of key `k` receives
only the first of two sources, that source has the smaller rank on `k`. -/
theorem rank_lt_of_feeds (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hw : (ofTrace l).toAbs.Writes w k.val) (hx : Feeds l x w) (hy : ¬ Feeds l y w) :
    sourceRank l k x < sourceRank l k y := by
  classical
  obtain ⟨i, hi⟩ := lag_of_writes hd hw
  have h : Earlier l k x y := by
    intro b hb hb'
    obtain ⟨j, hj⟩ := lag_of_writes hd hb
    rcases le_total j i with h | h
    · exact hx.path (hc.path hi hj h)
    · exact (hy (hb'.path (hc.path hj hi h))).elim
  apply Finset.card_lt_card
  refine ⟨fun z hz => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, earlier_subset h z (Finset.mem_filter.mp hz).2⟩, ?_⟩
  intro hsub
  have he : Earlier l k y x := (Finset.mem_filter.mp (hsub (x := y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h⟩))).2
  exact hy (he w hw hx)

/-- Assume a differentiated history with writer chains. If a source reaches a writer,
each source of equal or smaller rank on that key also reaches the writer. -/
theorem feeds_of_rank_le (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hw : (ofTrace l).toAbs.Writes w k.val) (hx : Feeds l x w)
    (h : sourceRank l k y ≤ sourceRank l k x) : Feeds l y w := by
  by_contra hn
  exact (rank_lt_of_feeds hd hc hw hx hn).not_ge h

/-- Assume a differentiated history with `Chains l`. Suppose a source misses a writer
but reaches each child of that writer on the key. The writer receives exactly the
sources with smaller rank on that key. -/
theorem feeds_iff_rank_lt (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hw : (ofTrace l).toAbs.Writes w k.val) (hx : ¬ Feeds l x w)
    (hn : ∀ t, (ofTrace l).toAbs.Child k.val w t → Feeds l x t) :
    Feeds l y w ↔ sourceRank l k y < sourceRank l k x := by
  refine ⟨fun hy => rank_lt_of_feeds hd hc hw hy hx, fun h => ?_⟩
  obtain ⟨i, hi⟩ := lag_of_writes hd hw
  by_contra hy
  apply h.not_ge
  apply Earlier.le
  intro b hb hb'
  obtain ⟨j, hj⟩ := lag_of_writes hd hb
  rcases lt_or_ge j i with hji | hji
  · cases i with
    | zero => omega
    | succ i =>
      obtain ⟨t, ht⟩ := hi.newer (Nat.le_succ i)
      exact (hn t ((hc hi).mpr ⟨i, rfl, ht⟩)).path (hc.path ht hj (by omega))
  · exact (hy (hb'.path (hc.path hj hi hji))).elim

/-- A session receives a source if the source reaches one of its transactions. -/
def Seen (l : List (Arrival ℕ ℕ)) (s : ℕ) (x : Source d K) : Prop :=
  ∃ t, Group l (.last s) t ∧ Feeds l x t

/-- At a write use the transaction itself. At a read in a transaction without writes
use the transaction that wrote the version of the read. -/
structure Touch (l : List (Arrival ℕ ℕ)) (s : ℕ) (p : TxnId × Fin K) (w : TxnId) : Prop where
  /-- The transaction belongs to session `s`. -/
  group : Group l (.last s) p.1
  /-- The writer writes the key at this position. -/
  writes : (ofTrace l).toAbs.Writes w p.2.val
  /-- The transaction is the writer or a read-only transaction that reads its version. -/
  kind : w = p.1 ∨ ((ofTrace l).toAbs.wrK p.2.val w p.1 ∧
    ∀ u, ¬ (ofTrace l).toAbs.Writes p.1 u)

/-- A witness for the source in the session at a transaction and key. -/
def Visit (l : List (Arrival ℕ ℕ)) (s : ℕ) (x : Source d K) (p : TxnId × Fin K) : Prop :=
  ∃ w, Touch l s p w ∧ Feeds l x w

variable {p q : TxnId × Fin K}

/-- Each source that reaches the writer also reaches the transaction at this position. -/
theorem Touch.feeds (h : Touch l s p w) (hx : Feeds l x w) : Feeds l x p.1 := by
  rcases h.kind with rfl | ⟨hr, _⟩
  · exact hx
  · exact hx.path (.single (Or.inl (Or.inr hr.wr)))

/-- A witness for a source in a session gives a path from the source to the session. -/
theorem Visit.seen (h : Visit l s x p) : Seen l s x := by
  obtain ⟨_, hw, hx⟩ := h
  exact ⟨_, hw.group, hw.feeds hx⟩

private theorem visit_of_write (hd : (ofTrace l).Differentiated) (hn : NamesBelow S K V l)
    (hg : Group l (.last s) t) (hx : Feeds l x t) {u : ℕ} (hw : (ofTrace l).toAbs.Writes t u) :
    ∃ p, Visit l s x p := by
  obtain ⟨_, hu⟩ := lag_of_writes hd hw
  exact ⟨(t, ⟨u, hu.key hn⟩), t, ⟨hg, hw, .inl rfl⟩, hx⟩

/-- A path into a session has a witness at a write or at a read of a transaction
without writes. -/
theorem Seen.visit (hd : (ofTrace l).Differentiated) (hn : NamesBelow S K V l)
    (h : Seen l s x) : ∃ p, Visit l s x p := by
  obtain ⟨t, hg, hi, a, ha, hp⟩ := h
  induction hp with
  | refl =>
    obtain ⟨_, hv, hw⟩ := ha
    have hm := Txn.writes_of_lastWrite (lastWrite_of_writer? hw)
    exact visit_of_write hd hn hg ⟨hi, _, ⟨_, hv, hw⟩, .refl⟩ hm
  | @tail b t hp he ih =>
    by_cases h : ∃ u, (ofTrace l).toAbs.Writes t u
    · obtain ⟨_, hw⟩ := h
      exact visit_of_write hd hn hg ⟨hi, _, ha, hp.tail he⟩ hw
    push Not at h
    rcases he with (hs | hr) | ⟨_, _, _, _, _, hc, _⟩
    · exact ih ⟨so.mem_left hs, hs.1.trans hg.2⟩
    · obtain ⟨u, hu⟩ := AbsHistory.wr_iff.mp hr
      have hw := toAbs_writes_of_wrK hu
      obtain ⟨_, hw'⟩ := lag_of_writes hd hw
      exact ⟨(t, ⟨u, hw'.key hn⟩), b, ⟨hg, hw, .inr ⟨hu, h⟩⟩, hi, _, ha, hp⟩
    · exact (h _ hc.writes).elim

/-- Order the witnesses in a session by transaction index, then by key. -/
def position (p : TxnId × Fin K) : ℕ := p.1.idx * K + p.2.val

/-- A smaller transaction index gives a smaller position for any pair of keys. -/
theorem position_lt (h : p.1.idx < q.1.idx) : position p < position q := by
  have he := Nat.mul_le_mul_right K (show p.1.idx + 1 ≤ q.1.idx from h)
  rw [Nat.succ_mul] at he
  unfold position
  omega

/-- Equal positions specify the same key. -/
theorem key_of_position_eq (h : position p = position q) : p.2 = q.2 := by
  have he : p.1.idx = q.1.idx := le_antisymm
    (le_of_not_gt fun e => (position_lt (p := q) (q := p) e).ne h.symm)
    (le_of_not_gt fun e => (position_lt (p := p) (q := q) e).ne h)
  unfold position at h
  rw [he] at h
  exact Fin.ext (Nat.add_left_cancel h)

/-- Assume a differentiated history with `Chains l` and a witness for source `x`
in session `s`. Suppose `x` misses the writer at a later position in `s`.
That writer receives exactly the sources with smaller rank than `x` on the later key.
Both positions can belong to the same transaction. -/
theorem Visit.later (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hp : Visit l s x p) (hq : Touch l s q t) (he : position p < position q)
    (hx : ¬ Feeds l x t) : Feeds l y t ↔ sourceRank l q.2 y < sourceRank l q.2 x := by
  obtain ⟨a, ha, hf⟩ := hp
  have hs := ha.group.2.trans hq.group.2.symm
  have hr : p.1 = q.1 ∨ (ofTrace l).so p.1 q.1 := by
    have hle : p.1.idx ≤ q.1.idx :=
      le_of_not_gt fun e => (position_lt (p := q) (q := p) e).not_ge he.le
    rcases lt_or_eq_of_le hle with h | h
    · exact .inr ⟨hs, h, hq.group.1⟩
    · exact .inl (congrArg₂ TxnId.mk hs h)
  rcases hq.kind with rfl | ⟨hb, hn⟩
  · apply (hx ((ha.feeds hf).path ?_)).elim
    rcases hr with h | h
    · rw [h]
    · exact .single (Or.inl (Or.inl h))
  apply feeds_iff_rank_lt hd hc hq.writes hx
  intro u hu
  have anti : (ofTrace l).toAbs.anti q.1 u :=
    ⟨_, _, hb, hu, fun e => hn _ (e ▸ hu.writes)⟩
  rcases hr with h | h
  · rcases ha.kind with rfl | ⟨hw, _⟩
    · exact (hn _ (h ▸ ha.writes)).elim
    · rw [h] at hw
      exact hf.path (.single (Or.inr ⟨_, Or.inr hw.wr, anti⟩))
  · exact (ha.feeds hf).path (.single (Or.inr ⟨_, Or.inl h, anti⟩))

end IsolationMonitoring.SI.Front
