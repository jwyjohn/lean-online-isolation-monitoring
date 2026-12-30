module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewChains
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowObserve

/-!
# Path marks between live versions

A writer of a version here is the transaction that `H.writer?` selects.
For a given key, consider the paths that first follow CC saturation to a writer
of that key and then follow causal edges. Also consider the paths for which the
first part has positive length. In an acyclic graph both relations persist when
the source moves back or the target moves forward in session order.

`mark_at` relates marks at occupied positions to the full graph. Assume `2 ≤ d`,
`0 < L` and `K*d ≤ S*L`. For a successful window run on `Admissible.stale d`
with `NamesBelow S K V`, `exists_live` gives one layout for the writers of the
window and two tables of sets for each key. These data give the marks between
occupied positions. A path can go through a writer outside the window.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys Relation

variable {d K V S L : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State}
  {H : History ℕ ℕ} {g : Graph} {x y : Version} {u v : TxnId}

/-- A path in CC saturation leads from `u` to a writer that `H.writer?` selects
for a value of key `k`.
From that writer a causal path leads to `v`. If `strict` holds, the writer differs
from `u`. Each path can have length zero when its endpoints are equal. -/
def Via (H : History ℕ ℕ) (k : ℕ) (strict : Bool) (u v : TxnId) : Prop :=
  ∃ z w, Writer H (k,w) z ∧ ReflTransGen (satRel H) u z ∧
    (strict = true → u ≠ z) ∧ ReflTransGen H.toAbs.rel z v

private theorem ordered_via (hc : Acyclic (satRel (ofTrace l))) (k : ℕ) (strict : Bool) :
    Ordered l (Via (ofTrace l) k strict) := by
  rintro t u v p ht ⟨z,w,hz,hu,hn,hv⟩ hp
  have he : ReflTransGen (ofTrace l).toAbs.rel z p := by
    rcases hp with rfl | h
    · exact hv
    · exact hv.tail (Or.inl h)
  rcases ht with rfl | h
  · exact ⟨z,w,hz,hu,hn,he⟩
  · have hr : satRel (ofTrace l) t u := Or.inl (Or.inl h)
    refine ⟨z,w,hz,hu.head hr,fun _ e => ?_,he⟩
    subst t
    exact hc.irrefl z ((TransGen.single hr).trans_left hu)

/-- Assume `Inv H g`, acyclic CC saturation and `Writer H x u`. Let `F` close the
versions of transactions in `P` under the writer order on each key. A mark for
`some k` tests for a path in CC saturation from `u` to a selected writer in `P`
of key `k`. A conflict tests for such a path on the key of `x` to a writer other
than `u`. -/
theorem hits_from {P : TxnId → Prop} {F : Finset Version}
    (hg : Inv H g) (hc : Acyclic (satRel H)) (hx : Writer H x u)
    (hf : Front g.le (From H P) F) (t : Option ℕ) :
    Hits g.le F x t ↔ ∃ z w, Writer H (t.getD x.1,w) z ∧ ReflTransGen (satRel H) u z ∧
      (t.isNone = true → u ≠ z) ∧ P z := by
  constructor
  · rintro ⟨b,hb,hr,ht⟩
    obtain ⟨z,⟨w,hw,he⟩,hk,hz⟩ := (hf b).mp hb
    have h := (hg.rep.path hx hw).mp (hg.rep.trans hr hz)
    rcases ht with rfl | ⟨rfl,ht,hn⟩
    · exact ⟨w,z.2,by simpa [Writer,hk] using hw,h,by simp,he⟩
    · refine ⟨w,z.2,by simpa [Writer,hk,ht] using hw,h,fun _ e => ?_,he⟩
      subst w
      obtain rfl := version_unique hw hx (hk.trans ht)
      exact hn (hg.rep.antisymm hc ht hz hr)
  · rintro ⟨w,b,hw,h,hn,he⟩
    refine ⟨_,hf.mem hg.rep hw ⟨w,hw,he⟩,(hg.rep.path hx hw).mpr h,?_⟩
    cases t with
    | some k => exact Or.inl rfl
    | none =>
      refine Or.inr ⟨rfl,rfl,fun e => hn rfl ?_⟩
      rw [e] at hw
      exact writer_unique hx hw

/-- In a full graph with invariant `Inv` and acyclic CC saturation, let `H.writer?`
select `u` for `x` and `v` for `y`. A mark from `x` in the row of `y` tests for a
path from `u` to `v` via the indicated key. The conflict mark requires a different
selected writer of the key of `x`. -/
theorem hits_via (hg : Inv H g) (hc : Acyclic (satRel H))
    (hx : Writer H x u) (hy : Writer H y v) (t : Option ℕ) :
    Hits g.le (g.past y) x t ↔ Via H (t.getD x.1) t.isNone u v := by
  apply hits_from hg hc hx (P := fun z => ReflTransGen H.toAbs.rel z v)
  intro b
  rw [hg.past]
  refine exists_congr fun z => and_congr ?_ Iff.rfl
  exact ⟨fun ⟨p,hp,he⟩ => writer_unique hp hy ▸ he,fun he => ⟨v,hy,he⟩⟩

/-- A cell at key and lag `p` has a version for which the history selects `t`. -/
def LiveWriter (l : List (Arrival ℕ ℕ)) (σ : State) (p : Version) (t : TxnId) : Prop :=
  ∃ w, ((p.1,w),p.2) ∈ σ.cells ∧ Writer (ofTrace l) (p.1,w) t

/-- Assume `Fits d K V S σ` and `version V σ p = some x`. Then `LiveWriter` holds
for `u` at that position exactly when the history selects `u` for `x`. -/
theorem live_iff (h : Fits d K V S σ) {p : Slot d K}
    (hp : version V σ p = some x) :
    LiveWriter l σ (p.1.val,p.2.val) u ↔ Writer (ofTrace l) x u := by
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hp
  have hm := mem_value hw
  refine ⟨?_,fun he => ⟨w.val,hm,he⟩⟩
  rintro ⟨v,hv,he⟩
  obtain rfl := (h.cell hm).2.2.2 v hv
  exact he

/-- For inputs with `NamesBelow S K V` and a state within the bounds, the key
and lag of a live writer are below `K,d`. The writer belongs to the history and
its session is below `S`. -/
theorem live_bounds (hn : NamesBelow S K V l) (hf : Fits d K V S σ)
    (h : LiveWriter l σ x u) : u ∈ ofTrace l ∧ u.sid < S ∧ x.1 < K ∧ x.2 < d := by
  obtain ⟨w,hm,ht⟩ := h
  obtain ⟨c,hl,he,_⟩ := exists_arrival_of_mem_ofTrace (mem_of_writer? ht)
  obtain ⟨hk,hi,_⟩ := hf.cell hm
  exact ⟨mem_of_writer? ht,he ▸ (hn c hl).1,hk,hi⟩

/-- Each position of a state within the bounds selects at most one live writer. -/
theorem live_unique (hf : Fits d K V S σ) (ht : LiveWriter l σ x u)
    (hu : LiveWriter l σ x v) : u = v := by
  obtain ⟨w,hm,hw⟩ := ht
  obtain ⟨b,hb,hb'⟩ := hu
  obtain rfl := (hf.cell hm).2.2.2 b hb
  exact writer_unique hw hb'

/-- Assume a successful full run on `Admissible.stale d`, recent cells and a
table that tracks the full graph on the versions in these cells. Let position
`p` give version `x` and address `i` give index `j`. The history selects writers
for `x` and for the version of `j` when it is a version row. For each tag the
table entry agrees with the full graph test. -/
theorem mark_at {p : Slot d K} {i : Address d K S} {j : Index}
    (hg : Tags.Good d l g) (hr : Recent d l σ.cells)
    (ht : Tracks g (σ.cells.image Prod.fst) g.le σ.paths)
    (hp : version V σ p = some x) (hi : index V σ i = some j) :
    (∃ u, Writer (ofTrace l) x u) ∧
    (∀ y, j = Sum.inr y → ∃ v, Writer (ofTrace l) y v) ∧
    ∀ t, (j,x,t) ∈ σ.paths ↔ Hits g.le (frontier g j) x t := by
  have mem {q : Slot d K} {y} (e : version V σ q = some y) :
      y ∈ σ.cells.image Prod.fst := by
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp e
    exact Finset.mem_image.mpr ⟨_,mem_value hw,rfl⟩
  have row : keep (σ.cells.image Prod.fst) j = true := by
    cases i with
    | inl s => obtain rfl : Sum.inl s.val = j := Option.some.inj hi; rfl
    | inr q =>
      obtain ⟨y,hq,rfl⟩ := Option.map_eq_some_iff.mp hi
      exact decide_eq_true (mem hq)
  refine ⟨(hg.live.inv.vers x).mp (hr.subset hg.run (mem hp)),?_,?_⟩
  · rintro y rfl
    exact (hg.live.inv.vers y).mp (hr.subset hg.run (of_decide_eq_true row))
  · intro t
    rw [ht,and_iff_right row,and_iff_right (mem hp)]

/-- Let `d ≥ 2`, `L > 0` and `K*d ≤ S*L`. For a successful run on
`Admissible.stale d` with `NamesBelow S K V`, one layout of the window positions
and two tables per key determine the marks in all version rows at occupied positions. -/
theorem exists_live (hd : 2 ≤ d) (hw : Admissible.stale d l) (hn : NamesBelow S K V l)
    (hs : (windowChecker d).run l = some σ) (hL : 0 < L) (hN : K*d ≤ S*L) :
    ∃ (a : Layout K d S L) (r : Fin K × Bool → Strips S L),
      ∀ (p q : Slot d K) (t : Option (Fin K)) x y,
        version V σ p = some x → version V σ q = some y →
        ((Sum.inr y,x,t.map Fin.val) ∈ σ.paths ↔
          Path a (r (t.getD p.1,t.isNone)) (p.1.val,p.2.val) (q.1.val,q.2.val)) := by
  obtain ⟨g,hg,hr,ht⟩ := Observe.graph hd hw hs
  have hf := fits_run hw hn hs
  have hc := hg.live.acyclic
  obtain ⟨a,ha⟩ := exists_ordered (live_bounds hn hf) (live_unique hf) hL hN
  have tr (i : Fin K × Bool) := ha _ (ordered_via hc i.1.val i.2)
  refine ⟨a,fun i => (tr i).choose,?_⟩
  intro p q t x y hp hq
  obtain ⟨⟨u,hu⟩,hy,eq⟩ := mark_at hg hr ht hp (S := S) (i := .inr q)
    (j := .inr y) (by simp [index,hq])
  obtain ⟨v,hv⟩ := hy y rfl
  have hk : x.1 = p.1.val := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hp
    rfl
  rw [eq,frontier,hits_via hg.live.inv hc hu hv,(tr (t.getD p.1,t.isNone)).choose_spec]
  have ek : (t.map Fin.val).getD x.1 = (t.getD p.1).val := by cases t <;> simp [hk]
  rw [ek,Option.isNone_map]
  constructor
  · exact fun e => ⟨u,v,(live_iff hf hp).mpr hu,(live_iff hf hq).mpr hv,e⟩
  · rintro ⟨t',u',ht',hu',e⟩
    rw [writer_unique hu ((live_iff hf hp).mp ht'),writer_unique hv ((live_iff hf hq).mp hu')]
    exact e

end IsolationMonitoring.Optimal.CC.Window.Few
