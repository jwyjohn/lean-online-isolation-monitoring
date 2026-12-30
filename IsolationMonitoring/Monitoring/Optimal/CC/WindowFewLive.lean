module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewChains

/-!
# Path marks between live versions

For a given key, consider the paths that first follow CC saturation to a writer
of that key and then follow causal edges. Also consider the paths for which the
first part has positive length. In an acyclic graph both relations persist when
the source moves back or the target moves forward in session order.

`exists_live` gives one layout for the writers of the window and two tables of
sets for each key. These data give all marks in version rows. A path can go through
a writer outside the window.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys Relation

variable {d K V S L : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State}
  {H : History ℕ ℕ} {g : Graph} {x y : Version} {u v : TxnId}

/-- A path in CC saturation leads from `u` to a writer of key `k`.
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

/-- Let a frontier close the versions of transactions in `P` under the writer order
of an acyclic CC graph. A mark from `x` tests a path to a writer in `P` of the indicated
key. The conflict mark requires a different writer of the key of `x`. -/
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

/-- In a full graph with invariant `Inv` and acyclic CC saturation, let `u` and `v`
write versions `x` and `y`, respectively. A mark from `x` in the row of `y` is a path
via the indicated key. The conflict mark requires a different writer of the key of `x`. -/
theorem hits_via (hg : Inv H g) (hc : Acyclic (satRel H))
    (hx : Writer H x u) (hy : Writer H y v) (t : Option ℕ) :
    Hits g.le (g.past y) x t ↔ Via H (t.getD x.1) t.isNone u v := by
  apply hits_from hg hc hx (P := fun z => ReflTransGen H.toAbs.rel z v)
  intro b
  rw [hg.past]
  refine exists_congr fun z => and_congr ?_ Iff.rfl
  exact ⟨fun ⟨p,hp,he⟩ => writer_unique hp hy ▸ he,fun he => ⟨v,hy,he⟩⟩

/-- The writer at the key and lag given by `p` in the window. -/
def LiveWriter (l : List (Arrival ℕ ℕ)) (σ : State) (p : Version) (t : TxnId) : Prop :=
  ∃ w, ((p.1,w),p.2) ∈ σ.cells ∧ Writer (ofTrace l) (p.1,w) t

/-- At an occupied position of a state within the bounds, `LiveWriter` selects
the writer of the version there. -/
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
  have h := sim_run hd hw
  rw [hs] at h
  obtain ⟨g,he⟩ : ∃ g, checker.run l = some g := by
    cases he : checker.run l with
    | none => rw [he] at h; exact False.elim h
    | some g => exact ⟨_,rfl⟩
  rw [he,Sim] at h
  have hf := fits_run hw hn hs
  obtain ⟨hsat,hg⟩ := (ManyKeys.run_spec hw.1).2 g he
  have hc := (sat_iff_acyclic le_rfl).mp hsat
  obtain ⟨a,ha⟩ := exists_ordered (live_bounds hn hf) (live_unique hf) hL hN
  have tr (i : Fin K × Bool) := ha _ (ordered_via hc i.1.val i.2)
  refine ⟨a,fun i => (tr i).choose,?_⟩
  intro p q t x y hp hq
  have mem {p : Slot d K} {x} (e : version V σ p = some x) :
      x ∈ σ.cells.image Prod.fst := by
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp e
    exact Finset.mem_image.mpr ⟨_,mem_value hw,rfl⟩
  have hx := mem hp
  have hy := mem hq
  obtain ⟨u,hu⟩ := (hg.vers x).mp (h.1.subset he hx)
  obtain ⟨v,hv⟩ := (hg.vers y).mp (h.1.subset he hy)
  have hk : x.1 = p.1.val := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hp
    rfl
  rw [h.2,keep,frontier,and_iff_right (decide_eq_true hy),and_iff_right hx,
    hits_via hg hc hu hv,(tr (t.getD p.1,t.isNone)).choose_spec]
  have ek : (t.map Fin.val).getD x.1 = (t.getD p.1).val := by cases t <;> simp [hk]
  rw [ek,Option.isNone_map]
  constructor
  · exact fun e => ⟨u,v,(live_iff hf hp).mpr hu,(live_iff hf hq).mpr hv,e⟩
  · rintro ⟨t',u',ht',hu',e⟩
    rw [writer_unique hu ((live_iff hf hp).mp ht'),writer_unique hv ((live_iff hf hq).mp hu')]
    exact e

end IsolationMonitoring.Optimal.CC.Window.Few
