module

public import IsolationMonitoring.Monitoring.Optimal.CC.ManyExact
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldChecker
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowTags
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Information visible to continuations of the CC window

For two inputs in `Admissible.stale d`, the admissible continuations determine
the ordered windows. A read tests membership. Fresh writes before the read
test membership at smaller depths.

A read tests a conflict. If the source has room for a write, a probe can also
test each key tag. A fresh session can copy a version row. Thus these tests
apply to both kinds of rows. `visible_marks` gives the resulting necessary
condition for two successful runs to agree on every admissible continuation.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Staleness OnlineChecker

variable {l r w : List (Arrival ℕ ℕ)} {d n v k s : ℕ} {x y : Version}
  {C D : Finset Cell} {g h : Graph} {i : Index} {t : Option ℕ}

private theorem take_mem (m : ℕ) (hm : n + m = d) (hl : Admissible.stale d l)
    (hf : SameFutures (Admissible.stale d) l r) (hv : v ∈ (versions l k).take n) :
    v ∈ (versions r k).take n := by
  induction m generalizing n l r with
  | zero =>
    obtain rfl : n = d := hm
    exact (stale_append_read_iff.mp ((hf [Probes.read 0 (k, v)]).mp
      (stale_append_read_iff.mpr ⟨hl, hv⟩))).2
  | succ m ih =>
    obtain ⟨⟨j, z⟩, rfl, hn, _, hu, _⟩ := common_version l r (k, v) (k, v)
    have ha := hu.adm_write hl.1.noLateWriter 0
    have hw := Admissible.stale_iff.mpr ⟨ha.1, ha.2.1, fresh_concat.mpr ⟨hl.2, by simp⟩⟩
    have hz : (writeAt 0 (j, z)).txn.lastWrite j = some z := by
      simp [writeAt, Txn.lastWrite, Txn.bufAux]
    have hvz : v ≠ z := fun e => hn (by simp [e])
    have ht := ih (n := n + 1) (by omega) hw (hf.append _) (by
      simp [versions_concat, hz, hv])
    simpa [versions_concat, hz, hvz] using ht

private theorem earlier (hl : Admissible.stale d l)
    (hf : SameFutures (Admissible.stale d) l r) (hn : n < d)
    (he : (versions l k)[n]? = some v) :
    ∃ j ≤ n, (versions r k)[j]? = some v := by
  have hv := List.mem_of_getElem? ((List.getElem?_take_of_lt (Nat.lt_succ_self n)).trans he)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (take_mem (d - (n + 1)) (by omega) hl hf hv)
  have hj' := (List.getElem?_eq_some_iff.mp hj).1.trans_le (List.length_take_le _ _)
  exact ⟨j, Nat.le_of_lt_succ hj', (List.getElem?_take_of_lt hj').symm.trans hj⟩

private theorem cells_sub (hl : Admissible.stale d l)
    (hf : SameFutures (Admissible.stale d) l r) (hc : Recent d l C) (hd : Recent d r D) :
    C ⊆ D := by
  rintro ⟨x, n⟩ h
  obtain ⟨hn, he⟩ := (hc x n).mp h
  obtain ⟨j, hj, hj'⟩ := earlier hl hf hn he
  obtain ⟨m, hm, hm'⟩ := earlier (hf.admissible_iff.mp hl) hf.symm (hj.trans_lt hn) hj'
  have hmn : ¬ m < n := fun lt =>
    List.nodup_iff_getElem?_ne_getElem?.mp (versions_nodup hl.1.1 x.1) m n lt
      (List.getElem?_eq_some_iff.mp he).1 (hm'.trans he.symm)
  exact (hd x n).mpr ⟨hn, (show j = n by omega) ▸ hj'⟩

/-- The same admissible continuations force equality of the two tables of
versions and lags specified by `Recent` on inputs in `Admissible.stale d`. -/
theorem cells_of_futures (hl : Admissible.stale d l)
    (hf : SameFutures (Admissible.stale d) l r) (hc : Recent d l C) (hd : Recent d r D) :
    C = D :=
  Finset.Subset.antisymm (cells_sub hl hf hc hd) (cells_sub (hf.admissible_iff.mp hl) hf.symm hd hc)

namespace Observe

private theorem failure (hn : ¬ Distinguishable .cc (Admissible.stale d) l r)
    (hl : Admissible.stale d (l ++ w)) (hr : Admissible.stale d (r ++ w)) :
    checker.run (l ++ w) = none ↔ checker.run (r ++ w) = none := by
  rw [run_none_iff hl.1.noLateWriter, run_none_iff hr.1.noLateWriter]
  exact not_congr (not_not.mp fun he => hn ⟨w, hl, hr, he⟩)

private theorem session_probe {c : Version} {u : ℕ} (hl : Tags.Good (d + 1) l g)
    (hu : Unused l c) (hk : c.1 = x.1) (hx : x.2 ∈ (versions l x.1).take d) (s : ℕ) :
    Admissible.stale (d + 1) (l ++ [writeAt u c, Probes.read s c, Probes.read s x]) := by
  have hp := (hl.write u (hl.live.unused hu)).adm
  have hw := Txn.mem_writes.mp (show c ∈ (writeAt u c).txn.writes by simp)
  rw [List.append_cons, List.append_cons]
  refine stale_append_read_iff.mpr
    ⟨stale_append_read_iff.mpr ⟨hp, by simp [versions_concat, hw]⟩, ?_⟩
  rw [hk] at hw
  rw [versions_concat, versions_concat, hw]
  simpa [Probes.read, Txn.lastWrite, Txn.bufAux] using (Or.inr hx : x.2 = c.2 ∨ _)

private theorem own (hl : Tags.Good (d + 1) l g) (hr : Tags.Good (d + 1) r h)
    (hn : ¬ Distinguishable .cc (Admissible.stale (d + 1)) l r)
    (hx : x.2 ∈ (versions l x.1).take d) (hy : x.2 ∈ (versions r x.1).take d) (s : ℕ) :
    x ∈ g.sess s ↔ x ∈ h.sess s := by
  obtain ⟨c, hk, hc, _, hu, hv⟩ := common_version l r x x
  obtain ⟨u, he, hp, hq⟩ := common_session hl.live hr.live s
  rw [← hl.live.session_probe hp hu he hk hc, ← hr.live.session_probe hq hv he hk hc]
  exact failure hn (session_probe hl hu hk hx s) (session_probe hr hv hk hy s)

private theorem cross (hl : Tags.Good (d + 1) l g) (hr : Tags.Good (d + 1) r h)
    (hn : ¬ Distinguishable .cc (Admissible.stale (d + 1)) l r)
    (hx : x.2 ∈ (versions l x.1).take d) (hy : x.2 ∈ (versions r x.1).take d)
    (hk : x.1 ≠ k) (s : ℕ) :
    Hits g.le (g.sess s) x (some k) ↔ Hits h.le (h.sess s) x (some k) := by
  obtain ⟨b, hb, _, _, hu, hv⟩ := common_version l r (k, 0) x
  obtain ⟨c, hc, _, _, hw, hz⟩ := common_version l r x b
  let top := (l ++ r).toFinset.sup Arrival.sid
  let S := top + s + 1
  have he : ∀ a ∈ l ++ r, a.sid < S := by
    intro a ha
    have hm : a.sid ≤ top := Finset.le_sup (List.mem_toFinset.mpr ha)
    unfold S
    omega
  have hs : s < S := by unfold S; omega
  have hne : x.1 ≠ b.1 := fun e => hk (e.trans hb)
  obtain ⟨hp, hp'⟩ := hl.test_tag (fun a ha => he a (List.mem_append_left _ ha)) hs
    (hl.live.unused hu) (hl.live.unused hw) hx hc hne
  obtain ⟨hq, hq'⟩ := hr.test_tag (fun a ha => he a (List.mem_append_right _ ha)) hs
    (hr.live.unused hv) (hr.live.unused hz) hy hc hne
  have ht := not_not.mp fun e => hn ⟨_, hp, hq, e⟩
  rw [hp', hq', not_iff_not] at ht
  simpa only [Tags.Has, hb] using ht

private theorem session (hl : Tags.Good (d + 1) l g) (hr : Tags.Good (d + 1) r h)
    (hn : ¬ Distinguishable .cc (Admissible.stale (d + 1)) l r)
    (hx : x.2 ∈ (versions l x.1).take (d + 1)) (hy : x.2 ∈ (versions r x.1).take (d + 1))
    (hm : t = none ∨ x.2 ∈ (versions l x.1).take d ∧ x.2 ∈ (versions r x.1).take d)
    (s : ℕ) : Hits g.le (g.sess s) x t ↔ Hits h.le (h.sess s) x t := by
  cases t with
  | none =>
    rw [hits_conflict, hits_conflict, ← hl.live.read_failure, ← hr.live.read_failure]
    exact failure hn (stale_append_read_iff.mpr ⟨hl.adm, hx⟩)
      (stale_append_read_iff.mpr ⟨hr.adm, hy⟩)
  | some k =>
    obtain ⟨hp, hq⟩ := hm.resolve_left (by simp)
    by_cases he : x.1 = k
    · subst k
      exact (frontier_own (i := .inl s) (y := x) hl.live.inv).trans
        ((own hl hr hn hp hq s).trans (frontier_own (i := .inl s) hr.live.inv).symm)
    exact cross hl hr hn hp hq he s

private theorem copy (hl : Tags.Good d l g) (hs : g.sess s = ∅)
    (hy : y.2 ∈ (versions l y.1).take d) :
    ∃ g', Tags.Good d (l ++ [Probes.read s y]) g' ∧ g'.le = g.le ∧ g'.sess s = g.past y ∧
      ∀ i, i ≠ Sum.inl s → frontier g' i = frontier g i := by
  have he := hl.live.first_step (a := Probes.read s y) hs (Probes.reads_read s y)
  rw [Probes.writes_read] at he
  refine ⟨_, ⟨stale_append_read_iff.mpr ⟨hl.adm, hy⟩,
    (run_concat_of_some hl.run _).trans he⟩, addWriter_empty _ _, ?_, ?_⟩
  · change (g.push s (g.past y) ∅ g.le).sess s = _
    simpa [Graph.sess_push, addWriter_empty] using (hl.live.inv.past y).closed hl.live.inv
  intro i hi
  change frontier (g.push s (g.past y) ∅ g.le) i = _
  have hni : i ∉ indices s ∅ := by simp [indices, hi]
  simp only [frontier_push, Finset.union_empty, addWriter_empty, ite_eq_right hni]
  cases i with
  | inl u => exact (hl.live.inv.sess u).closed hl.live.inv
  | inr u => exact (hl.live.inv.past u).closed hl.live.inv

/-- Take two successful full runs on `Admissible.stale (d + 1)` with the same
recent cells. Suppose no common admissible continuation separates the CC verdicts.
For a session row or a live version row and a live source, the two frontiers agree
on the conflict mark. They also agree on each key tag if the source has room. -/
theorem row (hl : Tags.Good (d + 1) l g) (hr : Tags.Good (d + 1) r h)
    (hn : ¬ Distinguishable .cc (Admissible.stale (d + 1)) l r)
    (hc : Recent (d + 1) l C) (hd : Recent (d + 1) r C)
    (hi : keep (C.image Prod.fst) i = true) (hx : x ∈ C.image Prod.fst)
    (ht : t = none ∨ Projection.Room (d + 1) C x) :
    Hits g.le (frontier g i) x t ↔ Hits h.le (frontier h i) x t := by
  have hxl := hc.mem.mp hx
  have hxr := hd.mem.mp hx
  have hm : t = none ∨ x.2 ∈ (versions l x.1).take d ∧ x.2 ∈ (versions r x.1).take d := by
    refine ht.imp_right ?_
    rintro ⟨⟨a, n⟩, hu, rfl, he⟩
    have hnd := Nat.lt_of_succ_lt_succ he
    exact ⟨List.mem_of_getElem? ((List.getElem?_take_of_lt hnd).trans ((hc a n).mp hu).2),
      List.mem_of_getElem? ((List.getElem?_take_of_lt hnd).trans ((hd a n).mp hu).2)⟩
  cases i with
  | inl s => exact session hl hr hn hxl hxr hm s
  | inr y =>
    have hy : y ∈ C.image Prod.fst := of_decide_eq_true hi
    obtain ⟨s, _, hs, ht⟩ := common_session hl.live hr.live 0
    obtain ⟨_, hp, ep, sp, _⟩ := copy hl hs (hc.mem.mp hy)
    obtain ⟨_, hq, eq, sq, _⟩ := copy hr ht (hd.mem.mp hy)
    have e := session (x := x) (t := t) hp hq
      (fun e => hn (distinguishable_of_append e)) (by rw [versions_concat]; exact hxl)
      (by rw [versions_concat]; exact hxr) (by rw [versions_concat, versions_concat]; exact hm) s
    rw [ep, eq, sp, sq] at e
    exact e

/-- To detect a path to key `k` through a different writer, test a conflict
if `k` is the key of the source. Otherwise test the tag for `k`. -/
def testMark (y : Version) (k : ℕ) : Option ℕ :=
  if k = y.1 then none else some k

private theorem testMark_iff {z : Version} (hne : z ≠ y) :
    Tag y (testMark y k) z.1 (z ≠ y) ↔ z.1 = k := by
  unfold testMark
  split
  · subst k
    simp [Tag, hne]
  · simp [Tag, eq_comm]

private theorem consecutive (hl : Tags.Good d l g)
    (hx : x.2 ∈ (versions l x.1).take d) (hy : y.2 ∈ (versions l y.1).take d)
    (hs : g.sess s = ∅) (hi : i ≠ Sum.inl s) (hk : y.1 = x.1)
    (hn : g.le x y ≠ true) (k : ℕ) :
    ∃ g', Tags.Good d (l ++ [Probes.read s y, Probes.read s x]) g' ∧
      (Hits g'.le (frontier g' i) y (testMark y k) ↔
        Hits g.le (frontier g i) y (testMark y k) ∨ Hits g.le (frontier g i) x (some k)) := by
  obtain ⟨p, hp, ep, sp, fp⟩ := copy hl hs hy
  let P := p.sess s ∪ p.past x
  have hy' := (vers_run hl.run y).mpr (mem_versions.mp (List.mem_of_mem_take hy))
  have hx' : x.2 ∈ (versions (l ++ [Probes.read s y]) x.1).take d := by
    rw [versions_concat]; exact hx
  have hv := (vers_run hp.run x).mpr (mem_versions.mp (List.mem_of_mem_take hx'))
  have hc : conflict p.le P x = false := by
    unfold P
    rw [hp.live.conflict_union, sp, ep, Bool.eq_false_iff,
      ne_eq, conflict, decide_eq_true_eq]
    exact fun ⟨_, hm, _, _, he⟩ => hn (hl.live.inv.rep.trans he (hl.live.inv.past_le hm))
  let q := p.push s P ∅ (extend p.le P x)
  have hq : Tags.Good d (l ++ [Probes.read s y, Probes.read s x]) q := by
    rw [List.append_cons]
    refine ⟨stale_append_read_iff.mpr ⟨hp.adm, hx'⟩, ?_⟩
    rw [run_concat_of_some hp.run]
    simp [Graph.step, Graph.parents, infer, hv, q, P, show
      conflict p.le (p.sess s ∪ p.past x) x = false from hc]
    rfl
  have hf : frontier q i = close q.vers q.le (frontier g i) := by
    rw [show q = p.push _ _ _ _ from rfl, frontier_push]
    have hni : i ∉ indices s ∅ := by simp [indices, hi]
    rw [ite_eq_right hni, fp i hi]
    rfl
  have he (z : Version) : q.le y z = true ↔ g.le y z = true ∨ g.le x z = true := by
    have hm : Hits p.le P y (some x.1) :=
      hits_key.mpr ⟨y, Finset.mem_union_left _ (sp.symm ▸ hl.live.inv.past_self hy'), hk,
        ep.symm ▸ hl.live.inv.refl hy'⟩
    change addWriter _ _ _ y z = true ↔ _
    rw [addWriter_empty, extend_iff, and_iff_right hm, ep]
  refine ⟨q, hq, ?_⟩
  rw [hf, hits_close hq.live.inv hq.live.acyclic, hits_key]
  constructor
  · rintro ⟨z, hz, h, ht⟩
    rcases (he z).mp h with h | h
    · exact .inl ⟨z, hz, h, ht⟩
    · exact .inr ⟨z, hz, (testMark_iff (fun e : z = y => hn (e ▸ h))).mp ht, h⟩
  · rintro (⟨z, hz, h, ht⟩ | ⟨z, hz, ht, h⟩)
    · exact ⟨z, hz, (he _).mpr (.inl h), ht⟩
    · exact ⟨z, hz, (he _).mpr (.inr h), (testMark_iff (fun e : z = y => hn (e ▸ h))).mpr ht⟩

private theorem recent_reads (hc : Recent d l C) (s : ℕ) (y x : Version) :
    Recent d (l ++ [Probes.read s y, Probes.read s x]) C := by
  intro a n
  rw [List.append_cons, versions_concat, versions_concat]
  exact hc a n

/-- Assume successful inputs in `Admissible.stale (d + 1)` with the indicated
graphs and common cells. Version `x` is live. Version `y` has room, has the key
of `x`, and is outside the future of `x` in both graphs. If the inputs are indistinguishable,
the disjunction of the two path tests agrees in each retained row. -/
theorem via_peer (hl : Tags.Good (d + 1) l g) (hr : Tags.Good (d + 1) r h)
    (hn : ¬ Distinguishable .cc (Admissible.stale (d + 1)) l r)
    (hc : Recent (d + 1) l C) (hd : Recent (d + 1) r C)
    (hi : keep (C.image Prod.fst) i = true) (hx : x ∈ C.image Prod.fst)
    (hy : Projection.Room (d + 1) C y) (hk : y.1 = x.1)
    (hu : g.le x y ≠ true) (hv : h.le x y ≠ true) (k : ℕ) :
    (Hits g.le (frontier g i) y (testMark y k) ∨ Hits g.le (frontier g i) x (some k)) ↔
    (Hits h.le (frontier h i) y (testMark y k) ∨ Hits h.le (frontier h i) x (some k)) := by
  obtain ⟨s, hs, hp, hq⟩ :=
    common_session hl.live hr.live (i.elim id (fun _ => 0))
  have hi' : i ≠ Sum.inl s := by rintro rfl; exact hs rfl
  have hy' := Shield.live (Shield.room_mem (B := ∅) hy)
  obtain ⟨_, hp', ep⟩ := consecutive hl (hc.mem.mp hx) (hc.mem.mp hy') hp hi' hk hu k
  obtain ⟨_, hq', eq⟩ := consecutive hr (hd.mem.mp hx) (hd.mem.mp hy') hq hi' hk hv k
  rw [← ep, ← eq]
  exact row hp' hq' (fun e => hn (distinguishable_of_append e)) (recent_reads hc _ _ _)
    (recent_reads hd _ _ _) hi hy' (.inr hy)

variable {σ τ : State}

/-- Assume `2 ≤ d` and an input in `Admissible.stale d`. A successful window run
gives a full graph, a correct cell table and exactly the path marks for live rows and sources. -/
theorem graph (hd : 2 ≤ d) (hl : Admissible.stale d l)
    (hs : (windowChecker d).run l = some σ) :
    ∃ g, Tags.Good d l g ∧ Recent d l σ.cells ∧
      Tracks g (σ.cells.image Prod.fst) g.le σ.paths := by
  have he := sim_run hd hl
  rw [hs] at he
  cases hg : checker.run l with
  | none => rw [hg] at he; exact False.elim he
  | some g =>
    rw [hg] at he
    exact ⟨g, ⟨hl, hg⟩, he⟩

end Observe

variable {σ τ : State}

/-- Two successful runs on `Admissible.stale d` have the same cells, conflicts
and tags of sources with room if the inputs admit the same continuations and
no common admissible continuation gives different CC verdicts. -/
theorem visible_marks (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hf : SameFutures (Admissible.stale d) l r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ) :
    σ.cells = τ.cells ∧ ∀ i a t, t = none ∨ Projection.Room d σ.cells a →
      ((i, a, t) ∈ σ.paths ↔ (i, a, t) ∈ τ.paths) := by
  by_cases hd : d ≤ 1
  · rw [run_small hd] at hs ht
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj ht
    exact ⟨rfl, fun _ _ _ _ => Iff.rfl⟩
  obtain _ | d := d
  · omega
  obtain ⟨g, hg, hc, hp⟩ := Observe.graph (by omega) hl hs
  obtain ⟨h, hh, he, hq⟩ := Observe.graph (by omega) hr ht
  have eq := cells_of_futures hl hf hc he
  rw [← eq] at he hq
  refine ⟨eq, fun i a t hm => ?_⟩
  rw [hp, hq]
  exact and_congr_right fun hi => and_congr_right fun ha =>
    Observe.row hg hh hn hc he hi ha hm

end IsolationMonitoring.Optimal.CC.Window
