module

public import IsolationMonitoring.Monitoring.Optimal.CC.ManyCorrect
public import IsolationMonitoring.Monitoring.Probes

/-!
# Reads and writes that test a CC graph

`Live` describes a successful run on an input without a late writer. `Live.first_read` shows
that a read in a session with an empty frontier copies a version frontier. `Live.last_read`
tests the order after an update that puts one version above the others of its key in the
session. With an empty session frontier and a fresh version, `Live.order_probe` tests the
writer order and `Live.session_probe` tests membership in a different session's frontier.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History Relation

/-- An admissible input on which the checker gives a graph. -/
structure Live (l : List (Arrival ℕ ℕ)) (g : Graph) : Prop where
  /-- The input has no late writer. -/
  adm : Admissible.noLateWriter l
  /-- The state contains the graph. -/
  run : checker.run l = some g

/-- An arrival that reads one version. The value can also have no writer. -/
def readAt (s : ℕ) (x : Version) : Arrival ℕ ℕ := ⟨s, ⟨[.read x.1 x.2]⟩⟩

/-- A read of one version is the shared read probe. -/
theorem readAt_eq_read (s : ℕ) (x : Version) : readAt s x = Probes.read s x := rfl

/-- An arrival that writes the key and value of `c`. -/
def writeAt (s : ℕ) (c : Version) : Arrival ℕ ℕ := ⟨s, ⟨[.write c.1 c.2]⟩⟩

/-- One transaction reads `y` and writes `c`. -/
def readWriteAt (s : ℕ) (y c : Version) : Arrival ℕ ℕ :=
  ⟨s, ⟨[.read y.1 y.2, .write c.1 c.2]⟩⟩

/-- No arrival reads `c` externally or gives it as a last write. -/
def Unused (l : List (Arrival ℕ ℕ)) (c : Version) : Prop :=
  ∀ a ∈ l, c ∉ a.txn.extReads ∧ a.txn.lastWrite c.1 ≠ some c.2

variable {l : List (Arrival ℕ ℕ)} {g : Graph} {s t : ℕ} {x y z c : Version}
  {H : History ℕ ℕ}

@[simp] theorem reads_readAt (s : ℕ) (x : Version) : (readAt s x).txn.extReads = [x] := rfl

@[simp] theorem sid_readAt (s : ℕ) (x : Version) : (readAt s x).sid = s := rfl

@[simp] theorem writes_readAt (s : ℕ) (x : Version) : writes (readAt s x).txn = ∅ := rfl

@[simp] theorem reads_writeAt (s : ℕ) (c : Version) : (writeAt s c).txn.extReads = [] := rfl

@[simp] theorem writes_writeAt (s : ℕ) (c : Version) : writes (writeAt s c).txn = {c} := by
  ext y
  simp only [mem_writes, writeAt, Txn.lastWrite, Txn.bufAux, Function.update_apply,
    Finset.mem_singleton]
  split
  next e => simp [Prod.ext_iff, e, eq_comm]
  next e => simp [Prod.ext_iff, e]

@[simp] theorem reads_readWriteAt (s : ℕ) (y c : Version) :
    (readWriteAt s y c).txn.extReads = [y] := rfl

@[simp] theorem writes_readWriteAt (s : ℕ) (y c : Version) :
    writes (readWriteAt s y c).txn = {c} := by
  rw [← writes_writeAt s]
  ext z
  rw [mem_writes, mem_writes]
  rfl

theorem adm_read (h : Admissible.noLateWriter l) (s : ℕ) (x : Version) :
    Admissible.noLateWriter (l ++ [readAt s x]) :=
  h.concat_of_not_writes rfl (fun _ => List.not_mem_nil)

theorem Unused.adm_write (hc : Unused l c) (h : Admissible.noLateWriter l) (s : ℕ) :
    Admissible.noLateWriter (l ++ [writeAt s c]) := by
  refine h.concat rfl fun k v hw => ?_
  have e : (k, v) ∈ writes (writeAt s c).txn := mem_writes.mpr hw
  obtain rfl : (k, v) = c := by simpa using e
  exact ⟨List.not_mem_nil, hc⟩

theorem Unused.adm_readWrite (hc : Unused l c) (h : Admissible.noLateWriter l)
    (s : ℕ) (hy : c ≠ y) : Admissible.noLateWriter (l ++ [readWriteAt s y c]) := by
  refine h.concat rfl fun k v hw => ?_
  have e : (k, v) ∈ writes (readWriteAt s y c).txn := mem_writes.mpr hw
  obtain rfl : (k, v) = c := by simpa using e
  exact ⟨fun h => hy (List.mem_singleton.mp h), hc⟩

theorem Live.inv (h : Live l g) : Inv (ofTrace l) g := inv_run h.adm h.run

theorem Live.acyclic (h : Live l g) : Acyclic (satRel (ofTrace l)) :=
  (sat_iff_acyclic (le_refl _)).mp
    ((monitors l h.adm).mp (verdictAfter_eq_true_iff.mpr ⟨g, h.run⟩))

theorem Live.unused (h : Live l g) (hc : Unused l c) : c ∉ g.vers := by
  intro hm
  obtain ⟨a, ha, hw⟩ := (vers_run h.run c).mp hm
  exact (hc a ha).2 hw

theorem Live.empty_session (h : Live l g) (hs : ∀ a ∈ l, a.sid ≠ s) : g.sess s = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨a, ha, he⟩ := h.inv.sess_used hx
  exact hs a ha he

theorem Inv.refl (h : Inv H g) (hx : x ∈ g.vers) : g.le x x = true := by
  obtain ⟨_, hw⟩ := (h.vers x).mp hx
  exact h.rep.refl hw

theorem Inv.past_self (h : Inv H g) (hx : x ∈ g.vers) : x ∈ g.past x := by
  obtain ⟨u, hu⟩ := (h.vers x).mp hx
  exact (h.past x).mem h.rep hu ⟨u, hu, u, hu, .refl⟩

theorem Inv.past_le (h : Inv H g) (hx : x ∈ g.past y) : g.le x y = true := by
  obtain ⟨z, ⟨p, hp, u, hu, hup⟩, _, hxz⟩ := (h.past y x).mp hx
  exact h.rep.trans hxz ((h.rep.path hu hp).mpr
    (ReflTransGen.mono (fun _ _ he => Or.inl he) _ _ hup))

theorem Front.down {P : Finset Version} {A : Version → Prop} (hp : Front g.le A P)
    (h : Inv H g) (hy : y ∈ P) (hk : y.1 = x.1) (he : g.le x y = true) : x ∈ P := by
  obtain ⟨z, hz, hk', hyz⟩ := (hp y).mp hy
  exact (hp x).mpr ⟨z, hz, hk'.trans hk, h.rep.trans he hyz⟩

theorem Front.closed {P : Finset Version} {A : Version → Prop} (hp : Front g.le A P)
    (h : Inv H g) : close g.vers g.le P = P := by
  ext x
  rw [close, Finset.mem_filter]
  constructor
  · rintro ⟨_, y, hy, hk, he⟩
    exact hp.down h hy hk he
  · intro hx
    obtain ⟨_, _, _, he⟩ := (hp x).mp hx
    have hv := (h.le_mem he).1
    exact ⟨hv, x, hx, rfl, h.refl hv⟩

theorem Live.no_past_conflict (h : Live l g) (x : Version) :
    conflict g.le (g.past x) x = false := by
  rw [Bool.eq_false_iff, ne_eq, conflict, decide_eq_true_eq]
  rintro ⟨y, hy, hk, hn, he⟩
  exact hn (h.inv.rep.antisymm h.acyclic hk (h.inv.past_le hy) he)

theorem Inv.extend_past (h : Inv H g) (x : Version) : extend g.le (g.past x) x = g.le := by
  apply Order.ext
  intro a b
  rw [Bool.eq_iff_iff]
  simp only [extend_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, Or.inl⟩
  rintro (hab | ⟨⟨y, hy, _, hay⟩, hxb⟩)
  · exact hab
  · exact h.rep.trans (h.rep.trans hay (h.past_le hy)) hxb

/-- Assume `Live l g` and an empty frontier for the arriving session. Let the transaction
have one external read of `y`. The read leaves the writer order unchanged. Then `push` uses
`g.past y` and the writes of the transaction to update the graph. -/
theorem Live.first_step (h : Live l g) {a : Arrival ℕ ℕ} (hs : g.sess a.sid = ∅)
    (he : a.txn.extReads = [y]) :
    g.step a = some (g.push a.sid (g.past y) (writes a.txn) g.le) := by
  by_cases hy : y ∈ g.vers
  · simp [Graph.step, he, hy, Graph.parents, hs, infer, h.no_past_conflict, h.inv.extend_past]
  · have hp : g.past y = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ hx => hy (h.inv.past_mem hx).1
    simp [Graph.step, he, hy, Graph.parents, hs, infer, hp]

theorem addWriter_empty (r : Order) (P : Finset Version) : addWriter r P ∅ = r := by
  apply Order.ext
  intro a b
  simp [addWriter_apply]

/-- Assume `Live l g`. A read of `y` in a session with an empty frontier preserves `Live`
and sets that session's frontier to `g.past y`. -/
theorem Live.first_read (h : Live l g) (hs : g.sess s = ∅) (y : Version) :
    ∃ g', Live (l ++ [readAt s y]) g' ∧ g'.sess s = g.past y := by
  have he := h.first_step (a := readAt s y) hs (reads_readAt s y)
  rw [writes_readAt] at he
  refine ⟨_, ⟨adm_read h.adm _ _, (run_concat_of_some h.run _).trans he⟩, ?_⟩
  change (g.push s (g.past y) ∅ g.le).sess s = _
  simpa [Graph.sess_push, addWriter_empty] using (h.inv.past y).closed h.inv

theorem Live.conflict_union (h : Live l g) (P : Finset Version) (x : Version) :
    conflict g.le (P ∪ g.past x) x = conflict g.le P x := by
  rw [Bool.eq_iff_iff, conflict, conflict, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hk, hn, he⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · exact ⟨y, hy, hk, hn, he⟩
    · exact (hn (h.inv.rep.antisymm h.acyclic hk (h.inv.past_le hy) he)).elim
  · rintro ⟨y, hy, ht⟩
    exact ⟨y, Finset.mem_union_left _ hy, ht⟩

/-- After a successful run on an input without a late writer, a single read fails exactly
when it conflicts with the session frontier. -/
theorem Live.read_failure (h : Live l g) (s : ℕ) (x : Version) :
    checker.run (l ++ [readAt s x]) = none ↔ conflict g.le (g.sess s) x = true := by
  rw [run_concat_of_some h.run]
  by_cases hx : x ∈ g.vers
  · cases he : conflict g.le (g.sess s) x <;>
      simp [Graph.step, hx, Graph.parents, infer, h.conflict_union, he]
    rfl
  · have hc : conflict g.le (g.sess s) x = false := by
      rw [Bool.eq_false_iff, ne_eq, conflict, decide_eq_true_eq]
      exact fun ⟨_, _, _, _, he⟩ => hx (h.inv.le_mem he).1
    simp [Graph.step, hx, infer, hc]

/-- Assume `Live` for the result of `push`. Let `c` belong to `P ∪ W` and let all members with
its key reach it in the updated order. A read of a different pair `x` with that key in the
updated session fails exactly when `x` is below `c`. -/
theorem Live.last_read {P W : Finset Version} {r : Order}
    (h : Live l (g.push s P W r)) (hk : c.1 = x.1) (hn : c ≠ x) (hc : c ∈ P ∪ W)
    (hm : ∀ y ∈ P ∪ W, y.1 = x.1 → addWriter r P W y c = true) :
    checker.run (l ++ [readAt s x]) = none ↔ addWriter r P W x c = true := by
  rw [h.read_failure, conflict, decide_eq_true_eq]
  have hs : (g.push s P W r).sess s = close (g.vers ∪ W) (addWriter r P W) (P ∪ W) := by
    simp [Graph.sess_push]
  rw [hs]
  constructor
  · rintro ⟨y, hy, hyk, _, hxy⟩
    obtain ⟨_, z, hz, hzk, hyz⟩ := Finset.mem_filter.mp hy
    exact h.inv.rep.trans hxy (h.inv.rep.trans hyz (hm z hz (hzk.trans hyk)))
  · intro hxc
    have hv : c ∈ g.vers ∪ W := (h.inv.le_mem (x := x) (y := c) hxc).2
    exact ⟨c, Finset.mem_filter.mpr ⟨hv, c, hc, rfl, hm c hc hk⟩, hk, hn, hxc⟩

/-- Assume `Live l g` and an empty frontier for session `s`. Let `c` be unused in `l`, with
the key of `x` and distinct from `x` and `y`. Session `s` reads `y` and writes `c`.
Its next read of `x` fails exactly when `g.le x y` holds. The case `x = y` tests existence. -/
theorem Live.order_probe (h : Live l g) (hs : g.sess s = ∅) (hc : Unused l c)
    (hk : c.1 = x.1) (hn : c ≠ x) (hy : c ≠ y) :
    checker.run (l ++ [readWriteAt s y c, readAt s x]) = none ↔ g.le x y = true := by
  have he := h.first_step (a := readWriteAt s y c) hs (reads_readWriteAt s y c)
  rw [writes_readWriteAt] at he
  have h' : Live (l ++ [readWriteAt s y c]) (g.push s (g.past y) {c} g.le) :=
    ⟨hc.adm_readWrite h.adm s hy, (run_concat_of_some h.run _).trans he⟩
  have hm : ∀ z ∈ g.past y ∪ {c}, z.1 = x.1 → addWriter g.le (g.past y) {c} z c = true := by
    intro z hz _
    rcases Finset.mem_union.mp hz with hz | hz
    · have hzz := h.inv.refl (h.inv.past_mem hz).2
      simp only [addWriter_apply, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨Finset.mem_singleton_self _, Or.inr ⟨z, hz, hzz⟩⟩
    · simp [addWriter_apply, Finset.mem_singleton.mp hz]
  rw [List.append_cons, h'.last_read hk hn (by simp) hm]
  simp only [addWriter_apply, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_singleton, hn.symm,
    false_or, true_and]
  constructor
  · rintro (hxc | ⟨z, hz, hxz⟩)
    · exact (h.unused hc (h.inv.le_mem hxc).2).elim
    · exact h.inv.rep.trans hxz (h.inv.past_le hz)
  · exact fun hxy => Or.inr ⟨y, h.inv.past_self (h.inv.le_mem hxy).2, hxy⟩

/-- A stored version with no other version above or below it. -/
structure Independent (g : Graph) (c : Version) : Prop where
  /-- The version has a writer. -/
  mem : c ∈ g.vers
  /-- Each version `y` with `g.le c y = true` equals `c`. -/
  above : ∀ y, g.le c y = true → y = c
  /-- Each version `y` with `g.le y c = true` equals `c`. -/
  below : ∀ y, g.le y c = true → y = c

theorem Independent.past (hc : Independent g c) (h : Inv H g) : g.past c = {c} := by
  ext y
  rw [Finset.mem_singleton]
  exact ⟨fun hy => hc.below y (h.past_le hy), fun e => e.symm ▸ h.past_self hc.mem⟩

/-- Assume `Live l g` and an empty frontier for session `t`. A write of an unused pair by `t`
gives an independent version and preserves the frontier of any other session `s`. -/
theorem Live.independent_write (h : Live l g) (ht : g.sess t = ∅) (hc : Unused l c)
    (hne : s ≠ t) :
    ∃ g', Live (l ++ [writeAt t c]) g' ∧ Independent g' c ∧ g'.sess s = g.sess s := by
  let q := g.push t ∅ {c} g.le
  have hw : g.step (writeAt t c) = some q := by
    have e : (writeAt t c).sid = t := rfl
    simp [Graph.step, Graph.parents, infer, e, ht, q]
  have hv : c ∉ g.vers := h.unused hc
  refine ⟨q, ⟨hc.adm_write h.adm t, (run_concat_of_some h.run _).trans hw⟩, ?_, ?_⟩
  · refine ⟨by simp [q, Graph.push], fun y hy => ?_, fun y hy => ?_⟩
    · simp [q, Graph.push, addWriter_apply] at hy
      exact hy.resolve_left fun he => hv (h.inv.le_mem he).1
    · simp [q, Graph.push, addWriter_apply] at hy
      exact hy.resolve_left fun he => hv (h.inv.le_mem he).2
  · have he : q.sess s = close (g.vers ∪ {c}) (addWriter g.le ∅ {c}) (g.sess s) := by
      simp [q, Graph.sess_push, hne]
    rw [he]
    ext x
    rw [close, Finset.mem_filter]
    constructor
    · rintro ⟨_, y, hy, hk, hxy⟩
      have hn : y ≠ c := fun e => hv (e ▸ h.inv.sess_mem hy)
      exact (h.inv.sess s).down h.inv hy hk (by simpa [addWriter_apply, hn] using hxy)
    · intro hx
      have hxm := h.inv.sess_mem hx
      exact ⟨Finset.mem_union_left _ hxm, x, hx, rfl, by simp [addWriter_apply, h.inv.refl hxm]⟩

theorem Live.read_independent (h : Live l g) (hc : Independent g c) (s : ℕ) :
    Live (l ++ [readAt s c])
      (g.push s (g.sess s ∪ {c}) ∅ (extend g.le (g.sess s ∪ {c}) c)) := by
  have hn : conflict g.le (g.sess s ∪ {c}) c = false := by
    rw [Bool.eq_false_iff, ne_eq, conflict, decide_eq_true_eq]
    exact fun ⟨y, _, _, hne, hy⟩ => hne (hc.above y hy)
  refine ⟨adm_read h.adm s c, ?_⟩
  rw [run_concat_of_some h.run]
  simp at hn
  simp [Graph.step, infer, Graph.parents, hc.mem, hc.past h.inv, hn]
  rfl

/-- Assume `Live l g`. Let `c` be independent and `x` a different pair with the same key.
Reading `c` and then `x` in one session fails exactly when its old frontier contains `x`. -/
theorem Live.two_reads (h : Live l g) (hc : Independent g c) (s : ℕ)
    (hk : c.1 = x.1) (hn : c ≠ x) :
    checker.run (l ++ [readAt s c, readAt s x]) = none ↔ x ∈ g.sess s := by
  let P := g.sess s ∪ {c}
  have hcc := h.inv.refl hc.mem
  have hm : ∀ y ∈ P ∪ ∅, y.1 = x.1 →
      addWriter (extend g.le P c) P ∅ y c = true := by
    intro y hy hyk
    have hmem : y ∈ P := by simpa using hy
    have hv : y ∈ g.vers := by
      rcases Finset.mem_union.mp hmem with hy' | hy'
      · exact h.inv.sess_mem hy'
      · rw [Finset.mem_singleton.mp hy']
        exact hc.mem
    rw [addWriter_empty]
    simp only [extend_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨⟨y, hmem, hyk.trans hk.symm, h.inv.refl hv⟩, hcc⟩
  rw [List.append_cons, (h.read_independent hc s).last_read hk hn (by simp) hm, addWriter_empty]
  simp only [extend_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hcc, and_true]
  have hxc : g.le x c ≠ true := fun he => hn (hc.below x he).symm
  constructor
  · rintro (he | ⟨y, hy, hyk, hxy⟩)
    · exact (hxc he).elim
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (h.inv.sess s).down h.inv hy (hyk.trans hk) hxy
    · exact (hxc (Finset.mem_singleton.mp hy ▸ hxy)).elim
  · exact fun hx => Or.inr ⟨x, Finset.mem_union_left _ hx, hk.symm, h.inv.refl (h.inv.sess_mem hx)⟩

/-- Assume `Live l g` and an empty frontier for session `t`. Let `c` be unused and `x` a
different pair with the same key. Session `t` writes `c`. A different session `s` reads `c`
and then `x`. The extension fails exactly when `x` was in the frontier of `s`. -/
theorem Live.session_probe (h : Live l g) (ht : g.sess t = ∅) (hc : Unused l c)
    (hne : s ≠ t) (hk : c.1 = x.1) (hn : c ≠ x) :
    checker.run (l ++ [writeAt t c, readAt s c, readAt s x]) = none ↔ x ∈ g.sess s := by
  obtain ⟨g', h', hi, he⟩ := h.independent_write ht hc hne
  rw [List.append_cons, h'.two_reads hi s hk hn, he]

end IsolationMonitoring.Optimal.CC.ManyKeys
