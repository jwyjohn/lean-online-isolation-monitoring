module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.SER.Correct
public import IsolationMonitoring.Monitoring.Probes

/-!
# Read probes for Serializability

`Accepted.of_sat` gives an accepted port state for each input in `resolvedUpdate`
that satisfies SER.
`Accepted.version_order` relates the writer columns to the order of the versions of a key.
`Agree` describes two accepted inputs in `resolvedUpdate` that no common continuation
distinguishes. `Agree.session` uses one read to compare session columns. `Agree.writer`
uses two reads in a new session to compare writer columns. `Agree.closed` recovers
the existence of children from those columns.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open History Admissible Relation OnlineChecker
open Probes (read)

/-- An accepted input with the promise `resolvedUpdate` and its state. -/
structure Accepted (l : List (Arrival ℕ ℕ)) (c : Core) : Prop where
  adm : resolvedUpdate l
  run : serChecker.run l = some c

/-- The two inputs satisfy SER and agree on each common continuation in `resolvedUpdate`. -/
structure Agree (l r : List (Arrival ℕ ℕ)) (c d : Core) : Prop where
  left : Accepted l c
  right : Accepted r d
  same : ¬ Distinguishable .ser resolvedUpdate l r

variable {l r : List (Arrival ℕ ℕ)} {c d : Core} {x y t : Version} {q : Src} {s k v w : ℕ}

namespace Accepted

/-- The port checker reaches an accepted state on each input in `resolvedUpdate`
that satisfies SER. -/
theorem of_sat (hl : resolvedUpdate l) (hs : ofTrace l ⊨ .ser) : ∃ c, Accepted l c := by
  have he : (serChecker.run l : Option Core).isSome := (monitors l hl).mpr hs
  obtain ⟨c, hr⟩ := Option.isSome_iff_exists.mp he
  exact ⟨c, hl, hr⟩

theorem model (h : Accepted l c) : Model (ofTrace l) c := ((run_spec h.adm.1).2 c h.run).2

theorem acyclic (h : Accepted l c) : Acyclic (ofTrace l).toAbs.serGraph :=
  ((run_spec h.adm.1).2 c h.run).1

theorem known_iff (h : Accepted l c) :
    c.known x = true ↔ ∃ b ∈ l, b.txn.lastWrite x.1 = some x.2 :=
  (h.model.known x).trans writer?_ofTrace_isSome_iff

theorem reach_closed (h : Accepted l c) (hr : c.reach t q = true) : c.closed t = true := by
  obtain ⟨u, _, ht, _⟩ := (h.model.reach _ _).mp hr
  exact (h.model.closed _).mpr ⟨u, ht⟩

theorem row_empty (h : Accepted l c) (ht : c.closed t = false) (q : Src) :
    c.reach t q = false :=
  Bool.eq_false_iff.mpr fun hr => Bool.noConfusion (ht.symm.trans (h.reach_closed hr))

theorem writer_known (h : Accepted l c) (hr : c.reach t (.ver x) = true) :
    c.known x = true := by
  obtain ⟨_, v, _, hv, _⟩ := (h.model.reach _ _).mp hr
  exact (h.model.known _).mpr (Option.isSome_iff_exists.mpr ⟨v, hv⟩)

theorem closed_iff (h : Accepted l c) :
    c.closed x = true ↔ ∃ y, c.reach x (.ver y) = true := by
  refine ⟨fun hx => ?_, fun ⟨_, hr⟩ => h.reach_closed hr⟩
  obtain ⟨u, hu⟩ := (h.model.closed x).mp hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hu.2)
  exact ⟨(x.1, v), (h.model.reach _ _).mpr ⟨u, u, hu,
    (writer?_eq_some_iff h.adm.1.1).mpr ⟨hu.mem, hv⟩, .refl⟩⟩

theorem path_to_writer (h : Accepted l c) (hr : c.reach x (.ver y) = true)
    {u v : TxnId} (hu : (ofTrace l).writer? x.1 x.2 = some u)
    (hv : (ofTrace l).writer? y.1 y.2 = some v) :
    TransGen (ofTrace l).toAbs.serGraph u v := by
  obtain ⟨z, v', hz, hv', hp⟩ := (h.model.reach _ _).mp hr
  have he : v = v' := Option.some.inj (hv.symm.trans hv')
  subst v'
  exact TransGen.head' (.inl (hz.child hu).rel) hp

theorem self_false (h : Accepted l c) (x : Version) : c.reach x (.ver x) = false := by
  refine Bool.eq_false_iff.mpr fun hr => ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ((h.model.known x).mp (h.writer_known hr))
  exact h.acyclic.irrefl u (h.path_to_writer hr hu hu)

theorem reach_of_child_path (h : Accepted l c) {a b : TxnId}
    (ha : (ofTrace l).writer? k v = some a) (hb : (ofTrace l).writer? k w = some b)
    (hp : TransGen ((ofTrace l).toAbs.Child k) a b) :
    c.reach (k, v) (.ver (k, w)) = true := by
  obtain ⟨u, hu, hp⟩ := TransGen.head'_iff.mp hp
  obtain ⟨v', hr, hw⟩ := mem_toAbs_reads.mp hu.1
  have e := Option.some.inj ((lastWrite_of_writer? ha).symm.trans (lastWrite_of_writer? hw))
  subst v'
  exact (h.model.reach _ _).mpr ⟨u, b, ⟨⟨Option.isSome_iff_exists.mpr ⟨a, ha⟩, hr⟩, hu.2⟩, hb,
    ReflTransGen.mono AbsHistory.rel_le_serGraph _ _ (AbsHistory.reflTransGen_child_le_rel _ _ hp)⟩

/-- On accepted inputs in `resolvedUpdate`, the writer columns give the strict chain order. -/
theorem version_order (h : Accepted l c) {a b : TxnId}
    (ha : (ofTrace l).writer? k v = some a) (hb : (ofTrace l).writer? k w = some b) :
    c.reach (k, v) (.ver (k, w)) = true ↔ TransGen ((ofTrace l).toAbs.Child k) a b := by
  refine ⟨fun hr => ?_, h.reach_of_child_path ha hb⟩
  have hp := h.path_to_writer hr ha hb
  rcases h.adm.chain (AbsHistory.noFork_of_acyclic_serGraph h.acyclic)
      (toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (lastWrite_of_writer? ha)))
      (toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (lastWrite_of_writer? hb))) with hc | hc
  · exact (reflTransGen_iff_eq_or_transGen.mp hc).resolve_left fun e =>
      h.acyclic.irrefl a (e ▸ hp)
  exact absurd (hp.trans_left (ReflTransGen.mono AbsHistory.rel_le_serGraph _ _
    (AbsHistory.reflTransGen_child_le_rel _ _ hc))) (h.acyclic.irrefl a)

theorem comparable (h : Accepted l c) (hv : c.known (k, v) = true)
    (hw : c.known (k, w) = true) (hne : v ≠ w) :
    c.reach (k, v) (.ver (k, w)) = true ∨ c.reach (k, w) (.ver (k, v)) = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((h.model.known _).mp hv)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h.model.known _).mp hw)
  have hn : a ≠ b := by
    rintro rfl
    exact hne (Option.some.inj ((lastWrite_of_writer? ha).symm.trans (lastWrite_of_writer? hb)))
  rcases h.adm.chain (AbsHistory.noFork_of_acyclic_serGraph h.acyclic)
      (toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (lastWrite_of_writer? ha)))
      (toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (lastWrite_of_writer? hb))) with hc | hc
  · exact .inl (h.reach_of_child_path ha hb
      ((reflTransGen_iff_eq_or_transGen.mp hc).resolve_left hn.symm))
  exact .inr (h.reach_of_child_path hb ha
    ((reflTransGen_iff_eq_or_transGen.mp hc).resolve_left hn))

theorem unused_session (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s) (t : Version) :
    c.reach t (.sess s) = false := by
  refine Bool.eq_false_iff.mpr fun hr => ?_
  obtain ⟨_, u, _, hu, -⟩ := (h.model.reach _ _).mp hr
  obtain ⟨b, hb, he, -⟩ := exists_arrival_of_mem_ofTrace hu.mem
  exact hs b hb (he.trans hu.2)

theorem adm_read (h : Accepted l c) (s : ℕ) (x : Version) :
    resolvedUpdate (l ++ [read s x]) :=
  resolvedUpdate_concat_iff.mpr ⟨h.adm, h.adm.1.concat_of_not_writes rfl
    (fun _ => List.not_mem_nil), fun _ hk => absurd hk List.not_mem_nil⟩

theorem run_read (h : Accepted l c) (s : ℕ) (x : Version) :
    serChecker.run (l ++ [read s x]) =
      if c.reach x (.sess s) then none else some (c.add (read s x)) := by
  rw [run_concat_of_some h.run]
  simp [Core.step, Core.fork, Core.cycle, Core.intoNew, Probes.read, Txn.extReads, Txn.extReadsAux,
    Txn.Writes, Txn.writeKeys, Op.writeKey?, h.self_false]
  split <;> rfl

theorem read_unused (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s) (x : Version) :
    Accepted (l ++ [read s x]) (c.add (read s x)) :=
  ⟨h.adm_read s x, by rw [h.run_read, h.unused_session hs]; rfl⟩

theorem read_session (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s) (x t : Version) :
    (c.add (read s x)).reach t (.sess s) = c.reach t (.ver x) := by
  simp [Core.reach_add, Core.child, Core.keep, Core.joins, Core.intoNew, Probes.read, Txn.extReads,
    Txn.extReadsAux, Txn.Writes, Txn.writeKeys, Op.writeKey?, h.unused_session hs]

end Accepted

namespace Agree

theorem symm (h : Agree l r c d) : Agree r l d c :=
  ⟨h.right, h.left, fun hd => h.same (distinguishable_symm hd)⟩

theorem concat (h : Agree l r c d) {a : Arrival ℕ ℕ} {c' d' : Core}
    (hl : Accepted (l ++ [a]) c') (hr : Accepted (r ++ [a]) d') :
    Agree (l ++ [a]) (r ++ [a]) c' d' :=
  ⟨hl, hr, fun hd => h.same (distinguishable_of_append hd)⟩

/-- Agreement on one more read gives equal session entries. -/
theorem session (h : Agree l r c d) (t : Version) (s : ℕ) :
    c.reach t (.sess s) = d.reach t (.sess s) := by
  have hl := h.left.adm_read s t
  have hr := h.right.adm_read s t
  have he : ofTrace (l ++ [read s t]) ⊨ .ser ↔ ofTrace (r ++ [read s t]) ⊨ .ser :=
    by_contra fun hn => h.same ⟨[read s t], hl, hr, hn⟩
  rw [← monitors _ hl, ← monitors _ hr] at he
  change (serChecker.run _ : Option Core).isSome = true ↔
    (serChecker.run _ : Option Core).isSome = true at he
  rw [h.left.run_read, h.right.run_read] at he
  cases hc : c.reach t (.sess s) <;> cases hd : d.reach t (.sess s) <;> simp_all

/-- Agreement on two reads in an unused session gives equal writer entries. -/
theorem writer (h : Agree l r c d) (t x : Version) :
    c.reach t (.ver x) = d.reach t (.ver x) := by
  obtain ⟨s, hs⟩ := exists_unused_session (l ++ r)
  have hl : ∀ b ∈ l, b.sid ≠ s := fun b hb => hs b (List.mem_append_left _ hb)
  have hr : ∀ b ∈ r, b.sid ≠ s := fun b hb => hs b (List.mem_append_right _ hb)
  have h' := h.concat (h.left.read_unused hl x) (h.right.read_unused hr x)
  rw [← h.left.read_session hl x t, ← h.right.read_session hr x t]
  exact h'.session t s

/-- Equal writer columns give equal child flags. -/
theorem closed (h : Agree l r c d) (x : Version) : c.closed x = d.closed x := by
  rw [Bool.eq_iff_iff, h.left.closed_iff, h.right.closed_iff]
  exact exists_congr fun y => by rw [h.writer x y]

end Agree

end IsolationMonitoring.Optimal.SER
