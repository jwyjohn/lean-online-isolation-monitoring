module

public import IsolationMonitoring.Checker.Convert
public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.Arrival
public import IsolationMonitoring.Monitoring.Incremental.Program

/-!
# The incremental checker for the weak levels

The incremental checker keeps the history, the pairs that it selected before, the flag `ok`, and a
data structure for incremental reachability. For each arrival it adds the session edge and the
write-read edges of the new transaction (the base edges). Then an edge rule selects pairs of
transactions. The checker ignores each pair that the rule selected for an earlier arrival. For each
other pair `(t₂, t₁)`, it asks if `t₁` reaches `t₂`, and it adds the edge. A positive answer, or a
violation that a local test finds, sets `ok` to `false`. Then the flag stays `false`.

The definition `checkerOf` accepts each edge rule. The checker `checker I` uses the rule that
selects the inferred edges that the new transaction gives.

The step is a query program (`ReachProg`). An implementation of the queries (`ReachImpl`) makes
the program an online checker.

## The base edges and the local test

The step makes one `addEdge` query and no `reachable` query for each base edge. A base edge goes
into the new transaction `t`. If no edge leaves `t`, a base edge closes no cycle.

Let `I ≤ cc`, and let the input with `t` satisfy `Admissible.prefixResolved`. Then a saturation edge
can leave `t` only if `t` is the writer of one of its own external reads
(`wr_self_of_saturation_new`). The writer of a value is the transaction whose last write of the key
has this value. In this case, the write-read edge `(t, t)` is a cycle. The checker finds this case
with a local test (`selfRead`), without a query.
For an `Admissible.writerFirst` input the test is always `false` (`selfRead_eq_false`). The checker
has the test because `Admissible.prefixResolved` permits a transaction that reads from itself.

## Scope

The definitions `checkerOf` and `checker` accept each rule or level, each implementation, and each
input. The correctness theorems have these hypotheses:

* the implementation of the queries is correct (`M.Correct`);
* the level is RC, RA, or CC (`I ≤ cc`);
* the input satisfies `Admissible.prefixResolved`;
* for `checkerOf`, the rule is adequate for the level (`R.Adequate I`).

The file `Monitoring/Incremental/Examples.lean` gives examples of wrong verdicts for a level that is
not weak and for a clean input that does not satisfy `prefixResolved`.

The step computes the edge lists from the full history. For CC, this computation tests paths of
`so ∪ wr`. It is not a part of the query program, and it has no cost in this model.

## Main definitions

* `Incremental.sessionEdges`, `Incremental.wrEdges`, `Incremental.baseEdges`: the edges into the
  new transaction.
* `Incremental.selfRead`: the local test.
* `Incremental.EdgeRule κ ν`: a rule that selects pairs for an arrival, and a local violation
  test.
* `Incremental.EdgeRule.Adequate I R`: the rule `R` is correct for the level `I`.
* `Incremental.LocalState κ ν`: the history, the list `added` of the pairs that the rule selected
  before, and the flag.
* `Incremental.newEdges R c a`: the pairs that the rule selects for `a` and that are not in the list
  `added`.
* `Incremental.startFlag R c a`: the flag before the `reachable` queries of a step.
* `Incremental.stepProg R c a`: the query program of one step.
* `Incremental.checkerOf R M`: the online checker of a rule and an implementation.
* `Incremental.Invariant I M l s`: the invariant of the state `s` after the arrivals `l`.
* `Incremental.readerEdges I H ids t₃`: the inferred edges that the reader `t₃` gives, as a list.
* `Incremental.fullRule I`: the rule that gives each inferred edge of the new transaction.
* `Incremental.checker I M`: the incremental checker of the level `I`.

## Main statements

* `Incremental.invariant_run`: under the hypotheses of `checkerOf_monitors`, the invariant is true
  after each `prefixResolved` input.
* `Incremental.fullRule_adequate`: the rule `fullRule I` is adequate for each level `I`.
* `Incremental.checkerOf_monitors`: for each `I ≤ cc`, each correct implementation `M`, and each
  rule that is adequate for `I`, the checker monitors `I` on `prefixResolved` inputs.
* `Incremental.checker_monitors`: for each `I ≤ cc` and each correct implementation `M`, the
  incremental checker monitors `I` on `prefixResolved` inputs.
* `Incremental.checker_verdictAfter_eq_saturation`: under the same hypotheses, the verdict after
  each prefix is the verdict of the reference checker `Reference.saturation I`.
* `Incremental.checkerOf_run_eq`: two correct implementations give the same local state and the same
  relation after each input.
* `Incremental.checkerOf_verdictAfter_eq`, `Incremental.checker_verdictAfter_eq`: two correct
  implementations give the same verdicts. This is true for each level and each input.

The names with `_of_writerFirst` give the same statements for writer-first inputs.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation Cslib.Algorithms.Lean

variable {κ ν : Type}

/-! ### The edges into the new transaction -/

/-- The session edge into the next transaction of session `s`: the edge from the last
transaction of the session. The list is empty if the session has no transaction. -/
def sessionEdges (H : History κ ν) (s : ℕ) : List (TxnId × TxnId) :=
  match (H.session s).length with
  | 0 => []
  | n + 1 => [(⟨s, n⟩, H.nextId s)]

theorem mem_sessionEdges {H : History κ ν} {s : ℕ} {e : TxnId × TxnId} :
    e ∈ sessionEdges H s ↔
      (H.session s).length ≠ 0 ∧ e = (⟨s, (H.session s).length - 1⟩, H.nextId s) := by
  unfold sessionEdges
  split <;> rename_i h <;> simp [h]

variable [DecidableEq κ] [DecidableEq ν]

/-- The write-read edges into the transaction of the arrival `a` after the history `H`. Each edge
occurs one time. -/
def wrEdges (H : History κ ν) (a : Arrival κ ν) : List (TxnId × TxnId) :=
  (((H.add a).toAbs.reads (H.nextId a.sid)).map Prod.snd).dedup.map fun w =>
    (w, H.nextId a.sid)

/-- The base edges: the session edge and the write-read edges into the new transaction. -/
def baseEdges (H : History κ ν) (a : Arrival κ ν) : List (TxnId × TxnId) :=
  sessionEdges H a.sid ++ wrEdges H a

/-- The local test: the new transaction is the writer of one of its own external reads. Then its
last write of the key has the value of the read. An earlier write of this value does not make the
test `true`. -/
def selfRead (H : History κ ν) (a : Arrival κ ν) : Bool :=
  ((H.add a).toAbs.reads (H.nextId a.sid)).any fun x => decide (x.2 = H.nextId a.sid)

theorem mem_wrEdges {H : History κ ν} {a : Arrival κ ν} {e : TxnId × TxnId} :
    e ∈ wrEdges H a ↔ e.2 = H.nextId a.sid ∧ (H.add a).toAbs.wr e.1 (H.nextId a.sid) := by
  obtain ⟨u, v⟩ := e
  simp [wrEdges, AbsHistory.wr, eq_comm, and_comm]

theorem selfRead_iff {H : History κ ν} {a : Arrival κ ν} :
    selfRead H a = true ↔ (H.add a).toAbs.wr (H.nextId a.sid) (H.nextId a.sid) := by
  simp only [selfRead, AbsHistory.wr, List.any_eq_true, decide_eq_true_eq, List.mem_map]

/-- For a writer-first input, the local test is always `false`. -/
theorem selfRead_eq_false {l : List (Arrival κ ν)} {a : Arrival κ ν}
    (hw : Admissible.writerFirst (l ++ [a])) : selfRead (ofTrace l) a = false := by
  refine Bool.eq_false_iff.mpr fun h => not_wr_self_of_writerFirst hw ?_
  rw [ofTrace_concat]
  exact selfRead_iff.mp h

section Base

variable {H : History κ ν} {a : Arrival κ ν}

/-- Each base edge goes into the new transaction. -/
theorem baseEdges_target {u v : TxnId} (h : FinRel.toRel (baseEdges H a) u v) :
    v = H.nextId a.sid := by
  rcases List.mem_append.mp h with h | h
  · exact congrArg Prod.snd (mem_sessionEdges.mp h).2
  · exact (mem_wrEdges.mp h).1

/-- Each base edge is an edge of `so ∪ wr` after the arrival. -/
theorem baseEdges_le_rel : FinRel.toRel (baseEdges H a) ≤ (H.add a).toAbs.rel := by
  intro u v h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨hlen, he⟩ := mem_sessionEdges.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine Or.inl ⟨rfl, ?_, mem_push.mpr (Or.inr rfl)⟩
    simp only [nextId]
    omega
  · obtain ⟨rfl, hw⟩ := mem_wrEdges.mp h
    exact Or.inr hw

/-- Each edge of `so ∪ wr` after the arrival is a path of old edges and base edges. The session
order is transitive, and the last session edge is sufficient. -/
theorem rel_le_transGen_base (hd : (H.add a).Differentiated) (hr : H.ReadsResolved) :
    (H.add a).toAbs.rel ≤ TransGen (H.toAbs.rel ⊔ FinRel.toRel (baseEdges H a)) := by
  intro u v h
  by_cases hv : v = H.nextId a.sid
  · subst hv
    rcases h with ⟨hs, hi, -⟩ | h
    · have hi' : u.idx < (H.session a.sid).length := hi
      have hs' : u.sid = a.sid := hs
      have hlast : FinRel.toRel (baseEdges H a) ⟨a.sid, (H.session a.sid).length - 1⟩
          (H.nextId a.sid) :=
        List.mem_append_left _ (mem_sessionEdges.mpr ⟨by omega, rfl⟩)
      by_cases he : u.idx = (H.session a.sid).length - 1
      · have hu : u = ⟨a.sid, (H.session a.sid).length - 1⟩ := congrArg₂ TxnId.mk hs' he
        rw [hu]
        exact TransGen.single (Or.inr hlast)
      · refine TransGen.head (Or.inl (Or.inl ⟨hs', ?_, ?_⟩)) (TransGen.single (Or.inr hlast))
        · change u.idx < (H.session a.sid).length - 1
          omega
        · change (H.session a.sid).length - 1 < (H.session a.sid).length
          omega
    · exact TransGen.single (Or.inr (List.mem_append_right _ (mem_wrEdges.mpr ⟨rfl, h⟩)))
  · exact TransGen.single (Or.inl (push_rel_of_ne hd hr hv h))

/-- If the new transaction does not read from itself, no base edge leaves it. -/
theorem not_baseEdges_nextId (hself : selfRead H a = false) (v : TxnId) :
    ¬ FinRel.toRel (baseEdges H a) (H.nextId a.sid) v := by
  intro h
  rcases baseEdges_le_rel _ _ h with hso | hwr
  · exact not_so_push_nextId hso
  · rw [baseEdges_target h] at hwr
    exact Bool.eq_false_iff.mp hself (selfRead_iff.mpr hwr)

end Base

/-! ### The checker of an edge rule -/

/--
An edge rule. It selects pairs of transactions for the arrival `a` after the history `H`. The
checker adds these pairs as edges, after the base edges. A rule can select each pair, also a base
edge. The rule also gives a local test that finds a violation without a query.
-/
structure EdgeRule (κ ν : Type) where
  /-- The pairs that the rule selects for one arrival. -/
  edges : History κ ν → Arrival κ ν → List (TxnId × TxnId)
  /-- The local violation test for one arrival. -/
  bad : History κ ν → Arrival κ ν → Bool

/--
The rule `R` is adequate for the level `I`. The three conditions speak about the inputs that
satisfy `prefixResolved`:

* each selected pair is a saturation edge (it can be a base edge);
* the local test finds only violations;
* if the local test finds nothing, each inferred edge that the new transaction gives is a path of
  `so ∪ wr` and of selected pairs.
-/
structure EdgeRule.Adequate (I : Level) (R : EdgeRule κ ν) : Prop where
  /-- Each selected pair is a saturation edge. -/
  edges_sound : ∀ l a, Admissible.prefixResolved (l ++ [a]) → ∀ e ∈ R.edges (ofTrace l) a,
    (ofTrace (l ++ [a])).toAbs.saturation I e.1 e.2
  /-- The local test finds only violations. -/
  bad_sound : ∀ l a, Admissible.prefixResolved (l ++ [a]) → R.bad (ofTrace l) a = true →
    ¬ ofTrace (l ++ [a]) ⊨ I
  /-- The selected pairs give each inferred edge of the new transaction as a path. -/
  complete : ∀ l a, Admissible.prefixResolved (l ++ [a]) → R.bad (ofTrace l) a = false →
    ∀ t₂ t₁, inferredBy I (ofTrace (l ++ [a])).toAbs (newId l a) t₂ t₁ →
      TransGen ((ofTrace (l ++ [a])).toAbs.rel ⊔ FinRel.toRel (R.edges (ofTrace l) a)) t₂ t₁

/-- The local data of the checker: all data that is not in the reachability structure. -/
structure LocalState (κ ν : Type) where
  /-- The history of the arrivals. -/
  hist : History κ ν
  /-- The pairs that the rule selected for the earlier arrivals. A pair that the checker added only
  as a base edge is not in this list. -/
  added : List (TxnId × TxnId)
  /-- The flag. `false` means that the checker found a violation. -/
  ok : Bool

/--
The pairs that the checker adds after the base edges of the arrival `a`. They are the pairs that the
rule selects for `a` and that are not in the list `c.added`. Each pair occurs one time.

The list `c.added` contains only the pairs that the rule selected before. If a pair is in the graph
only as a base edge, the checker can add it again.

Let `I ≤ cc`, and let the input with the arrival `a` satisfy `prefixResolved`. Then, in the run of
`checker I`, these pairs are the new inferred edges. The theorem `stepQueries_checker` counts them.
-/
def newEdges (R : EdgeRule κ ν) (c : LocalState κ ν) (a : Arrival κ ν) : List (TxnId × TxnId) :=
  (R.edges c.hist a).dedup.filter fun e => e ∉ c.added

/-- The flag before the `reachable` queries of a step. It is `true` if the old flag is `true` and
the two local tests find no violation. -/
def startFlag (R : EdgeRule κ ν) (c : LocalState κ ν) (a : Arrival κ ν) : Bool :=
  c.ok && !selfRead c.hist a && !R.bad c.hist a

/--
The query program of one step. It adds the base edges. For each pair `(t₂, t₁)` of `newEdges` it
asks if `t₁` reaches `t₂`, and it adds the edge. The result is the new local state.
-/
def stepProg (R : EdgeRule κ ν) (c : LocalState κ ν) (a : Arrival κ ν) :
    ReachProg TxnId (LocalState κ ν) :=
  addEdges (baseEdges c.hist a) >>= fun _ =>
    addChecked (startFlag R c a) (newEdges R c a) >>= fun ok =>
      pure ⟨c.hist.add a, newEdges R c a ++ c.added, ok⟩

/--
The online checker of an edge rule `R` and an implementation `M` of the queries. The state is
the local state and the state of the reachability structure.

The definition accepts each rule, each implementation, and each input. The theorem
`checkerOf_monitors` gives correct verdicts for a level `I` under four hypotheses: `I ≤ cc`,
`M.Correct`, `R.Adequate I`, and an input that satisfies `prefixResolved`.
-/
def checkerOf (R : EdgeRule κ ν) (M : ReachImpl TxnId) : OnlineChecker κ ν where
  State := LocalState κ ν × M.State
  init := (⟨∅, [], true⟩, M.empty)
  step s a := (M.run (stepProg R s.1 a) s.2).ret
  verdict s := s.1.ok

section Generic

variable {R : EdgeRule κ ν} {M : ReachImpl TxnId} {I : Level}

/-- The result of one step, as the results of the two programs. -/
theorem run_stepProg (R : EdgeRule κ ν) (M : ReachImpl TxnId) (c : LocalState κ ν)
    (g : M.State) (a : Arrival κ ν) :
    (M.run (stepProg R c a) g).ret =
      (⟨c.hist.add a, newEdges R c a ++ c.added,
        (M.run (addChecked (startFlag R c a) (newEdges R c a))
          (M.run (addEdges (baseEdges c.hist a)) g).ret.2).ret.1⟩,
        (M.run (addChecked (startFlag R c a) (newEdges R c a))
          (M.run (addEdges (baseEdges c.hist a)) g).ret.2).ret.2) := by
  rw [stepProg, ReachImpl.run_bind, TimeM.ret_bind, ReachImpl.run_bind, TimeM.ret_bind]
  rfl

theorem startFlag_iff {c : LocalState κ ν} {a : Arrival κ ν} : startFlag R c a = true ↔
    c.ok = true ∧ selfRead c.hist a = false ∧ R.bad c.hist a = false := by
  simp [startFlag, and_assoc]

omit [DecidableEq κ] [DecidableEq ν] in
theorem mem_newEdges {c : LocalState κ ν} {a : Arrival κ ν} {e : TxnId × TxnId} :
    e ∈ newEdges R c a ↔ e ∈ R.edges c.hist a ∧ e ∉ c.added := by
  simp [newEdges]

omit [DecidableEq κ] [DecidableEq ν] in
theorem nodup_newEdges (R : EdgeRule κ ν) (c : LocalState κ ν) (a : Arrival κ ν) :
    (newEdges R c a).Nodup :=
  (List.nodup_dedup _).filter _

/-- The relation of the reachability structure after one step. -/
theorem rel_stepProg (hM : M.Correct) (c : LocalState κ ν) (g : M.State) (a : Arrival κ ν) :
    M.rel (M.run (stepProg R c a) g).ret.2 =
      M.rel g ⊔ FinRel.toRel (baseEdges c.hist a) ⊔ FinRel.toRel (newEdges R c a) := by
  rw [run_stepProg, rel_addChecked hM, rel_addEdges hM]

/-- The checker keeps the history of the arrivals. -/
theorem checkerOf_hist (R : EdgeRule κ ν) (M : ReachImpl TxnId) (l : List (Arrival κ ν)) :
    ((checkerOf R M).run l).1.hist = ofTrace l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat, ofTrace_concat, ← ih]
    exact congrArg (fun x => x.1.hist) (run_stepProg R M _ _ a)

/-! ### The invariant -/

/--
The invariant of the checker after the arrivals `l`. The flag is `true` if and only if the
saturation relation is acyclic. If the flag is `true`, the reachability structure represents a
relation with the same transitive closure as the saturation relation. The structure contains
each pair of the rule that the checker added.
-/
structure Invariant (I : Level) (M : ReachImpl TxnId) (l : List (Arrival κ ν))
    (s : LocalState κ ν × M.State) : Prop where
  /-- The checker keeps the history. -/
  hist : s.1.hist = ofTrace l
  /-- The flag tells if the saturation relation is acyclic. -/
  ok_iff : s.1.ok = true ↔ Acyclic ((ofTrace l).toAbs.saturation I)
  /-- The structure has the transitive closure of the saturation relation. -/
  closure : s.1.ok = true →
    TransGen (M.rel s.2) = TransGen ((ofTrace l).toAbs.saturation I)
  /-- The structure contains each added pair. -/
  added : ∀ e ∈ s.1.added, M.rel s.2 e.1 e.2

theorem saturation_ofTrace_nil :
    (ofTrace ([] : List (Arrival κ ν))).toAbs.saturation I = ⊥ := by
  funext u v
  refine propext ⟨fun h => ?_, fun h => h.elim⟩
  exact absurd (mem_of_saturation h).1 (notMem_empty u)

/-- The invariant is true before the first arrival. -/
theorem invariant_init (hM : M.Correct) (R : EdgeRule κ ν) :
    Invariant I M ([] : List (Arrival κ ν)) (checkerOf R M).init := by
  have hbot : (fun _ _ => False : TxnId → TxnId → Prop) = ⊥ := rfl
  have hac : Acyclic (⊥ : TxnId → TxnId → Prop) := by
    refine acyclic_iff.mpr fun a ha => ?_
    obtain ⟨_, h, -⟩ := TransGen.head'_iff.mp ha
    exact h
  refine ⟨rfl, ?_, fun _ => ?_, fun e he => absurd he List.not_mem_nil⟩
  · rw [saturation_ofTrace_nil]
    exact ⟨fun _ => hac, fun _ => rfl⟩
  · rw [saturation_ofTrace_nil]
    change TransGen (M.rel M.empty) = _
    rw [hM.rel_empty, hbot]

section Step

variable {l : List (Arrival κ ν)} {a : Arrival κ ν} {c : LocalState κ ν} {g : M.State}

/-- If the new saturation relation is acyclic, the old flag is `true` and the local tests find no
violation. -/
theorem Invariant.startFlag_of_acyclic (hI : I ≤ .cc) (hR : R.Adequate I)
    (hw : Admissible.prefixResolved (l ++ [a])) (hs : Invariant I M l (c, g))
    (h : Acyclic ((ofTrace (l ++ [a])).toAbs.saturation I)) : startFlag R c a = true := by
  have hhist : c.hist = ofTrace l := hs.hist
  rw [startFlag_iff, hhist]
  refine ⟨hs.ok_iff.mpr ?_, Bool.eq_false_iff.mpr fun hself => ?_,
    Bool.eq_false_iff.mpr fun hbad => hR.bad_sound l a hw hbad ((sat_iff_acyclic hI).mpr h)⟩
  · exact Acyclic.mono (saturation_ofTrace_mono (List.prefix_append _ _) hw.1) h
  · rw [selfRead_iff, ← ofTrace_concat] at hself
    exact Acyclic.irrefl' h (newId l a) (Or.inl (Or.inr hself))

/-- If the old flag is `true` and the new transaction does not read from itself, the relation with
the base edges is acyclic. -/
theorem Invariant.acyclic_base (hs : Invariant I M l (c, g)) (hc : c.ok = true)
    (hself : selfRead c.hist a = false) :
    Acyclic (M.rel g ⊔ FinRel.toRel (baseEdges c.hist a)) := by
  have hhist : c.hist = ofTrace l := hs.hist
  refine acyclic_sup_of_no_out (t := c.hist.nextId a.sid)
    ((acyclic_congr (hs.closure hc)).mpr (hs.ok_iff.mp hc)) (fun u v h => baseEdges_target h)
    (fun v h => ?_) (not_baseEdges_nextId hself)
  have h' : TransGen (M.rel g) _ _ := TransGen.single h
  rw [hs.closure hc, hhist] at h'
  obtain ⟨_, h'', -⟩ := TransGen.head'_iff.mp h'
  exact nextId_notMem _ _ (mem_of_saturation h'').1

/-- Let the old flag be `true`, and let the local test of the rule find no violation. Then the
relation with all new edges has the transitive closure of the new saturation relation. -/
theorem Invariant.closure_step (hI : I ≤ .cc) (hR : R.Adequate I)
    (hw : Admissible.prefixResolved (l ++ [a])) (hs : Invariant I M l (c, g)) (hc : c.ok = true)
    (hbad : R.bad c.hist a = false) :
    TransGen (M.rel g ⊔ FinRel.toRel (baseEdges c.hist a) ⊔ FinRel.toRel (newEdges R c a)) =
      TransGen ((ofTrace (l ++ [a])).toAbs.saturation I) := by
  have hhist : c.hist = ofTrace l := hs.hist
  obtain ⟨hd, hr⟩ := push_of_prefixResolved hw
  refine le_antisymm (TransGen.closed (sup_le (sup_le ?_ ?_) ?_)) (TransGen.closed ?_)
  · intro u v h
    have h' : TransGen (M.rel g) u v := TransGen.single h
    rw [hs.closure hc] at h'
    exact TransGen.mono (saturation_ofTrace_mono (List.prefix_append _ _) hw.1) _ _ h'
  · intro u v h
    rw [ofTrace_concat, ← hhist]
    exact TransGen.single (Or.inl (baseEdges_le_rel u v h))
  · intro u v h
    have he := (mem_newEdges.mp h).1
    rw [hhist] at he
    exact TransGen.single (hR.edges_sound l a hw _ he)
  · have hold : (ofTrace l).toAbs.saturation I ≤ TransGen (M.rel g ⊔
        FinRel.toRel (baseEdges c.hist a) ⊔ FinRel.toRel (newEdges R c a)) := by
      intro u v h
      have h' := TransGen.single h
      rw [← hs.closure hc] at h'
      exact TransGen.mono (le_sup_left.trans le_sup_left) _ _ h'
    have hrel : (ofTrace (l ++ [a])).toAbs.rel ≤ TransGen (M.rel g ⊔
        FinRel.toRel (baseEdges c.hist a) ⊔ FinRel.toRel (newEdges R c a)) := by
      rw [ofTrace_concat]
      refine (rel_le_transGen_base hd hr).trans
        (TransGen.closed (sup_le (le_sup_left.trans hold) fun u v h => ?_))
      exact TransGen.single (Or.inl (Or.inr (hhist ▸ h)))
    intro u v h
    rcases (saturation_concat_iff hI hw).mp h with h' | ⟨hv, h'⟩ | ⟨hv, h'⟩ | h'
    · exact hold u v h'
    · exact hv ▸ hrel _ _ (Or.inl h')
    · exact hv ▸ hrel _ _ (Or.inr h')
    · rw [hhist] at hbad
      refine TransGen.closed (sup_le hrel fun u v h => ?_) _ _ (hR.complete l a hw hbad u v h')
      by_cases hm : (u, v) ∈ c.added
      · exact TransGen.single (Or.inl (Or.inl (hs.added _ hm)))
      · exact TransGen.single (Or.inr (mem_newEdges.mpr ⟨hhist ▸ h, hm⟩))

/-- One step keeps the invariant on `prefixResolved` inputs. -/
theorem Invariant.step (hI : I ≤ .cc) (hM : M.Correct) (hR : R.Adequate I)
    (hw : Admissible.prefixResolved (l ++ [a])) (hs : Invariant I M l (c, g)) :
    Invariant I M (l ++ [a]) ((checkerOf R M).step (c, g) a) := by
  have hhist : c.hist = ofTrace l := hs.hist
  have hok : (M.run (stepProg R c a) g).ret.1.ok = true ↔
      Acyclic ((ofTrace (l ++ [a])).toAbs.saturation I) := by
    rw [run_stepProg]
    refine addChecked_iff_acyclic hM _ _ _ _ (hs.startFlag_of_acyclic hI hR hw) fun h => ?_
    obtain ⟨hc, hself, hbad⟩ := startFlag_iff.mp h
    rw [rel_addEdges hM]
    exact ⟨hs.acyclic_base hc hself, hs.closure_step hI hR hw hc hbad⟩
  refine ⟨?_, hok, fun h => ?_, fun e he => ?_⟩
  · change (M.run (stepProg R c a) g).ret.1.hist = _
    rw [run_stepProg, ofTrace_concat, hhist]
  · obtain ⟨hc, -, hbad⟩ := startFlag_iff.mp (hs.startFlag_of_acyclic hI hR hw (hok.mp h))
    change TransGen (M.rel (M.run (stepProg R c a) g).ret.2) = _
    rw [rel_stepProg hM]
    exact hs.closure_step hI hR hw hc hbad
  · change M.rel (M.run (stepProg R c a) g).ret.2 e.1 e.2
    change e ∈ (M.run (stepProg R c a) g).ret.1.added at he
    rw [run_stepProg] at he
    rw [rel_stepProg hM]
    rcases List.mem_append.mp he with he | he
    · exact Or.inr he
    · exact Or.inl (Or.inl (hs.added e he))

end Step

/-- The invariant is true after each `prefixResolved` input. -/
theorem invariant_run (hI : I ≤ .cc) (hM : M.Correct) (hR : R.Adequate I)
    {l : List (Arrival κ ν)} (hw : Admissible.prefixResolved l) :
    Invariant I M l ((checkerOf R M).run l) := by
  induction l using List.reverseRecOn with
  | nil => exact invariant_init hM R
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat]
    exact (ih (hw.of_prefix (List.prefix_append _ _))).step hI hM hR hw

/-! ### Correctness and independence -/

/-- **Correctness.** Let `I ≤ cc`, let the implementation `M` be correct, and let the rule `R` be
adequate for `I`. Then the checker monitors `I` on `prefixResolved` inputs. -/
theorem checkerOf_monitors (hI : I ≤ .cc) (hM : M.Correct) (hR : R.Adequate I) :
    (checkerOf R M).Monitors I Admissible.prefixResolved :=
  fun _ hw => (invariant_run hI hM hR hw).ok_iff.trans (sat_iff_acyclic hI).symm

/-- **Correctness** (`checkerOf_monitors`) on writer-first inputs, under the same hypotheses:
`I ≤ cc`, `M.Correct`, and `R.Adequate I`. -/
theorem checkerOf_monitors_of_writerFirst (hI : I ≤ .cc) (hM : M.Correct) (hR : R.Adequate I) :
    (checkerOf R M).Monitors I Admissible.writerFirst :=
  (checkerOf_monitors hI hM hR).mono fun _ hw => hw.prefixResolved

/-- Two correct implementations have the same local state and the same relation after each
input. -/
theorem checkerOf_run_eq {M₁ M₂ : ReachImpl TxnId} (h₁ : M₁.Correct) (h₂ : M₂.Correct)
    (R : EdgeRule κ ν) (l : List (Arrival κ ν)) :
    ((checkerOf R M₁).run l).1 = ((checkerOf R M₂).run l).1 ∧
      M₁.rel ((checkerOf R M₁).run l).2 = M₂.rel ((checkerOf R M₂).run l).2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, h₁.rel_empty.trans h₂.rel_empty.symm⟩
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat, OnlineChecker.run_concat]
    change (M₁.run (stepProg R _ a) _).ret.1 = (M₂.run (stepProg R _ a) _).ret.1 ∧
      M₁.rel (M₁.run (stepProg R _ a) _).ret.2 = _
    rw [ih.1]
    exact ReachImpl.run_eq h₁ h₂ _ _ _ ih.2

/-- **Independence of the data structure.** The verdicts of two correct implementations are
equal on each input. -/
theorem checkerOf_verdictAfter_eq {M₁ M₂ : ReachImpl TxnId} (h₁ : M₁.Correct)
    (h₂ : M₂.Correct) (R : EdgeRule κ ν) (l : List (Arrival κ ν)) :
    (checkerOf R M₁).verdictAfter l = (checkerOf R M₂).verdictAfter l :=
  congrArg LocalState.ok (checkerOf_run_eq h₁ h₂ R l).1

end Generic

/-! ### The incremental checker -/

/-- The inferred edges that the reader `t₃` gives, as a list. If `H.Support ids` is true, the list
contains exactly the pairs of `inferredBy I H t₃` (`mem_readerEdges`). -/
def readerEdges (I : Level) (H : AbsHistory TxnId κ) [DecidableRel H.so] (ids : List TxnId)
    (t₃ : TxnId) : List (TxnId × TxnId) :=
  (H.reads t₃).zipIdx.flatMap fun r =>
    (ids.filter fun t₂ => t₂ ≠ r.1.2 ∧ r.1.1 ∈ H.writeKeys t₂ ∧
      I.premiseFin H ids (fun _ _ => False) t₂ t₃ r.2).map fun t₂ => (t₂, r.1.2)

omit [DecidableEq ν] in
theorem mem_readerEdges {I : Level} {H : AbsHistory TxnId κ} [DecidableRel H.so]
    {ids : List TxnId} (hS : H.Support ids) {t₃ : TxnId} {e : TxnId × TxnId} :
    e ∈ readerEdges I H ids t₃ ↔ inferredBy I H t₃ e.1 e.2 := by
  obtain ⟨u, v⟩ := e
  simp only [readerEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, t₂, ⟨-, hne, hw, hp⟩, rfl, rfl⟩
    exact ⟨r.2, r.1.1, List.mem_zipIdx_iff_getElem?.mp hr, hne, hw,
      (Level.premiseFin_iff hS).mp hp⟩
  · rintro ⟨j, k, hr, hne, hw, hp⟩
    exact ⟨((k, v), j), List.mem_zipIdx_iff_getElem?.mpr hr, u,
      ⟨hS.writes hw, hne, hw, (Level.premiseFin_iff hS).mpr hp⟩, rfl, rfl⟩

/-- The inferred edges that one reader of a concrete history gives are decidable. -/
instance (H : History κ ν) (I : Level) (t₃ t₂ t₁ : TxnId) :
    Decidable (inferredBy I H.toAbs t₃ t₂ t₁) :=
  decidable_of_iff ((t₂, t₁) ∈ readerEdges I H.toAbs H.ids t₃) (mem_readerEdges (toAbs_support H))

/-- The rule that gives each inferred edge of the new transaction. Its local test is always
`false`. The rule is adequate for each level, but `checkerOf_monitors` needs `I ≤ cc`. -/
def fullRule (I : Level) : EdgeRule κ ν where
  edges H a := readerEdges I (H.add a).toAbs (H.add a).ids (H.nextId a.sid)
  bad _ _ := false

variable {I : Level} {M : ReachImpl TxnId}

theorem mem_fullRule_edges {H : History κ ν} {a : Arrival κ ν} {e : TxnId × TxnId} :
    e ∈ (fullRule I).edges H a ↔ inferredBy I (H.add a).toAbs (H.nextId a.sid) e.1 e.2 :=
  mem_readerEdges (toAbs_support _)

/-- The rule that gives each inferred edge is adequate. -/
theorem fullRule_adequate (I : Level) : (fullRule I : EdgeRule κ ν).Adequate I where
  edges_sound l a _ e he := by
    rw [ofTrace_concat]
    exact (mem_fullRule_edges.mp he).saturation
  bad_sound _ _ _ h := Bool.noConfusion h
  complete l a _ _ t₂ t₁ h := by
    rw [ofTrace_concat] at h
    exact TransGen.single (Or.inr (mem_fullRule_edges.mpr h))

/--
The incremental checker of the level `I` with the implementation `M` of the queries. For each
arrival it adds the session edge and the write-read edges. Then it adds each inferred edge that the
new transaction gives and that no earlier transaction gave at its arrival.

The definition accepts each level, each implementation, and each input. The theorem
`checker_monitors` gives correct verdicts under three hypotheses: `I ≤ cc`, `M.Correct`, and an
input that satisfies `prefixResolved`.

Two theorems give limits, for a correct implementation and for natural numbers as keys and values.
On writer-first inputs, the checker monitors `I` only if `I ≤ cc` (`checker_monitors_iff`). It does
not monitor a weak level on the set of all clean inputs (`checker_not_monitors_clean`). The second
theorem does not give the largest set of inputs with correct verdicts.

The local test `selfRead` has no effect on writer-first inputs, because it is always `false` there
(`selfRead_eq_false`).
-/
def checker (I : Level) (M : ReachImpl TxnId) : OnlineChecker κ ν := checkerOf (fullRule I) M

/--
**Correctness of the incremental checker.** For each level `I ≤ cc` and each correct
implementation `M` of the queries, the incremental checker monitors `I` on the inputs that
satisfy `prefixResolved`.
-/
theorem checker_monitors (hI : I ≤ .cc) (hM : M.Correct) :
    (checker I M : OnlineChecker κ ν).Monitors I Admissible.prefixResolved :=
  checkerOf_monitors hI hM (fullRule_adequate I)

/-- **Correctness of the incremental checker** (`checker_monitors`) on writer-first inputs, for
`I ≤ cc` and a correct implementation `M`. -/
theorem checker_monitors_of_writerFirst (hI : I ≤ .cc) (hM : M.Correct) :
    (checker I M : OnlineChecker κ ν).Monitors I Admissible.writerFirst :=
  checkerOf_monitors_of_writerFirst hI hM (fullRule_adequate I)

/--
**The online verdict is the offline verdict.** Let `I ≤ cc`, let `M` be correct, and let `p` be a
prefix of a `prefixResolved` input. After `p`, the incremental checker gives the verdict of the
reference checker on the history of `p`.
-/
theorem checker_verdictAfter_eq_saturation (hI : I ≤ .cc) (hM : M.Correct)
    {l p : List (Arrival κ ν)} (hw : Admissible.prefixResolved l) (hp : p <+: l) :
    (checker I M).verdictAfter p = Reference.saturation I (ofTrace p) :=
  (checker_monitors hI hM).verdictAfter_eq_of_decides (Reference.saturation_decides hI)
    (hw.of_prefix hp) trivial

/-- **The online verdict is the offline verdict** after each prefix of a writer-first input, for
`I ≤ cc` and a correct implementation `M`. -/
theorem checker_verdictAfter_eq_saturation_of_writerFirst (hI : I ≤ .cc) (hM : M.Correct)
    {l p : List (Arrival κ ν)} (hw : Admissible.writerFirst l) (hp : p <+: l) :
    (checker I M).verdictAfter p = Reference.saturation I (ofTrace p) :=
  checker_verdictAfter_eq_saturation hI hM hw.prefixResolved hp

/-- **Independence of the data structure.** The verdicts of the incremental checker with two
correct implementations are equal on each input. -/
theorem checker_verdictAfter_eq {M₁ M₂ : ReachImpl TxnId} (h₁ : M₁.Correct) (h₂ : M₂.Correct)
    (I : Level) (l : List (Arrival κ ν)) :
    (checker I M₁).verdictAfter l = (checker I M₂).verdictAfter l :=
  checkerOf_verdictAfter_eq h₁ h₂ (fullRule I) l

end IsolationMonitoring.Incremental
