module

public import IsolationMonitoring.Monitoring.GoodArrival
public import IsolationMonitoring.Monitoring.Staleness.Checker

/-!
# The invariant of the checker for inputs with a staleness bound

This file connects a state of the checker with the history that the checker got. It proves that the
edges that the checker adds are sufficient. The file `Step.lean` proves that one step keeps the
connection.

## Main definitions

* `Staleness.IsAnchor H e`: the meaning of an anchor in the history `H`.
* `Staleness.Inv I H σ`: the invariant. It connects the history `H` with the data of the state `σ`.

## Main statements

In the statements about `Staleness.Inv`, the invariant holds, and the level is RC, RA, or CC. The
list `rs` contains the external reads of the new transaction with their writers.

* `Staleness.exists_anchor`: let a writer of a key be `u` or an ancestor of `u`. Then `u` has an
  anchor for the key that is the same transaction or a later transaction of the same session.
* `Staleness.Inv.sources_sound`: each candidate in `sources` writes the key and satisfies the
  premise of the level.
* `Staleness.Inv.sources_complete`: let the writers in `rs` be live. Let a transaction write the key
  and satisfy the premise of the level. Then it is a candidate, or a later transaction of its
  session is a candidate.
* `Staleness.Inv.mem_newEdges`: the members of `newEdges`. This statement does not need the
  invariant.
* `Staleness.Inv.sources_kept`: each candidate in `sources` is a kept transaction. This statement
  does not need the invariant.
* `Staleness.Inv.transGen_newEdges`: let the writers in `rs` be live. Then the edges in `newEdges`
  and the edges in `NewEdge` give the same transitive closure with the old saturated relation.
* `Staleness.Inv.newEdges_kept`: let the writers in `rs` be live. Then each edge in `newEdges` joins
  two members of a set. The set contains the kept transactions and the new transaction.

## Edges from forgotten transactions

Let the invariant hold, let the level be RC, RA, or CC, and let the writers in `rs` be live. Let
`NewEdge` contain an edge from `a` to `b`, and let `a` be forgotten. Then a kept transaction `c` of
the session of `a` replaces `a`. Two cases are possible.

* The transaction `c` is not `b`. Then the checker adds the edge from `c` to `b`. The session order
  gives the edge from `a` to `c`.
* The transaction `c` is `b`. Then the checker adds no edge, because the edge from `a` to `b` is
  already in the session order.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

open History Relation

variable {κ ν : Type} [DecidableEq κ]

/-! ### The functions of the checker -/

theorem mem_of_mem_trimAux {d : ℕ} {seen : List κ} {L : List (Version κ ν)} {e : Version κ ν}
    (h : e ∈ trimAux d seen L) : e ∈ L := by
  induction L generalizing seen with
  | nil => exact h
  | cons x L ih =>
    unfold trimAux at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_mem_trim {d : ℕ} {L : List (Version κ ν)} {e : Version κ ν} (h : e ∈ trim d L) :
    e ∈ L := mem_of_mem_trimAux h

theorem mem_newVersions {T : Txn κ ν} {t : TxnId} {e : Version κ ν} :
    e ∈ newVersions T t ↔ T.lastWrite e.key = some e.val ∧ e.writer = t := by
  simp only [newVersions, List.mem_filterMap, List.mem_dedup, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, -, v, hv, rfl⟩
    exact ⟨hv, rfl⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨e.key, Txn.writes_of_lastWrite hv, e.val, hv, rfl⟩

omit [DecidableEq κ] in
theorem mem_candidates {T : Txn κ ν} {A : List (Anchor κ)} {P : List TxnId} {t : TxnId}
    {e : Anchor κ} : e ∈ candidates T A P t ↔ e.node = t ∧
      ((e.writer = t ∧ e.key ∈ T.writeKeys) ∨ ∃ p ∈ P, (⟨p, e.key, e.writer⟩ : Anchor κ) ∈ A) := by
  obtain ⟨u, x, a⟩ := e
  simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Anchor.mk.injEq]
  constructor
  · rintro (⟨x, hx, rfl, rfl, rfl⟩ | ⟨⟨p, x, a⟩, ⟨h, hp⟩, rfl, rfl, rfl⟩)
    · exact ⟨rfl, Or.inl ⟨rfl, hx⟩⟩
    · exact ⟨rfl, Or.inr ⟨p, hp, h⟩⟩
  · rintro ⟨rfl, ⟨rfl, hx⟩ | ⟨p, hp, h⟩⟩
    · exact Or.inl ⟨x, hx, rfl, rfl, rfl⟩
    · exact Or.inr ⟨⟨p, x, a⟩, ⟨h, hp⟩, rfl, rfl, rfl⟩

theorem mem_newAnchors {C : List (Anchor κ)} {e : Anchor κ} : e ∈ newAnchors C ↔ e ∈ C ∧
    ∀ e' ∈ C, e'.key = e.key → e'.writer.sid = e.writer.sid → e'.writer.idx ≤ e.writer.idx := by
  simp [newAnchors]

variable [DecidableEq ν] {H : History κ ν} {σ : State κ ν} {s : ℕ} {T : Txn κ ν}
  {a b u t₂ : TxnId} {k : κ} {I : Level} {d j : ℕ} {e : Anchor κ} {rs : List (κ × TxnId)}

/-! ### Anchors -/

/--
The meaning of an anchor. The transaction `e.writer` writes `e.key`, and it is `e.node` or an
ancestor of `e.node`. No later transaction of its session has these two properties.
-/
def IsAnchor (H : History κ ν) (e : Anchor κ) : Prop :=
  H.toAbs.Writes e.writer e.key ∧ ReflTransGen H.toAbs.rel e.writer e.node ∧
    ∀ a, a.sid = e.writer.sid → H.toAbs.Writes a e.key → ReflTransGen H.toAbs.rel a e.node →
      a.idx ≤ e.writer.idx

/-- Let a writer of key `k` be `u` or an ancestor of `u`. Then `u` has an anchor for `k` that is
this writer or a later transaction of its session. -/
theorem exists_anchor (hw : H.toAbs.Writes a k) (ha : ReflTransGen H.toAbs.rel a u) :
    ∃ c, IsAnchor H ⟨u, k, c⟩ ∧ c.sid = a.sid ∧ a.idx ≤ c.idx := by
  obtain ⟨n, hn⟩ : ∃ n, (H.session a.sid).length - a.idx ≤ n := ⟨_, Nat.le_refl _⟩
  induction n generalizing a with
  | zero =>
    have := mem_def.mp (mem_of_toAbs_writes hw)
    omega
  | succ n ih =>
    by_cases hmax : ∀ c, c.sid = a.sid → H.toAbs.Writes c k → ReflTransGen H.toAbs.rel c u →
        c.idx ≤ a.idx
    · exact ⟨a, ⟨hw, ha, hmax⟩, rfl, Nat.le_refl _⟩
    · push Not at hmax
      obtain ⟨c, hc, hcw, hcu, hlt⟩ := hmax
      obtain ⟨c', hc', hs, hle⟩ := ih hcw hcu (by rw [hc]; omega)
      exact ⟨c', hc', hs.trans hc, by omega⟩

/-- If the relation `so ∪ wr` is acyclic, each writer of a key is its own anchor for the key. -/
theorem isAnchor_self (hac : Acyclic H.toAbs.rel) (hw : H.toAbs.Writes a k) :
    IsAnchor H ⟨a, k, a⟩ :=
  ⟨hw, ReflTransGen.refl, fun _ hs _ h => idx_le_of_reflTransGen hac hs (mem_of_toAbs_writes hw) h⟩

/-! ### The invariant -/

/--
The connection between the history `H` and the state `σ`. The data `lasts`, `anchors`, `reach`, and
`violation` are exact. For the list `versions`, the invariant says only that each member is a
version of `H`. The theorem `versions_run` shows which versions the state contains.
-/
structure Inv (I : Level) (H : History κ ν) (σ : State κ ν) : Prop where
  /-- Each external read of `H` has a writer in `H`. -/
  resolved : H.ReadsResolved
  /-- The relation `so ∪ wr` is acyclic. -/
  acyclic : Acyclic H.toAbs.rel
  /-- Each version of the state is a version of the history. -/
  versions : ∀ e ∈ σ.versions, e.writer ∈ H ∧ (H.txn e.writer).lastWrite e.key = some e.val
  /-- `σ.lasts` contains the last transaction of each session. -/
  lasts : ∀ u, u ∈ σ.lasts ↔ u ∈ H ∧ u.idx + 1 = (H.session u.sid).length
  /-- `σ.anchors` contains the anchors of the live transactions. -/
  anchors : ∀ e, e ∈ σ.anchors ↔ e.node ∈ σ.live ∧ IsAnchor H e
  /-- `σ.reach` is the closure of the saturated relation on the kept transactions. -/
  reach : σ.reach.toRel = Relation.restrict (TransGen (H.toAbs.saturation I)) {u | u ∈ σ.kept}
  /-- The flag `violation` shows a cycle of the saturated relation. -/
  violation : σ.violation = false ↔ Acyclic (H.toAbs.saturation I)

omit [DecidableEq κ] [DecidableEq ν] in
theorem mem_prev : u ∈ σ.prev s ↔ u ∈ σ.lasts ∧ u.sid = s := by simp [State.prev]

namespace Inv

variable (inv : Inv I H σ)
include inv

theorem live_mem (h : u ∈ σ.live) : u ∈ H := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (inv.versions e he).1
  · exact ((inv.lasts u).mp h).1

theorem kept_mem (h : u ∈ σ.kept) : u ∈ H := by
  rcases List.mem_append.mp h with h | h
  · exact inv.live_mem h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact mem_of_toAbs_writes ((inv.anchors e).mp he).2.1

/-- Let the invariant hold, and let `a` be a transaction of `H`. Then the state contains the last
transaction of the session of `a`. This last transaction is `a`, or it is after `a` in the session
order. -/
theorem exists_last (h : a ∈ H) : ∃ u ∈ σ.prev a.sid, a = u ∨ H.so a u := by
  have hlt := mem_def.mp h
  refine ⟨⟨a.sid, (H.session a.sid).length - 1⟩, mem_prev.mpr ⟨(inv.lasts _).mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · change (H.session a.sid).length - 1 < (H.session a.sid).length
    omega
  · change (H.session a.sid).length - 1 + 1 = (H.session a.sid).length
    omega
  · by_cases hi : a.idx = (H.session a.sid).length - 1
    · exact Or.inl (by rw [← hi])
    · refine Or.inr ⟨rfl, ?_, ?_⟩
      · change a.idx < (H.session a.sid).length - 1
        omega
      · change (H.session a.sid).length - 1 < (H.session a.sid).length
        omega

/-- If the invariant holds, the checker finds the correct identifier of the new transaction. -/
theorem newId_eq (s : ℕ) : newId s (σ.prev s) = H.nextId s := by
  cases hp : σ.prev s with
  | nil =>
    by_cases h0 : (H.session s).length = 0
    · simp [newId, nextId, h0]
    · obtain ⟨u, hu, -⟩ := inv.exists_last (a := ⟨s, 0⟩) (Nat.pos_of_ne_zero h0)
      change u ∈ σ.prev s at hu
      rw [hp] at hu
      exact absurd hu List.not_mem_nil
  | cons u l =>
    obtain ⟨hu, hs⟩ := mem_prev.mp (hp ▸ List.mem_cons_self : u ∈ σ.prev s)
    have h := ((inv.lasts u).mp hu).2
    rw [hs] at h
    simp [newId, nextId, h]

/-- Let the invariant hold. The last transaction of session `s` and the writers in `rs` are parents
of the new transaction. -/
theorem parent_of_mem (h : u ∈ σ.prev s ++ rs.map Prod.snd) : Parent H s rs u := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨hu, hs⟩ := mem_prev.mp h
    exact Or.inl ⟨((inv.lasts u).mp hu).1, hs⟩
  · exact Or.inr h

/-- Let the invariant hold, and let `a` be a parent of the new transaction. Then `a` is a writer in
`rs`, or it is the last transaction of session `s`, or it is before this last transaction. -/
theorem exists_parent (h : Parent H s rs a) :
    ∃ p ∈ σ.prev s ++ rs.map Prod.snd, a = p ∨ H.so a p := by
  rcases h with ⟨h, rfl⟩ | h
  · obtain ⟨u, hu, hau⟩ := inv.exists_last h
    exact ⟨u, List.mem_append_left _ hu, hau⟩
  · exact ⟨a, List.mem_append_right _ h, Or.inl rfl⟩

omit [DecidableEq κ] [DecidableEq ν] inv in
/-- Let the writers in `rs` be live. Then each of these writers and each member of `σ.prev s` is
live. A parent of the new transaction is not always live. -/
theorem live_of_mem_prev_append (hlive : ∀ w ∈ rs.map Prod.snd, w ∈ σ.live)
    (h : u ∈ σ.prev s ++ rs.map Prod.snd) : u ∈ σ.live := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_right _ (mem_prev.mp h).1
  · exact hlive u h

/-! ### The new edges -/

/-- Let the invariant hold, and let the level be RC, RA, or CC. Then each candidate in `sources`
writes the key and satisfies the premise of the level. -/
theorem sources_sound (hI : I ≤ .cc) (h : t₂ ∈ sources I σ.anchors (σ.prev s) rs j k) :
    H.toAbs.Writes t₂ k ∧ NewPremise I H s rs t₂ j := by
  cases I with
  | rc =>
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp h
    refine ⟨((inv.anchors _).mp (of_decide_eq_true h₂)).2.1, ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_take] at hi
    split at hi
    · rename_i hij
      exact ⟨i, hij, by rw [hi]; rfl⟩
    · exact absurd hi (by simp)
  | ra =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h₁, h₂⟩ := List.mem_filter.mp h
      exact ⟨((inv.anchors _).mp (of_decide_eq_true h₂)).2.1, Or.inr h₁⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨heA, hp⟩ := List.mem_filter.mp he
      obtain ⟨hn, rfl, hs⟩ := of_decide_eq_true hp
      have hw := ((inv.anchors e).mp heA).2.1
      exact ⟨hw, Or.inl ⟨mem_of_toAbs_writes hw, hs.trans (mem_prev.mp hn).2⟩⟩
  | cc =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨heA, hp⟩ := List.mem_filter.mp he
    obtain ⟨hn, rfl⟩ := of_decide_eq_true hp
    have hA := ((inv.anchors e).mp heA).2
    exact ⟨hA.1, e.node, inv.parent_of_mem hn, hA.2.1⟩
  | _ => exact absurd hI (by decide)

/--
Let the invariant hold, let the level be RC, RA, or CC, and let the writers in `rs` be live. Let a
writer of the key satisfy the premise of the level. Then it is a candidate in `sources`, or a later
transaction of its session is a candidate.
-/
theorem sources_complete (hI : I ≤ .cc) (hlive : ∀ w ∈ rs.map Prod.snd, w ∈ σ.live)
    (hw : H.toAbs.Writes t₂ k) (hp : NewPremise I H s rs t₂ j) :
    ∃ c ∈ sources I σ.anchors (σ.prev s) rs j k, t₂ = c ∨ H.so t₂ c := by
  have hself : t₂ ∈ rs.map Prod.snd → (⟨t₂, k, t₂⟩ : Anchor κ) ∈ σ.anchors := fun h =>
    (inv.anchors _).mpr ⟨hlive t₂ h, isAnchor_self inv.acyclic hw⟩
  -- an anchor of a live transaction replaces the source
  have hanchor : ∀ p, p ∈ σ.live → ReflTransGen H.toAbs.rel t₂ p →
      ∃ c, (⟨p, k, c⟩ : Anchor κ) ∈ σ.anchors ∧ c.sid = t₂.sid ∧ (t₂ = c ∨ H.so t₂ c) := by
    intro p hpl htp
    obtain ⟨c, hc, hs, hle⟩ := exists_anchor hw htp
    refine ⟨c, (inv.anchors _).mpr ⟨hpl, hc⟩, hs, ?_⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr ⟨hs.symm, hlt, mem_of_toAbs_writes hc.1⟩
    · exact Or.inl (congrArg₂ TxnId.mk hs.symm heq)
  cases I with
  | rc =>
    obtain ⟨i, hij, hi⟩ := hp
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
    refine ⟨x.2, List.mem_filter.mpr ⟨List.mem_map_of_mem ?_, decide_eq_true (hself ?_)⟩,
      Or.inl rfl⟩
    · refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
      simp [hij, hx]
    · exact List.mem_map_of_mem (List.mem_of_getElem? hx)
  | ra =>
    rcases hp with ⟨hm, hs⟩ | hm
    · obtain ⟨u, hu, htu⟩ := inv.exists_last hm
      rw [hs] at hu
      have hul : u ∈ σ.live := List.mem_append_right _ (mem_prev.mp hu).1
      have hr : ReflTransGen H.toAbs.rel t₂ u := by
        rcases htu with rfl | h
        · exact ReflTransGen.refl
        · exact ReflTransGen.single (Or.inl h)
      obtain ⟨c, hc, hcs, htc⟩ := hanchor u hul hr
      refine ⟨c, List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr
        ⟨hc, decide_eq_true ⟨hu, rfl, ?_⟩⟩, rfl⟩), htc⟩
      exact hcs.trans (hs.trans (mem_prev.mp hu).2.symm)
    · exact ⟨t₂, List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true (hself hm)⟩),
        Or.inl rfl⟩
  | cc =>
    obtain ⟨p, hp, htp⟩ := hp
    obtain ⟨p', hp', hpp⟩ := inv.exists_parent hp
    have hr : ReflTransGen H.toAbs.rel t₂ p' := by
      rcases hpp with rfl | h
      · exact htp
      · exact htp.tail (Or.inl h)
    obtain ⟨c, hc, -, htc⟩ := hanchor p' (live_of_mem_prev_append hlive hp') hr
    exact ⟨c, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hc, decide_eq_true ⟨hp', rfl⟩⟩, rfl⟩, htc⟩
  | _ => exact absurd hI (by decide)

omit inv in
theorem mem_newEdges {A : List (Anchor κ)} {prev : List TxnId} {t : TxnId} :
    (a, b) ∈ newEdges I A prev rs t ↔ (a ∈ prev ++ rs.map Prod.snd ∧ b = t) ∨
      ∃ j k, rs[j]? = some (k, b) ∧ a ≠ b ∧ a ∈ sources I A prev rs j k := by
  simp only [newEdges, List.mem_append (s := List.map _ _), List.mem_flatMap,
    List.mem_map (b := (a, b)), List.mem_filter, Prod.mk.injEq, decide_not, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro (⟨p, hp, rfl, rfl⟩ | ⟨⟨⟨k, w⟩, j⟩, hr, c, ⟨hc, hne⟩, rfl, rfl⟩)
    · exact Or.inl ⟨hp, rfl⟩
    · exact Or.inr ⟨j, k, List.mem_zipIdx_iff_getElem?.mp hr, hne, hc⟩
  · rintro (⟨hp, rfl⟩ | ⟨j, k, hr, hne, hc⟩)
    · exact Or.inl ⟨a, hp, rfl, rfl⟩
    · exact Or.inr ⟨((k, b), j), List.mem_zipIdx_iff_getElem?.mpr hr, a, ⟨hc, hne⟩, rfl, rfl⟩

/--
**Forgotten sources.** Let the invariant hold, let the level be RC, RA, or CC, and let the writers
in `rs` be live. With the old saturated relation, the edges in `newEdges` give the same transitive
closure as all edges in `NewEdge`. The two sets of edges can be different.
-/
theorem transGen_newEdges (hI : I ≤ .cc) (hlive : ∀ w ∈ rs.map Prod.snd, w ∈ σ.live) :
    TransGen (H.toAbs.saturation I ⊔ NewEdge I H s rs) =
      TransGen (H.toAbs.saturation I ⊔
        FinRel.toRel (newEdges I σ.anchors (σ.prev s) rs (H.nextId s))) := by
  have hle : FinRel.toRel (newEdges I σ.anchors (σ.prev s) rs (H.nextId s)) ≤
      NewEdge I H s rs := by
    intro a b hab
    rcases mem_newEdges.mp hab with ⟨hp, rfl⟩ | ⟨j, k, hr, hne, hc⟩
    · exact Or.inl ⟨inv.parent_of_mem hp, rfl⟩
    · obtain ⟨hw, hp⟩ := inv.sources_sound hI hc
      exact Or.inr ⟨j, k, hr, hne, hw, hp⟩
  funext a b
  refine propext ⟨fun h => TransGen.closed (fun a b hab => ?_) _ _ h,
    fun h => TransGen.mono (sup_le_sup_left hle _) _ _ h⟩
  have hE : ∀ x y, (x, y) ∈ newEdges I σ.anchors (σ.prev s) rs (H.nextId s) →
      (H.toAbs.saturation I ⊔
        FinRel.toRel (newEdges I σ.anchors (σ.prev s) rs (H.nextId s))) x y := fun _ _ h => Or.inr h
  rcases hab with hab | ⟨hp, rfl⟩ | ⟨j, k, hr, hne, hw, hp⟩
  · exact TransGen.single (Or.inl hab)
  · obtain ⟨p, hp', hap⟩ := inv.exists_parent hp
    have hlast := hE p (H.nextId s) (mem_newEdges.mpr (Or.inl ⟨hp', rfl⟩))
    rcases hap with rfl | hap
    · exact TransGen.single hlast
    · exact TransGen.head (Or.inl (Or.inl (Or.inl hap))) (TransGen.single hlast)
  · obtain ⟨c, hc, hac⟩ := inv.sources_complete hI hlive hw hp
    by_cases hcb : c = b
    · subst hcb
      rcases hac with hac | hac
      · exact absurd hac hne
      · exact TransGen.single (Or.inl (Or.inl (Or.inl hac)))
    · have hlast := hE c b (mem_newEdges.mpr (Or.inr ⟨j, k, hr, hcb, hc⟩))
      rcases hac with rfl | hac
      · exact TransGen.single hlast
      · exact TransGen.head (Or.inl (Or.inl (Or.inl hac))) (TransGen.single hlast)

omit [DecidableEq κ] [DecidableEq ν] inv in
theorem writer_mem_kept {e : Anchor κ} (h : e ∈ σ.anchors) : e.writer ∈ σ.kept :=
  List.mem_append_right _ (List.mem_map_of_mem h)

omit [DecidableEq ν] inv in
theorem sources_kept (h : t₂ ∈ sources I σ.anchors (σ.prev s) rs j k) : t₂ ∈ σ.kept := by
  have hgen : ∀ q : Anchor κ → Bool, t₂ ∈ (σ.anchors.filter q).map Anchor.writer →
      t₂ ∈ σ.kept := by
    intro q h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact writer_mem_kept (List.mem_filter.mp he).1
  have hself : ∀ L : List TxnId, t₂ ∈ (L.filter fun w => (⟨w, k, w⟩ : Anchor κ) ∈ σ.anchors) →
      t₂ ∈ σ.kept := fun L h =>
    writer_mem_kept (e := ⟨t₂, k, t₂⟩) (of_decide_eq_true (List.mem_filter.mp h).2)
  cases I with
  | rc => exact hself _ h
  | ra => exact (List.mem_append.mp h).elim (hself _) (hgen _)
  | _ => exact hgen _ h

omit [DecidableEq ν] inv in
/-- If the writers in `rs` are live, each member of an edge in `newEdges` is a kept transaction or
the new transaction. -/
theorem newEdges_kept {t : TxnId} (hlive : ∀ w ∈ rs.map Prod.snd, w ∈ σ.live)
    (h : (a, b) ∈ newEdges I σ.anchors (σ.prev s) rs t) :
    (a ∈ σ.kept ∨ a = t) ∧ (b ∈ σ.kept ∨ b = t) := by
  rcases mem_newEdges.mp h with ⟨hp, rfl⟩ | ⟨j, k, hr, -, hc⟩
  · exact ⟨Or.inl (List.mem_append_left _ (live_of_mem_prev_append hlive hp)), Or.inr rfl⟩
  · exact ⟨Or.inl (sources_kept hc), Or.inl (List.mem_append_left _
      (hlive b (List.mem_map.mpr ⟨_, List.mem_of_getElem? hr, rfl⟩)))⟩

end Inv

end IsolationMonitoring.Staleness
