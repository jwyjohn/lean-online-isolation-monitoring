module

public import IsolationMonitoring.Foundations.ListOrder
public import IsolationMonitoring.Monitoring.Optimal.NoLateWriter
public import IsolationMonitoring.Monitoring.Staleness.Basic

/-!
# Inputs without a blind overwrite

This file defines an assumption about the input of an online checker for Snapshot Isolation and
Serializability with more than one key. A transaction that writes a key reads the key first,
unless it is the first writer of the key. In the absence of a blind overwrite and a fork,
the writers of each key form a chain. This file defines graphs for SI and SER.
`SI/GraphForm.lean` proves the SI criterion.

## Main definitions

* `AbsHistory.Child H k t₁ t₂`: the transaction `t₂` reads key `k` from `t₁` and writes `k`.
* `AbsHistory.NoFork H`: no transaction has two children for one key.
* `AbsHistory.anti H t₃ t₂`: an anti-dependency. The transaction `t₃` reads a key from a
  transaction `t₁`, and `t₂ ≠ t₃` is a child of `t₁` for this key.
* `AbsHistory.siGraph`: the relation `so ∪ wr`, and `so ∪ wr` followed by one anti-dependency.
* `AbsHistory.serGraph`: the relation `so ∪ wr` and the anti-dependencies.
* `Admissible.noBlindOverwrite`: the input is writer-first. Each arrival that writes a key has an
  external read of the key, except if no earlier arrival writes the key.
* `Admissible.resolvedUpdate`: the same condition for the inputs without a late writer. The
  external read of the key has a writer among the earlier arrivals.
* `Admissible.updateStale d` combines `noBlindOverwrite` with arrival staleness `d`.
  The theorems `Admissible.updateStale_zero_iff` and `Admissible.updateStale_one_iff`
  describe this promise at depths zero and one.

## Main statements

* `AbsHistory.graph_prefix` preserves the absence of forks and SI cycles in a subhistory.
* `AbsHistory.siGraph_le_transGen_serGraph`, `AbsHistory.acyclic_siGraph_of_serGraph`: a cycle of
  the first graph gives a cycle of the second graph.
* `AbsHistory.noFork_of_acyclic_serGraph`: if the second graph is acyclic, the history has no
  fork.
* `AbsHistory.NoFork.total`: without a fork, each two transactions that a common transaction
  reaches through children are in one chain.
* `Admissible.noBlindOverwrite.resolvedUpdate`: the first set of inputs is a subset of the
  second set.
* `Admissible.noBlindOverwrite.of_prefix`, `Admissible.resolvedUpdate.of_prefix`: a prefix of an
  input of one of the two sets is in the same set.
* `Admissible.noBlindOverwrite_concat_iff`, `Admissible.resolvedUpdate_concat_iff`: the
  conditions for one more arrival.
* `Admissible.resolvedUpdate.exists_root`: for each key, some identifier reaches all its
  writers in zero or more child steps.
* `Admissible.resolvedUpdate.chain`, `Admissible.noBlindOverwrite.chain`: without a fork, the
  writers of a key are one chain of children.
* `Optimal.LowerBound.append_first`, `Optimal.LowerBound.append_update` and
  `Optimal.LowerBound.append_readers` give conditions for a first write, an update or a list
  of readers to preserve `Admissible.noBlindOverwrite`.

The file also contains `Decidable` instances for the two sets of inputs.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

/-! ### Children, forks and anti-dependencies -/

namespace AbsHistory

variable {τ κ : Type*} {H H₁ H₂ : AbsHistory τ κ} {k : κ} {t₁ t₂ t₂' t₃ : τ}

/-- `t₂` is a child of `t₁` for the key `k`: `t₂` reads `k` from `t₁` and writes `k`. -/
def Child (H : AbsHistory τ κ) (k : κ) (t₁ t₂ : τ) : Prop := H.wrK k t₁ t₂ ∧ H.Writes t₂ k

/-- No two transactions are children of the same transaction for the same key. -/
def NoFork (H : AbsHistory τ κ) : Prop :=
  ∀ k t₁ t₂ t₂', H.Child k t₁ t₂ → H.Child k t₁ t₂' → t₂ = t₂'

/-- An anti-dependency: `t₃` reads a key from `t₁`, and `t₂ ≠ t₃` is a child of `t₁` for this
key. -/
def anti (H : AbsHistory τ κ) (t₃ t₂ : τ) : Prop :=
  ∃ k t₁, H.wrK k t₁ t₃ ∧ H.Child k t₁ t₂ ∧ t₂ ≠ t₃

/-- The graph for Snapshot Isolation: `so ∪ wr`, and `so ∪ wr` followed by one
anti-dependency. -/
def siGraph (H : AbsHistory τ κ) : τ → τ → Prop := H.rel ⊔ Relation.Comp H.rel H.anti

/-- The graph for Serializability: `so ∪ wr` and the anti-dependencies. -/
def serGraph (H : AbsHistory τ κ) : τ → τ → Prop := H.rel ⊔ H.anti

theorem Child.wrK (h : H.Child k t₁ t₂) : H.wrK k t₁ t₂ := h.1

theorem Child.writes (h : H.Child k t₁ t₂) : H.Writes t₂ k := h.2

theorem Child.wr (h : H.Child k t₁ t₂) : H.wr t₁ t₂ := h.1.wr

/-- A child of a transaction is a successor of the transaction in `so ∪ wr`. -/
theorem Child.rel (h : H.Child k t₁ t₂) : H.rel t₁ t₂ := Or.inr h.wr

/-- Each child edge of a sub-history is a child edge of the larger history. -/
theorem Child.mono (h : H₁ ≤ H₂) (hc : H₁.Child k t₁ t₂) : H₂.Child k t₁ t₂ :=
  ⟨(h.2.2 t₂).subset hc.1, hc.2.mono h⟩

/-- A chain of children is a path of `so ∪ wr`. -/
theorem transGen_child_le_rel : TransGen (H.Child k) ≤ TransGen H.rel :=
  TransGen.mono fun _ _ h => h.rel

/-- A chain of children is a path of `so ∪ wr`. -/
theorem reflTransGen_child_le_rel : ReflTransGen (H.Child k) ≤ ReflTransGen H.rel :=
  ReflTransGen.mono fun _ _ h => h.rel

theorem rel_le_siGraph : H.rel ≤ H.siGraph := le_sup_left

theorem rel_le_serGraph : H.rel ≤ H.serGraph := le_sup_left

theorem anti_le_serGraph : H.anti ≤ H.serGraph := le_sup_right

/-- The two graph conditions for Snapshot Isolation restrict to a subhistory. -/
theorem graph_prefix (h : H₁ ≤ H₂) (hs : H₂.NoFork ∧ Acyclic H₂.siGraph) :
    H₁.NoFork ∧ Acyclic H₁.siGraph := by
  refine ⟨fun k w u v hu hv => hs.1 k w u v (hu.mono h) (hv.mono h),
    Acyclic.mono ?_ hs.2⟩
  rintro u v (he | ⟨r, he, k, w, hr, hc, hv⟩)
  · exact .inl (AbsHistory.rel_mono h _ _ he)
  · exact .inr ⟨r, AbsHistory.rel_mono h _ _ he, k, w, (h.2.2 r).subset hr, hc.mono h, hv⟩

/-- An edge of the graph for Snapshot Isolation is a path of the graph for Serializability. -/
theorem siGraph_le_transGen_serGraph : H.siGraph ≤ TransGen H.serGraph := by
  rintro a b (h | ⟨c, h₁, h₂⟩)
  · exact TransGen.single (Or.inl h)
  · exact TransGen.tail (TransGen.single (Or.inl h₁)) (Or.inr h₂)

/-- If the graph for Serializability is acyclic, the graph for Snapshot Isolation is acyclic. -/
theorem acyclic_siGraph_of_serGraph (h : Acyclic H.serGraph) : Acyclic H.siGraph :=
  Acyclic.mono siGraph_le_transGen_serGraph (Acyclic.transGen h)

/-- If the graph for Serializability is acyclic, the history has no fork. Two different children
of one transaction have an anti-dependency in each direction. -/
theorem noFork_of_acyclic_serGraph (h : Acyclic H.serGraph) : H.NoFork := by
  intro k t₁ t₂ t₂' h₂ h₂'
  by_contra hne
  exact h.irrefl t₂ (TransGen.tail (TransGen.single (Or.inr ⟨k, t₁, h₂.1, h₂', Ne.symm hne⟩))
    (Or.inr ⟨k, t₁, h₂'.1, h₂, hne⟩))

/-- Without a fork, a transaction has at most one child for a key. -/
theorem NoFork.rightUnique (h : H.NoFork) (k : κ) : Relator.RightUnique (H.Child k) :=
  fun _ _ _ h₁ h₂ => h k _ _ _ h₁ h₂

/-- Without a fork, each two transactions that a common transaction reaches through children are
in one chain. -/
theorem NoFork.total (h : H.NoFork) {r : τ} (h₂ : ReflTransGen (H.Child k) r t₂)
    (h₂' : ReflTransGen (H.Child k) r t₂') :
    ReflTransGen (H.Child k) t₂ t₂' ∨ ReflTransGen (H.Child k) t₂' t₂ :=
  ReflTransGen.total_of_right_unique (h.rightUnique k) h₂ h₂'

end AbsHistory

/-! ### The two sets of inputs -/

namespace Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l l₁ l₂ : List (Arrival κ ν)}
  {a : Arrival κ ν}

/--
The inputs without a blind overwrite. The input is writer-first. An arrival that writes a key has
an external read of the key, except if no earlier arrival writes the key.
-/
def noBlindOverwrite (l : List (Arrival κ ν)) : Prop :=
  writerFirst l ∧ ∀ (p : List (Arrival κ ν)) (a : Arrival κ ν), p ++ [a] <+: l →
    ∀ k ∈ a.txn.writeKeys, k ∈ a.txn.extReads.map Prod.fst ∨ ∀ b ∈ p, ¬ b.txn.Writes k

/--
The inputs without a late writer and without a blind overwrite. An arrival that writes a key has
an external read of the key whose writer is an earlier arrival, except if no earlier arrival
writes the key. An external read can return a value that no transaction of the input writes.
-/
def resolvedUpdate (l : List (Arrival κ ν)) : Prop :=
  noLateWriter l ∧ ∀ (p : List (Arrival κ ν)) (a : Arrival κ ν), p ++ [a] <+: l →
    ∀ k ∈ a.txn.writeKeys,
      (∃ v, (k, v) ∈ a.txn.extReads ∧ ((ofTrace p).writer? k v).isSome) ∨
        ∀ b ∈ p, ¬ b.txn.Writes k

theorem noBlindOverwrite.writerFirst (h : noBlindOverwrite l) : writerFirst l := h.1

theorem noBlindOverwrite.noLateWriter (h : noBlindOverwrite l) : noLateWriter l :=
  h.1.noLateWriter

theorem resolvedUpdate.noLateWriter (h : resolvedUpdate l) : noLateWriter l := h.1

/-- An input without a blind overwrite is in the larger set `resolvedUpdate`. -/
theorem noBlindOverwrite.resolvedUpdate (h : noBlindOverwrite l) : resolvedUpdate l := by
  refine ⟨h.noLateWriter, fun p a hp k hk => (h.2 p a hp k hk).imp_left fun hr => ?_⟩
  obtain ⟨⟨k', v⟩, hv, rfl⟩ := List.mem_map.mp hr
  exact ⟨v, hv, h.1.2.2 p a hp (k', v) hv⟩

/-- An input of the set `resolvedUpdate` in which each external read has a writer has no blind
overwrite. -/
theorem resolvedUpdate.noBlindOverwrite (h : resolvedUpdate l) (hr : (ofTrace l).ReadsResolved) :
    noBlindOverwrite l :=
  ⟨h.1.writerFirst hr, fun p a hp k hk => (h.2 p a hp k hk).imp_left fun ⟨v, hv, _⟩ =>
    List.mem_map.mpr ⟨(k, v), hv, rfl⟩⟩

/-- A prefix of an input without a blind overwrite has no blind overwrite. -/
theorem noBlindOverwrite.of_prefix (h : noBlindOverwrite l₂) (hp : l₁ <+: l₂) :
    noBlindOverwrite l₁ :=
  ⟨h.1.of_prefix hp, fun p a hp' => h.2 p a (hp'.trans hp)⟩

/-- A prefix of an input of the set `resolvedUpdate` is in the set. -/
theorem resolvedUpdate.of_prefix (h : resolvedUpdate l₂) (hp : l₁ <+: l₂) : resolvedUpdate l₁ :=
  ⟨h.1.of_prefix hp, fun p a hp' => h.2 p a (hp'.trans hp)⟩

/-- The empty input has no blind overwrite. -/
theorem noBlindOverwrite_nil : noBlindOverwrite ([] : List (Arrival κ ν)) :=
  ⟨writerFirst_nil, fun p a hp => by simp at hp⟩

/-- The empty input is in the set `resolvedUpdate`. -/
theorem resolvedUpdate_nil : resolvedUpdate ([] : List (Arrival κ ν)) :=
  noBlindOverwrite_nil.resolvedUpdate

/--
One more arrival `a` keeps an input without a blind overwrite if and only if two conditions hold.
The new input is writer-first. For each key that `a` writes, `a` has an external read of the key,
or no earlier arrival writes the key.
-/
theorem noBlindOverwrite_concat_iff :
    noBlindOverwrite (l ++ [a]) ↔ noBlindOverwrite l ∧ writerFirst (l ++ [a]) ∧
      ∀ k ∈ a.txn.writeKeys, k ∈ a.txn.extReads.map Prod.fst ∨ ∀ b ∈ l, ¬ b.txn.Writes k := by
  constructor
  · intro h
    exact ⟨h.of_prefix (List.prefix_append _ _), h.1, h.2 l a (List.prefix_refl _)⟩
  · rintro ⟨h, hw, hk⟩
    refine ⟨hw, fun p b hp => ?_⟩
    rcases List.prefix_concat_iff.mp hp with e | hp
    · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      obtain rfl : b = a := List.singleton_inj.mp e'
      exact hk
    · exact h.2 p b hp

/--
One more arrival `a` keeps an input of the set `resolvedUpdate` if and only if two conditions
hold. The new input has no late writer. For each key that `a` writes, `a` has an external read of
the key with a writer in the old input, or no earlier arrival writes the key.
-/
theorem resolvedUpdate_concat_iff :
    resolvedUpdate (l ++ [a]) ↔ resolvedUpdate l ∧ noLateWriter (l ++ [a]) ∧
      ∀ k ∈ a.txn.writeKeys,
        (∃ v, (k, v) ∈ a.txn.extReads ∧ ((ofTrace l).writer? k v).isSome) ∨
          ∀ b ∈ l, ¬ b.txn.Writes k := by
  constructor
  · intro h
    exact ⟨h.of_prefix (List.prefix_append _ _), h.1, h.2 l a (List.prefix_refl _)⟩
  · rintro ⟨h, hw, hk⟩
    refine ⟨hw, fun p b hp => ?_⟩
    rcases List.prefix_concat_iff.mp hp with e | hp
    · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      obtain rfl : b = a := List.singleton_inj.mp e'
      exact hk
    · exact h.2 p b hp

/-- `noBlindOverwrite l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival κ ν)) : Decidable (noBlindOverwrite l) :=
  decidable_of_iff (writerFirst l ∧ ∀ q ∈ l.inits, ∀ a ∈ q.getLast?, ∀ k ∈ a.txn.writeKeys,
    k ∈ a.txn.extReads.map Prod.fst ∨ ∀ b ∈ q.dropLast, ¬ b.txn.Writes k)
    (and_congr_right fun _ => (List.forall_prefix_concat_iff
      (P := fun (p : List (Arrival κ ν)) (a : Arrival κ ν) => ∀ k ∈ a.txn.writeKeys,
        k ∈ a.txn.extReads.map Prod.fst ∨ ∀ b ∈ p, ¬ b.txn.Writes k)).symm)

/-- `resolvedUpdate l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival κ ν)) : Decidable (resolvedUpdate l) :=
  decidable_of_iff (noLateWriter l ∧ ∀ q ∈ l.inits, ∀ a ∈ q.getLast?, ∀ k ∈ a.txn.writeKeys,
    (∃ kv ∈ a.txn.extReads, kv.1 = k ∧ ((ofTrace q.dropLast).writer? kv.1 kv.2).isSome) ∨
      ∀ b ∈ q.dropLast, ¬ b.txn.Writes k) (by
    refine and_congr_right fun _ => Iff.trans ?_ (List.forall_prefix_concat_iff
      (P := fun (p : List (Arrival κ ν)) (a : Arrival κ ν) => ∀ k ∈ a.txn.writeKeys,
        (∃ v, (k, v) ∈ a.txn.extReads ∧ ((ofTrace p).writer? k v).isSome) ∨
          ∀ b ∈ p, ¬ b.txn.Writes k)).symm
    refine forall₂_congr fun q _ => forall₂_congr fun a _ => forall₂_congr fun k _ =>
      or_congr_left ⟨?_, ?_⟩
    · rintro ⟨⟨k', v⟩, hv, rfl, hw⟩
      exact ⟨v, hv, hw⟩
    · rintro ⟨v, hv, hw⟩
      exact ⟨(k, v), hv, rfl, hw⟩)

/-! ### The chain of the writers of a key -/

/--
For each key, some identifier reaches all its writers in zero or more child steps.
The proof takes the first writer if one exists. Otherwise, any identifier suffices.
-/
theorem resolvedUpdate.exists_root (h : resolvedUpdate l) (k : κ) :
    ∃ r, ∀ t, (ofTrace l).toAbs.Writes t k →
      ReflTransGen ((ofTrace l).toAbs.Child k) r t := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨0, 0⟩, fun t ht => absurd (mem_of_toAbs_writes ht) (notMem_empty t)⟩
  | append_singleton l a ih =>
    obtain ⟨r, hr⟩ := ih (h.of_prefix (List.prefix_append l [a]))
    have hd : (ofTrace (l ++ [a])).Differentiated := h.1.differentiated
    have hle : ofTrace l ≤ ofTrace (l ++ [a]) := ofTrace_le_of_prefix (List.prefix_append l [a])
    have hmono : ReflTransGen ((ofTrace l).toAbs.Child k) ≤
        ReflTransGen ((ofTrace (l ++ [a])).toAbs.Child k) :=
      ReflTransGen.mono fun _ _ hc => hc.mono (toAbs_mono hle hd)
    have hnew : (ofTrace (l ++ [a])).txn ((ofTrace l).nextId a.sid) = a.txn :=
      txn_ofTrace_split l [] a
    -- A writer of the key in the new history is an old writer or the new transaction.
    have hcases : ∀ t, (ofTrace (l ++ [a])).toAbs.Writes t k →
        (ofTrace l).toAbs.Writes t k ∨ t = (ofTrace l).nextId a.sid ∧ a.txn.Writes k := by
      intro t ht
      have htm : t ∈ (ofTrace l).push a.sid a.txn := by
        have := mem_of_toAbs_writes ht
        rwa [ofTrace_concat] at this
      rcases mem_push.mp htm with hold | rfl
      · refine Or.inl ?_
        rw [toAbs_writes_iff] at ht ⊢
        rwa [← txn_of_le hle hold]
      · refine Or.inr ⟨rfl, ?_⟩
        rw [toAbs_writes_iff, hnew] at ht
        exact ht
    by_cases hak : a.txn.Writes k
    · rcases h.2 l a (List.prefix_refl _) k hak with ⟨v, hv, hw⟩ | hnone
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw
        refine ⟨r, fun t ht => ?_⟩
        rcases hcases t ht with hold | ⟨rfl, -⟩
        · exact hmono _ _ (hr t hold)
        · have hwk : (ofTrace l).toAbs.Writes w k :=
            toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (lastWrite_of_writer? hw))
          refine ReflTransGen.tail (hmono _ _ (hr w hwk)) ⟨?_, ht⟩
          exact mem_toAbs_reads.mpr ⟨v, by rw [hnew]; exact hv, writer?_of_le hle hd hw⟩
      · refine ⟨(ofTrace l).nextId a.sid, fun t ht => ?_⟩
        rcases hcases t ht with hold | ⟨rfl, -⟩
        · obtain ⟨b, hb, -, hbt⟩ := exists_arrival_of_mem_ofTrace (mem_of_toAbs_writes hold)
          rw [toAbs_writes_iff, hbt] at hold
          exact absurd hold (hnone b hb)
        · exact ReflTransGen.refl
    · refine ⟨r, fun t ht => ?_⟩
      rcases hcases t ht with hold | ⟨-, hw⟩
      · exact hmono _ _ (hr t hold)
      · exact absurd hw hak

/-- **The chain of the writers of a key.** Without a fork, each two writers of a key are in one
chain of children. -/
theorem resolvedUpdate.chain (h : resolvedUpdate l) (hf : (ofTrace l).toAbs.NoFork) {k : κ}
    {t₂ t₂' : TxnId} (h₂ : (ofTrace l).toAbs.Writes t₂ k)
    (h₂' : (ofTrace l).toAbs.Writes t₂' k) :
    ReflTransGen ((ofTrace l).toAbs.Child k) t₂ t₂' ∨
      ReflTransGen ((ofTrace l).toAbs.Child k) t₂' t₂ := by
  obtain ⟨r, hr⟩ := h.exists_root k
  exact hf.total (hr t₂ h₂) (hr t₂' h₂')

/-- For each key, some identifier reaches all its writers in zero or more child steps. -/
theorem noBlindOverwrite.exists_root (h : noBlindOverwrite l) (k : κ) :
    ∃ r, ∀ t, (ofTrace l).toAbs.Writes t k →
      ReflTransGen ((ofTrace l).toAbs.Child k) r t :=
  h.resolvedUpdate.exists_root k

/-- **The chain of the writers of a key.** Without a fork, each two writers of a key are in one
chain of children. -/
theorem noBlindOverwrite.chain (h : noBlindOverwrite l) (hf : (ofTrace l).toAbs.NoFork) {k : κ}
    {t₂ t₂' : TxnId} (h₂ : (ofTrace l).toAbs.Writes t₂ k)
    (h₂' : (ofTrace l).toAbs.Writes t₂' k) :
    ReflTransGen ((ofTrace l).toAbs.Child k) t₂ t₂' ∨
      ReflTransGen ((ofTrace l).toAbs.Child k) t₂' t₂ :=
  h.resolvedUpdate.chain hf h₂ h₂'

/-- Inputs without a blind overwrite and with arrival staleness `d`. -/
def updateStale (d : ℕ) (l : List (Arrival κ ν)) : Prop :=
  noBlindOverwrite l ∧ Staleness.Fresh d l

instance (d : ℕ) (l : List (Arrival κ ν)) : Decidable (updateStale d l) :=
  decidable_of_iff (noBlindOverwrite l ∧ ∀ q ∈ l.inits, ∀ a ∈ q.getLast?,
    ∀ kv ∈ a.txn.extReads, kv.2 ∈ (Staleness.versions q.dropLast kv.1).take d)
    (and_congr_right fun _ => (List.forall_prefix_concat_iff
      (P := fun (p : List (Arrival κ ν)) (a : Arrival κ ν) =>
        ∀ kv ∈ a.txn.extReads, kv.2 ∈ (Staleness.versions p kv.1).take d)).symm)

/-- The two conditions hold at each prefix. -/
theorem updateStale.of_prefix {d : ℕ} {l p : List (Arrival κ ν)}
    (h : updateStale d l) (hp : p <+: l) : updateStale d p :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

end Admissible

namespace Admissible

open History Staleness Admissible OnlineChecker

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}

private theorem disjoint_writes (h : updateStale 0 l) :
    l.Pairwise fun a b => ∀ k, a.txn.Writes k → ¬ b.txn.Writes k := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l a ih =>
    refine List.pairwise_append.mpr ⟨ih (h.of_prefix (List.prefix_append _ _)),
      List.pairwise_singleton _ _, ?_⟩
    intro b hb c hc k hw ht
    obtain rfl := List.mem_singleton.mp hc
    rcases h.1.2 l c (List.prefix_refl _) k ht with hr | hn
    · simp [h.2.no_external c (by simp)] at hr
    · exact hn b hb hw

/-- At depth zero, the transactions must be internally consistent and have no
external reads. No two arrivals can write the same key. These conditions suffice. -/
theorem updateStale_zero_iff :
    updateStale 0 l ↔ (∀ a ∈ l, a.txn.IntConsistent ∧ a.txn.extReads = []) ∧
      l.Pairwise fun a b => ∀ k, a.txn.Writes k → ¬ b.txn.Writes k := by
  constructor
  · intro h
    exact ⟨fun a ha => ⟨intConsistent_ofTrace_iff.mp h.1.writerFirst.2.1 a ha,
      h.2.no_external a ha⟩, disjoint_writes h⟩
  · rintro ⟨ha, hp⟩
    have hd : (ofTrace l).Differentiated :=
      differentiated_ofTrace_iff.mpr (hp.imp fun h k _ hx hy =>
        h k (Txn.writes_of_lastWrite hx) (Txn.writes_of_lastWrite hy))
    refine ⟨⟨writerFirst_of_extReads_eq_nil hd ha, ?_⟩,
      fresh_of_extReads_eq_nil fun a h => (ha a h).2⟩
    intro p a he k hk
    exact Or.inr fun b hb hw =>
      (List.pairwise_append.mp (hp.sublist he.sublist)).2.2 b hb a List.mem_cons_self k hw hk

/-- At depth one, an input is admissible exactly when it satisfies `noBlindOverwrite`
and each external read returns the latest version of its key before its arrival. -/
theorem updateStale_one_iff :
    updateStale 1 l ↔ noBlindOverwrite l ∧
      ∀ p a, p ++ [a] <+: l → ∀ kv ∈ a.txn.extReads,
        (versions p kv.1).head? = some kv.2 := by
  simp only [updateStale, Fresh, List.take_one, Option.mem_toList]

end Admissible

namespace SI.Front

/-- Alias of `IsolationMonitoring.Admissible.updateStale_zero_iff`. -/
alias updateStale_zero_iff := IsolationMonitoring.Admissible.updateStale_zero_iff

/-- Alias of `IsolationMonitoring.Admissible.updateStale_one_iff`. -/
alias updateStale_one_iff := IsolationMonitoring.Admissible.updateStale_one_iff

end SI.Front

namespace Optimal.LowerBound

open History

variable {k v : ℕ} {l w : List (Arrival ℕ ℕ)}

/-- A new key permits its first write in any session. -/
theorem append_first {sid : ℕ} (h : Admissible.noBlindOverwrite l)
    (hn : ∀ b ∈ l, ¬ b.txn.Writes k) :
    Admissible.noBlindOverwrite (l ++ [⟨sid, ⟨[.write k v]⟩⟩]) := by
  rw [Admissible.noBlindOverwrite_concat_iff, Admissible.writerFirst_concat_iff,
    differentiated_ofTrace_concat_iff]
  refine ⟨h, ⟨h.1, ⟨h.1.1, ?_⟩, rfl, fun _ hv => absurd hv List.not_mem_nil⟩, ?_⟩
  · intro b hb x y hw hw'
    have he : x ∈ [k] := Txn.writes_of_lastWrite hw'
    exact hn b hb (List.mem_singleton.mp he ▸ Txn.writes_of_lastWrite hw)
  · intro x hx
    obtain rfl : x = k := List.mem_singleton.mp hx
    exact Or.inr hn

/-- An update can read a known value and write a new value in any session. -/
theorem append_update {sid u : ℕ} (h : Admissible.noBlindOverwrite l)
    (hr : ((ofTrace l).writer? k u).isSome) (hn : ¬ ((ofTrace l).writer? k v).isSome) :
    Admissible.noBlindOverwrite (l ++ [⟨sid, ⟨[.read k u, .write k v]⟩⟩]) := by
  rw [Admissible.noBlindOverwrite_concat_iff, Admissible.writerFirst_concat_iff,
    differentiated_ofTrace_concat_iff]
  refine ⟨h, ⟨h.1, ⟨h.1.1, ?_⟩, rfl, ?_⟩, fun _ hx => Or.inl hx⟩
  · intro b hb x y hw hw'
    simp only [Txn.lastWrite, Txn.bufAux, Function.update_apply] at hw'
    split at hw'
    · subst x
      cases hw'
      exact hn (writer?_ofTrace_isSome_iff.mpr ⟨b, hb, hw⟩)
    · contradiction
  · intro kv hkv
    obtain rfl : kv = (k, u) := List.mem_singleton.mp hkv
    exact hr

/-- Read-only transactions preserve the promise when each external read has an earlier writer. -/
theorem append_readers (h : Admissible.noBlindOverwrite l)
    (hr : ∀ a ∈ w, a.txn.writeKeys = [] ∧ a.txn.IntConsistent ∧
      ∀ kv ∈ a.txn.extReads, ((ofTrace l).writer? kv.1 kv.2).isSome) :
    Admissible.noBlindOverwrite (l ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    obtain ⟨hw, hc, ha⟩ := hr a (by simp)
    have hp := ih fun b hb => hr b (List.mem_append_left _ hb)
    have hn : ∀ k, ¬ a.txn.Writes k := by simp [Txn.Writes, hw]
    rw [← List.append_assoc, Admissible.noBlindOverwrite_concat_iff,
      Admissible.writerFirst_concat_iff]
    refine ⟨hp, ⟨hp.1, differentiated_concat_of_not_writes hp.1.1 hn, hc, ?_⟩,
      fun k hk => absurd hk (hn k)⟩
    intro kv hkv
    obtain ⟨b, hb, hv⟩ := writer?_ofTrace_isSome_iff.mp (ha kv hkv)
    exact writer?_ofTrace_isSome_iff.mpr ⟨b, List.mem_append_left _ hb, hv⟩

end Optimal.LowerBound

end IsolationMonitoring
