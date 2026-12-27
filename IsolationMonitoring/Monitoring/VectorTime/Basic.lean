module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Complexity.Params
public import IsolationMonitoring.Monitoring.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Tactic.Ring

/-!
# Explicit vector times and their entry changes

For Read Committed, Read Atomic, and Causal Consistency, a history satisfies the level if and only
if the saturated relation (`AbsHistory.saturation`) is acyclic. A vector time of a transaction is
one representation of reachability in this relation. It has one entry for each session. The entry is
the number of transactions of the session that reach the transaction.

This file defines the vector time. It also counts the entry changes that each arrival causes. The
file `Monitoring/VectorTime/Family.lean` contains a family of inputs with many entry changes.

## The meaning of the count

The count is about one type of checker only. This checker has a table with the vector time of each
transaction, and it keeps the table current after each arrival. A checker of a different type does
not always need this data. For example, a checker can stop after the first violation.

At each arrival, a checker of this type writes each entry that the arrival changes. Thus it makes
at least `totalChanges I l` writes to the table on the input `l`. One entry can change at many
arrivals, and `totalChanges` counts each of these changes. The set `allChangedEntries I l` contains
each such entry one time. The two counts exclude the vector time of the new transaction. They do
not apply to a different representation of reachability.

## Main definitions

* `vtime r H t s`: the number of transactions of session `s` of the history `H` that reach `t` by
  one or more steps of the relation `r`.
* `satTime I H t s`: the vector time for the saturated relation of level `I`.
* `changedEntries I l a`: the pairs `(t, s)` of an old transaction `t` and a session `s` whose
  entry changes when the transaction `a` arrives after the arrivals `l`.
* `changes I l a`: the number of these pairs.
* `totalChanges I l`: the sum of `changes` for all arrivals of `l`.
* `allChangedEntries I l`: the different entries that change at one or more arrivals of `l`.
* `satEdges`, `vtimeFin`, `changesFin`, `totalChangesFin`: the executable versions.

## Main statements

* `transGen_iff_lt_vtime`: let `r` contain the session order. The transaction `(s, i)` of `H`
  reaches `t` if and only if `i < vtime r H t s`.
* `totalChanges_nil`, `totalChanges_concat`: the total for the empty input and for one more
  arrival.
* `ncard_allChangedEntries_le`: the number of different entries that change is at most the total
  number of entry changes.
* `changes_le`, `totalChanges_le`: the upper bounds for all inputs.
* `changes_le_of_writerFirst`: a smaller upper bound for writer-first inputs and the weak levels.
* `satTime_le_of_prefix`: if the history of the longer input is differentiated, no entry decreases
  when the input grows. Then each change is an increase.
* `satTime_lt_of_not_differentiated`: an entry can decrease if the history of the longer input is
  not differentiated.
* `vtime_toRel`, `changesFin_eq`, `totalChangesFin_eq`: the executable versions are correct.

## General lemmas

The first section contains the lemmas that do not speak about vector times.

* Natural numbers and lists: `mem_iff_lt_ncard`, `mem_flatten_pushAt`.
* Identifiers, sizes, and keys: `length_ids`, `finite_mem`, `card_ids_product`,
  `numSessions_ofTrace_le_concat`, `numSessions_ofTrace_le_append`, `mem_allKeys_ofTrace`.
* The saturated relation: `saturation_mono`, `saturation_mono_history`, `so_le_saturation`,
  `satEdges`, `toRel_satEdges`.
* The last arrival of a writer-first input: `not_rel_nextId`, `not_transGen_nextId`.
-/

@[expose] public section

namespace IsolationMonitoring.VectorTime

open Relation History

/-! ### General lemmas

The lemmas of this section do not speak about vector times or about the family. -/

section General

/-! #### Natural numbers and lists -/

/-- Let `S` be a finite set of natural numbers that is closed downward. Then `S` contains `i` if and
only if `i` is less than the number of elements of `S`. -/
theorem mem_iff_lt_ncard {S : Set ℕ} (hS : S.Finite) (hlow : ∀ i ∈ S, ∀ j < i, j ∈ S) {i : ℕ} :
    i ∈ S ↔ i < S.ncard := by
  have h : IsLowerSet S := by
    intro j k hj hk
    exact hj.lt_or_eq.elim (fun hlt => hlow _ hk _ hlt) (fun e => e.symm ▸ hk)
  obtain rfl | ⟨n, rfl⟩ := h.eq_univ_or_Iio
  · exact absurd hS Set.infinite_univ
  · rw [Set.ncard_Iio_nat, Set.mem_Iio]

/-- The elements of the lists after `pushAt`. -/
theorem mem_flatten_pushAt {α : Type} {L : List (List α)} {s : ℕ} {a x : α} :
    x ∈ (pushAt L s a).flatten ↔ x ∈ L.flatten ∨ x = a := by
  induction s generalizing L with
  | zero => cases L <;> simp [pushAt, or_comm, or_left_comm]
  | succ s ih => cases L <;> simp [pushAt, ih, or_assoc]

/-! #### Identifiers, sizes, and keys -/

section Sizes

variable {κ ν : Type}

/-- The list of the identifiers has one element for each transaction. -/
theorem length_ids (H : History κ ν) : H.ids.length = H.numTxns := by
  have h : ∀ L : List (List (Txn κ ν)),
      ((List.range L.length).map fun s => (L.getD s []).length) = L.map List.length := by
    intro L
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.length_map, List.length_range] at h₁
    simp [h₁]
  simp only [ids, List.length_flatMap, List.length_map, List.length_range, numTxns, session, h]

/-- The transactions of a history are a finite set. -/
theorem finite_mem (H : History κ ν) : {u | u ∈ H}.Finite :=
  (List.finite_toSet H.ids).subset fun _ hu => mem_ids.mpr hu

/-- A table with a row for each transaction of `l` and `k` columns has `l.length * k` entries. -/
theorem card_ids_product (l : List (Arrival κ ν)) (k : ℕ) :
    ((ofTrace l).ids.toFinset ×ˢ Finset.range k).card = l.length * k := by
  rw [Finset.card_product, List.toFinset_card_of_nodup (nodup_ids _), length_ids, numTxns_ofTrace,
    Finset.card_range]

/-- One more arrival does not decrease the number of sessions. -/
theorem numSessions_ofTrace_le_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    (ofTrace l).numSessions ≤ (ofTrace (l ++ [a])).numSessions := by
  rw [ofTrace_concat, add, numSessions_push]
  exact Nat.le_max_left _ _

/-- A prefix of the input does not have more sessions than the input. -/
theorem numSessions_ofTrace_le_append (l l' : List (Arrival κ ν)) :
    (ofTrace l).numSessions ≤ (ofTrace (l ++ l')).numSessions := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' a ih =>
    rw [← List.append_assoc]
    exact ih.trans (numSessions_ofTrace_le_concat _ _)

/-- A key occurs in the history if and only if it occurs in an arrival. -/
theorem mem_allKeys_ofTrace {l : List (Arrival κ ν)} {k : κ} :
    k ∈ (ofTrace l).allKeys ↔ ∃ a ∈ l, k ∈ a.txn.ops.map Op.key := by
  have h : ∀ T, T ∈ (ofTrace l).sessions.flatten ↔ ∃ a ∈ l, T = a.txn := by
    intro T
    induction l using List.reverseRecOn with
    | nil => simp [ofTrace, EmptyCollection.emptyCollection, empty]
    | append_singleton l a ih =>
      rw [ofTrace_concat, add, push, mem_flatten_pushAt, ih]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  have e : (ofTrace l).allKeys =
      (ofTrace l).sessions.flatten.flatMap fun T => T.ops.map Op.key := by
    rw [List.flatten_eq_flatMap, List.flatMap_assoc]
    rfl
  simp [e, h]

end Sizes

/-! #### The saturated relation -/

/-- Let `I ≤ J` and `J ≤ .cc`. The saturated relation of `J` contains the saturated relation
of `I`. -/
theorem saturation_mono {τ κ : Type*} {H : AbsHistory τ κ} {I J : Level} (h : I ≤ J)
    (hJ : J ≤ .cc) : H.saturation I ≤ H.saturation J := by
  refine sup_le_sup (le_refl _) ?_
  rintro t₂ t₁ ⟨t₃, j, k, hr, hne, hw, hp⟩
  refine ⟨t₃, j, k, hr, hne, hw, ?_⟩
  have : IsTrans τ fun _ _ => True := ⟨fun _ _ _ _ _ => trivial⟩
  exact Level.premise_static hJ _ (fun _ _ => True) _ _ _ _
    (Level.premise_mono (fun _ _ _ => trivial) h
      (Level.premise_static (_root_.le_trans h hJ) _ _ _ _ _ _ hp))

/-- The saturated relation of a history contains the saturated relation of each sub-history. -/
theorem saturation_mono_history {τ κ : Type*} {H₁ H₂ : AbsHistory τ κ} (h : H₁ ≤ H₂) (I : Level) :
    H₁.saturation I ≤ H₂.saturation I := by
  refine sup_le_sup (AbsHistory.rel_mono h) ?_
  rintro t₂ t₁ ⟨t₃, j, k, hr, hne, hw, hp⟩
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp (h.2.2 t₃)
  exact ⟨t₃, f j, k, by rw [← hf j]; exact hr, hne, hw.mono h,
    Level.premise_mono_history h f hf hp⟩

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level} {l : List (Arrival κ ν)}
  {a : Arrival κ ν}

/-- The saturated relation contains the session order. -/
theorem so_le_saturation (H : History κ ν) (I : Level) : H.so ≤ H.toAbs.saturation I :=
  fun _ _ h => Or.inl (Or.inl h)

/-- The edges of the saturated relation as a list. -/
def satEdges (I : Level) (H : History κ ν) : FinRel TxnId :=
  H.toAbs.edges H.ids ++ H.toAbs.inferredEdges H.ids I

/-- The edge list gives the saturated relation. -/
theorem toRel_satEdges (I : Level) (H : History κ ν) :
    (satEdges I H).toRel = H.toAbs.saturation I := by
  rw [satEdges, FinRel.toRel_append, AbsHistory.toRel_edges (toAbs_support H),
    AbsHistory.toRel_inferredEdges (toAbs_support H)]
  rfl

/-! #### The last arrival of a writer-first input -/

/-- In a writer-first input, no edge of `so ∪ wr` starts at the last transaction. -/
theorem not_rel_nextId (h : Admissible.writerFirst (l ++ [a])) (u : TxnId) :
    ¬ (ofTrace (l ++ [a])).toAbs.rel ((ofTrace l).nextId a.sid) u := by
  have hle : ofTrace l ≤ ofTrace (l ++ [a]) := ofTrace_le_of_prefix (List.prefix_append _ _)
  have hmem : ∀ u ∈ ofTrace (l ++ [a]), u ∈ ofTrace l ∨ u = (ofTrace l).nextId a.sid := by
    intro u hu
    rw [ofTrace_concat] at hu
    exact mem_push.mp hu
  rintro (⟨hs, hi, hu⟩ | hwr)
  · rcases hmem u hu with hu | rfl
    · have h₁ : u.idx < ((ofTrace l).session u.sid).length := hu
      rw [← hs] at h₁
      exact Nat.lt_asymm hi h₁
    · exact Nat.lt_irrefl _ hi
  · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hwr
    obtain ⟨v, hv, hw⟩ := mem_toAbs_reads.mp hk
    have hold : ((ofTrace l).writer? k v).isSome := by
      rcases hmem u (mem_of_mem_reads hk) with hu | rfl
      · rw [txn_of_le hle hu] at hv
        exact (Admissible.writerFirst_concat_iff.mp h).1.readsResolved u (mem_ids.mpr hu) _ hv
      · have e : (ofTrace (l ++ [a])).txn ((ofTrace l).nextId a.sid) = a.txn :=
          txn_ofTrace_split l [] a
        rw [e] at hv
        exact (Admissible.writerFirst_concat_iff.mp h).2.2.2 _ hv
    obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hold
    have e := (writer?_of_le hle h.differentiated hw').symm.trans hw
    rw [Option.some.injEq] at e
    exact nextId_notMem _ _ (e ▸ mem_of_writer? hw')

/-- In a writer-first input, the last transaction reaches no transaction in the saturated relation
of a weak level. -/
theorem not_transGen_nextId (hI : I ≤ .cc) (h : Admissible.writerFirst (l ++ [a])) (u : TxnId) :
    ¬ TransGen ((ofTrace (l ++ [a])).toAbs.saturation I) ((ofTrace l).nextId a.sid) u := by
  intro hu
  obtain ⟨w, hw, -⟩ := TransGen.head'_iff.mp hu
  rcases saturation_mono hI (le_refl _) _ _ hw with hw | ⟨t₃, j, k, -, -, -, hp⟩
  · exact not_rel_nextId h w hw
  · obtain ⟨w', hw', -⟩ := TransGen.head'_iff.mp hp
    exact not_rel_nextId h w' hw'

end General

/-! ### The vector time -/

section VTime

variable {κ ν : Type} {r r' : TxnId → TxnId → Prop} {H H' : History κ ν} {t : TxnId} {s i : ℕ}

/--
The entry for session `s` in the vector time of the transaction `t`. It is the number of
transactions of session `s` that reach `t` by one or more steps of the relation `r`. Only the
transactions of the history `H` count.
-/
noncomputable def vtime (r : TxnId → TxnId → Prop) (H : History κ ν) (t : TxnId) (s : ℕ) : ℕ :=
  {u | u ∈ H ∧ u.sid = s ∧ TransGen r u t}.ncard

/-- The entry is the number of positions of session `s` whose transaction reaches `t`. -/
theorem vtime_eq_ncard_idx :
    vtime r H t s = {i : ℕ | ⟨s, i⟩ ∈ H ∧ TransGen r ⟨s, i⟩ t}.ncard := by
  have hinj : Function.Injective (TxnId.mk s) := fun i j h => by injection h
  rw [← Set.ncard_image_of_injective _ hinj, vtime]
  congr 1
  ext ⟨s', i⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, TxnId.mk.injEq]
  constructor
  · rintro ⟨h₁, rfl, h₂⟩
    exact ⟨i, ⟨h₁, h₂⟩, rfl, rfl⟩
  · rintro ⟨i', ⟨h₁, h₂⟩, rfl, rfl⟩
    exact ⟨h₁, rfl, h₂⟩

/--
**The meaning of the vector time.** Let `r` contain the session order. Let `n` be the entry for
session `s` in the vector time of `t`. Then `i < n` if and only if the history contains the
transaction `(s, i)` and this transaction reaches `t`.
-/
theorem mem_and_transGen_iff_lt_vtime (hso : H.so ≤ r) :
    ((⟨s, i⟩ : TxnId) ∈ H ∧ TransGen r ⟨s, i⟩ t) ↔ i < vtime r H t s := by
  rw [vtime_eq_ncard_idx]
  refine mem_iff_lt_ncard (S := {i : ℕ | (⟨s, i⟩ : TxnId) ∈ H ∧ TransGen r ⟨s, i⟩ t}) ?_ ?_
  · exact (Set.finite_lt_nat (H.session s).length).subset fun i hi => hi.1
  · rintro i ⟨hi, hr⟩ j hj
    have h : H.so ⟨s, j⟩ ⟨s, i⟩ := ⟨rfl, hj, hi⟩
    exact ⟨h.mem_left, TransGen.head (hso _ _ h) hr⟩

/--
**The vector time decides reachability.** Let `r` contain the session order. The transaction
`(s, i)` of the history reaches `t` if and only if `i < vtime r H t s`.
-/
theorem transGen_iff_lt_vtime (hso : H.so ≤ r) (h : (⟨s, i⟩ : TxnId) ∈ H) :
    TransGen r ⟨s, i⟩ t ↔ i < vtime r H t s := by
  rw [← mem_and_transGen_iff_lt_vtime hso]
  exact (and_iff_right h).symm

/-- An entry is at most the number of transactions of its session. -/
theorem vtime_le_length : vtime r H t s ≤ (H.session s).length := by
  rw [vtime_eq_ncard_idx]
  refine _root_.le_trans ?_ (Set.ncard_Iio_nat (H.session s).length).le
  exact Set.ncard_le_ncard (fun _ hi => hi.1) (Set.finite_lt_nat _)

/-- The entry of an index that is not a session is 0. -/
theorem vtime_eq_zero_of_numSessions_le (h : H.numSessions ≤ s) : vtime r H t s = 0 := by
  have h₁ := vtime_le_length (r := r) (H := H) (t := t) (s := s)
  rw [session_eq_nil_of_le (a := ⟨s, 0⟩) h] at h₁
  exact Nat.le_zero.mp h₁

/-- The vector time is monotone in the relation and in the history. -/
theorem vtime_mono (hr : r ≤ r') (hH : H ≤ H') (t : TxnId) (s : ℕ) :
    vtime r H t s ≤ vtime r' H' t s :=
  Set.ncard_le_ncard (fun _ hu => ⟨mem_of_le hH hu.1, hu.2.1, TransGen.mono hr _ _ hu.2.2⟩)
    ((finite_mem H').subset fun _ hu => hu.1)

end VTime

/-! ### The entry changes of one arrival -/

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level} {l l₁ l₂ : List (Arrival κ ν)}
  {a : Arrival κ ν}

/--
The entry for session `s` in the vector time of `t`, for the saturated relation of level `I` of the
history `H`. For `rc`, `ra`, and `cc`, the history satisfies the level if and only if this relation
is acyclic (`History.sat_iff_acyclic`).
-/
noncomputable def satTime (I : Level) (H : History κ ν) (t : TxnId) (s : ℕ) : ℕ :=
  vtime (H.toAbs.saturation I) H t s

/-- Let `(s, i)` be a transaction of the history. It reaches `t` in the saturated relation if and
only if `i < satTime I H t s`. -/
theorem transGen_saturation_iff_lt_satTime {H : History κ ν} {t : TxnId} {s i : ℕ}
    (h : (⟨s, i⟩ : TxnId) ∈ H) :
    TransGen (H.toAbs.saturation I) ⟨s, i⟩ t ↔ i < satTime I H t s :=
  transGen_iff_lt_vtime (so_le_saturation H I) h

/--
Let `l₁` be a prefix of `l₂`, and let the history of `l₂` be differentiated. Then no entry for `l₁`
is larger than the same entry for `l₂`. Thus each change of an entry is an increase. The theorem
`satTime_lt_of_not_differentiated` shows an entry that decreases when the history of `l₂` is not
differentiated.
-/
theorem satTime_le_of_prefix (hp : l₁ <+: l₂) (hd : (ofTrace l₂).Differentiated) (t : TxnId)
    (s : ℕ) : satTime I (ofTrace l₁) t s ≤ satTime I (ofTrace l₂) t s :=
  vtime_mono (saturation_mono_history (toAbs_mono (ofTrace_le_of_prefix hp) hd) I)
    (ofTrace_le_of_prefix hp) t s

/--
The entries that change when `a` arrives after the arrivals `l`. An entry is a pair `(t, s)` of a
transaction `t` of the old history and a session `s`. The set contains the pair if the entry for `s`
in the vector time of `t` is different in the new history. The set has no entry of the new
transaction.
-/
def changedEntries (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) : Set (TxnId × ℕ) :=
  {p | p.1 ∈ ofTrace l ∧ satTime I (ofTrace l) p.1 p.2 ≠ satTime I (ofTrace (l ++ [a])) p.1 p.2}

/-- The number of entries that change when `a` arrives after the arrivals `l`. The count excludes
the vector time of the new transaction. -/
noncomputable def changes (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) : ℕ :=
  (changedEntries I l a).ncard

/-- Each changed entry has an old transaction and a session index of the new history. -/
theorem changedEntries_subset (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    changedEntries I l a ⊆ (((ofTrace l).ids.toFinset ×ˢ
      Finset.range (ofTrace (l ++ [a])).numSessions : Finset (TxnId × ℕ)) : Set (TxnId × ℕ)) := by
  rintro ⟨t, s⟩ ⟨ht, hne⟩
  rw [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, mem_ids, Finset.mem_range]
  refine ⟨ht, ?_⟩
  by_contra hs
  have hs' := Nat.le_of_not_lt hs
  exact hne ((vtime_eq_zero_of_numSessions_le
    ((numSessions_ofTrace_le_concat l a).trans hs')).trans
      (vtime_eq_zero_of_numSessions_le hs').symm)

/-- The set of the changed entries is finite. -/
theorem finite_changedEntries (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    (changedEntries I l a).Finite :=
  (Finset.finite_toSet _).subset (changedEntries_subset I l a)

/--
Let the old history have `N` transactions, and let the new history have `k` sessions. One arrival
changes at most `N * k` entries. For writer-first inputs and the weak levels,
`changes_le_of_writerFirst` uses the number of sessions of the old history.
-/
theorem changes_le (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    changes I l a ≤ (ofTrace l).numTxns * (ofTrace (l ++ [a])).numSessions := by
  have h := Set.ncard_le_ncard (changedEntries_subset I l a) (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, card_ids_product, ← numTxns_ofTrace] at h

/-- An arrival after the empty input changes no entry: there is no old transaction. -/
theorem changes_nil (I : Level) (a : Arrival κ ν) : changes I [] a = 0 := by
  have h := changes_le I [] a
  rw [numTxns_ofTrace] at h
  simpa using h

/--
Let the input with the new arrival be writer-first. Let the old history have `N` transactions and
`k` sessions. For a weak level, the new arrival changes at most `N * k` entries.
-/
theorem changes_le_of_writerFirst (hI : I ≤ .cc) (h : Admissible.writerFirst (l ++ [a])) :
    changes I l a ≤ (ofTrace l).numTxns * (ofTrace l).numSessions := by
  have hsub : changedEntries I l a ⊆ (((ofTrace l).ids.toFinset ×ˢ
      Finset.range (ofTrace l).numSessions : Finset (TxnId × ℕ)) : Set (TxnId × ℕ)) := by
    rintro ⟨t, s⟩ ⟨ht, hne⟩
    rw [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, mem_ids, Finset.mem_range]
    refine ⟨ht, ?_⟩
    by_contra hs
    refine hne ((vtime_eq_zero_of_numSessions_le (Nat.le_of_not_lt hs)).trans ?_)
    symm
    have hfin : {u | u ∈ ofTrace (l ++ [a]) ∧ u.sid = s ∧
        TransGen ((ofTrace (l ++ [a])).toAbs.saturation I) u t}.Finite :=
      (finite_mem (ofTrace (l ++ [a]))).subset fun _ hu => hu.1
    refine (Set.ncard_eq_zero hfin).mpr (Set.eq_empty_of_forall_notMem ?_)
    rintro u ⟨hu, rfl, hr⟩
    rw [ofTrace_concat] at hu
    rcases mem_push.mp hu with hu | rfl
    · exact hs (sid_lt_of_mem hu)
    · exact not_transGen_nextId hI h t hr
  have h' := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, card_ids_product, ← numTxns_ofTrace] at h'

/-! ### The total -/

/-- The total number of entry changes on the input `l`: the sum of `changes I p a` for each prefix
`p ++ [a]` of `l`. The prefix with the last arrival `l[i]` is `l.take i ++ [l[i]]`. If an entry
changes at many arrivals, the total counts each of these changes. -/
noncomputable def totalChanges (I : Level) (l : List (Arrival κ ν)) : ℕ :=
  ∑ i : Fin l.length, changes I (l.take i) l[i]

/-- The empty input has no entry change. -/
@[simp] theorem totalChanges_nil (I : Level) : totalChanges I ([] : List (Arrival κ ν)) = 0 := rfl

/-- The total after one more arrival. -/
theorem totalChanges_concat (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    totalChanges I (l ++ [a]) = totalChanges I l + changes I l a := by
  have hlen : l.length + 1 = (l ++ [a]).length := by simp
  unfold totalChanges
  rw [← Fin.sum_congr' _ hlen, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < l.length := i.isLt
    simp [List.take_append_of_le_length hi.le, List.getElem_append_left hi]
  · simp

/-- The total for a prefix of the input is at most the total for the full input. -/
theorem totalChanges_le_append (I : Level) (l l' : List (Arrival κ ν)) :
    totalChanges I l ≤ totalChanges I (l ++ l') := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' a ih =>
    rw [← List.append_assoc, totalChanges_concat]
    omega

/-- The total is at most `N ^ 2 * k` for an input with `N` transactions and `k` sessions. -/
theorem totalChanges_le (I : Level) (l : List (Arrival κ ν)) :
    totalChanges I l ≤ (ofTrace l).numTxns ^ 2 * (ofTrace l).numSessions := by
  simp only [numTxns_ofTrace]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have h₁ := changes_le I l a
    have h₂ := Nat.mul_le_mul_left (l.length ^ 2) (numSessions_ofTrace_le_concat l a)
    rw [numTxns_ofTrace] at h₁
    rw [totalChanges_concat, List.length_append, List.length_singleton]
    have e : ∀ n k : ℕ, (n + 1) ^ 2 * k = n ^ 2 * k + n * k + (n + 1) * k := fun n k => by ring
    rw [e]
    omega

/-! ### The different entries that change -/

/-- The different entries that change on the input `l`. The set contains an entry if the entry
changes at one or more arrivals of `l`. -/
def allChangedEntries (I : Level) (l : List (Arrival κ ν)) : Set (TxnId × ℕ) :=
  {e | ∃ (p : List (Arrival κ ν)) (a : Arrival κ ν), p ++ [a] <+: l ∧ e ∈ changedEntries I p a}

/-- On the empty input, no entry changes. -/
@[simp] theorem allChangedEntries_nil (I : Level) :
    allChangedEntries I ([] : List (Arrival κ ν)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨p, a, hp, -⟩
  simp at hp

/-- The different entries that change after one more arrival. -/
theorem allChangedEntries_concat (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    allChangedEntries I (l ++ [a]) = allChangedEntries I l ∪ changedEntries I l a := by
  ext e
  constructor
  · rintro ⟨p, b, hp, he⟩
    rcases List.prefix_concat_iff.mp hp with h | h
    · obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
      rw [List.singleton_inj.mp h'] at he
      exact Or.inr he
    · exact Or.inl ⟨p, b, h, he⟩
  · rintro (⟨p, b, hp, he⟩ | he)
    · exact ⟨p, b, hp.trans (List.prefix_append _ _), he⟩
    · exact ⟨l, a, List.prefix_refl _, he⟩

/-- The set of the different entries that change is finite. -/
theorem finite_allChangedEntries (I : Level) (l : List (Arrival κ ν)) :
    (allChangedEntries I l).Finite := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [allChangedEntries_concat]
    exact ih.union (finite_changedEntries I l a)

/-- The number of different entries that change is at most the total number of entry changes. -/
theorem ncard_allChangedEntries_le (I : Level) (l : List (Arrival κ ν)) :
    (allChangedEntries I l).ncard ≤ totalChanges I l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [allChangedEntries_concat, totalChanges_concat]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right ih _)

/-! ### The executable versions -/

/-- The executable vector time for an edge list `E`. -/
def vtimeFin (E : FinRel TxnId) (H : History κ ν) (t : TxnId) (s : ℕ) : ℕ :=
  ((List.range (H.session s).length).filter fun i => E.reachable₁ ⟨s, i⟩ t).length

omit [DecidableEq κ] [DecidableEq ν] in
/-- The executable vector time is the vector time for the relation of the edge list. -/
theorem vtime_toRel (E : FinRel TxnId) (H : History κ ν) (t : TxnId) (s : ℕ) :
    vtime E.toRel H t s = vtimeFin E H t s := by
  rw [vtime_eq_ncard_idx, vtimeFin,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [mem_def, FinRel.reachable₁_iff]

/-- The vector time for the saturated relation, with the executable definitions. -/
theorem satTime_eq (I : Level) (H : History κ ν) (t : TxnId) (s : ℕ) :
    satTime I H t s = vtimeFin (satEdges I H) H t s := by
  rw [satTime, ← toRel_satEdges, vtime_toRel]

/-- The number of positions at which two tables differ. The first table has the edge list `E` and
the history `H`. The second table has the edge list `E'` and the history `H'`. The function compares
only the rows of the transactions of `H` and the columns of the sessions of `H'`. Thus it can miss
a difference in a column that only `H` has. -/
def diffCount (E : FinRel TxnId) (H : History κ ν) (E' : FinRel TxnId) (H' : History κ ν) : ℕ :=
  ((H.ids ×ˢ List.range H'.numSessions).filter fun p =>
    vtimeFin E H p.1 p.2 ≠ vtimeFin E' H' p.1 p.2).length

/-- The executable version of `changes`. The new history has each session of the old history. Thus
`diffCount` compares all columns here. -/
def changesFin (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) : ℕ :=
  diffCount (satEdges I (ofTrace l)) (ofTrace l) (satEdges I (ofTrace (l ++ [a])))
    (ofTrace (l ++ [a]))

/-- The executable version of `changes` is correct. -/
theorem changesFin_eq (I : Level) (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    changesFin I l a = changes I l a := by
  rw [changesFin, diffCount, changes, ← List.toFinset_card_of_nodup
    (((nodup_ids _).product List.nodup_range).filter _), ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq,
    ← satTime_eq]
  constructor
  · rintro ⟨hp, hne⟩
    exact ⟨mem_ids.mp (List.mem_product.mp hp).1, hne⟩
  · intro hp
    have h := changedEntries_subset I l a hp
    simp only [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, Finset.mem_range] at h
    exact ⟨List.mem_product.mpr ⟨h.1, List.mem_range.mpr h.2⟩, hp.2⟩

/-- The executable version of `totalChanges`. -/
def totalChangesFin (I : Level) (l : List (Arrival κ ν)) : ℕ :=
  ∑ i : Fin l.length, changesFin I (l.take i) l[i]

/-- The executable version of `totalChanges` is correct. -/
theorem totalChangesFin_eq (I : Level) (l : List (Arrival κ ν)) :
    totalChangesFin I l = totalChanges I l := by
  simp only [totalChangesFin, totalChanges, changesFin_eq]

/-! ### An entry that decreases -/

/--
**An entry can decrease if the history of the longer input is not differentiated.** Session 1 writes
7 to key 0, and session 2 reads this value. Then session 0 also writes 7 to key 0. The writer of the
read changes from session 1 to session 0. For each weak level, the entry for session 1 in the vector
time of the reader decreases.
-/
theorem satTime_lt_of_not_differentiated (hI : I ≤ .cc) :
    ¬ (ofTrace [(⟨1, ⟨[.write 0 7]⟩⟩ : Arrival ℕ ℕ), ⟨2, ⟨[.read 0 7]⟩⟩,
        ⟨0, ⟨[.write 0 7]⟩⟩]).Differentiated ∧
      satTime I (ofTrace [(⟨1, ⟨[.write 0 7]⟩⟩ : Arrival ℕ ℕ), ⟨2, ⟨[.read 0 7]⟩⟩,
          ⟨0, ⟨[.write 0 7]⟩⟩]) ⟨2, 0⟩ 1 <
        satTime I (ofTrace [(⟨1, ⟨[.write 0 7]⟩⟩ : Arrival ℕ ℕ), ⟨2, ⟨[.read 0 7]⟩⟩]) ⟨2, 0⟩ 1 := by
  refine ⟨by decide, ?_⟩
  rw [satTime_eq, satTime_eq]
  cases I
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals exact absurd hI (by decide)

end IsolationMonitoring.VectorTime
