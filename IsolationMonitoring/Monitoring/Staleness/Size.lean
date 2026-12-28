module

public import IsolationMonitoring.Monitoring.Staleness.Correct
public import IsolationMonitoring.Complexity.Params
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod

/-!
# The number of transactions and entries in the state

This file gives a bound on the number of transactions and list entries in a state of the checker.
The bound depends on the staleness bound `d`, the number of keys, and the number of sessions. It
does not depend on the length of the input. The bound holds for each input, also without `Fresh d`.

**The bounds do not count bits.** An entry contains transaction identifiers, a key, or a value. An
identifier needs a number of bits that grows with the length of its session. A value needs a number
of bits that grows with the number of different values. Thus the results do not give a fixed number
of bits or a finite number of states. The file `Limits.lean` contains two negative results and their
conditions.

## Main definitions

* `Staleness.keptBound d K k`: the bound `(K * d + k) * (1 + k * K)`.
* `Staleness.State.entries σ`: the number of entries in all lists of a state.
* `Staleness.SizeInv d Ks Ss σ`: the invariant for the size, for the written keys `Ks` and the
  sessions `Ss`.

## Main statements

* `Staleness.length_kept_run_le`: the bound for the inputs with their written keys in a finite set
  and their sessions in a finite set.
* `Staleness.kept_run_le`: after each input with `K` keys and `k` sessions, the state contains at
  most `keptBound d K k` transactions. The number `k` is `Params.sessions`, see the theorem.
* `Staleness.entries_run_le`: the number of entries of the state is at most `M + M ^ 2` with
  `M = keptBound d K k`.

The section "General lemmas" contains lemmas that do not speak about the checker.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

open History

variable {κ ν : Type} [DecidableEq κ]

/-- The bound on the number of kept transactions, for the staleness bound `d`, `K` keys, and `k`
sessions. -/
def keptBound (d K k : ℕ) : ℕ := (K * d + k) * (1 + k * K)

theorem keptBound_mono {d K K' k k' : ℕ} (hK : K ≤ K') (hk : k ≤ k') :
    keptBound d K k ≤ keptBound d K' k' :=
  Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_right d hK) hk)
    (Nat.add_le_add_left (Nat.mul_le_mul hk hK) 1)

omit [DecidableEq κ] in
/-- The number of entries in the lists of a state. -/
def State.entries (σ : State κ ν) : ℕ :=
  σ.versions.length + σ.lasts.length + σ.anchors.length + σ.reach.length

/-- The size invariant for the written keys `Ks` and the sessions `Ss`. -/
structure SizeInv (d : ℕ) (Ks : Finset κ) (Ss : Finset ℕ) (σ : State κ ν) : Prop where
  /-- Each version has a key of `Ks`. -/
  key_mem : ∀ e ∈ σ.versions, e.key ∈ Ks
  /-- The state has at most `d` versions of each key. -/
  count_le : ∀ k, (σ.versions.filter fun e => e.key = k).length ≤ d
  /-- Each last transaction is in a session of `Ss`. -/
  lasts_mem : ∀ u ∈ σ.lasts, u.sid ∈ Ss
  /-- Each session has at most one last transaction. -/
  lasts_nodup : (σ.lasts.map TxnId.sid).Nodup
  /-- A live transaction is not after the last transaction of its session. -/
  live_le : ∀ u ∈ σ.live, ∃ v ∈ σ.lasts, v.sid = u.sid ∧ u.idx ≤ v.idx
  /-- Each anchor has a live transaction, a key of `Ks`, and a session of `Ss`. -/
  anchors_mem : ∀ e ∈ σ.anchors, e.node ∈ σ.live ∧ e.key ∈ Ks ∧ e.writer.sid ∈ Ss
  /-- The list of the anchors has no duplicate. -/
  anchors_nodup : σ.anchors.Nodup
  /-- The transaction, the key, and the session identify an anchor. -/
  anchors_inj : ∀ e ∈ σ.anchors, ∀ e' ∈ σ.anchors, e.node = e'.node → e.key = e'.key →
    e.writer.sid = e'.writer.sid → e = e'
  /-- The number of pairs in the closure is at most the square of the number of kept transactions.
  This field gives only a bound on the length of the list. -/
  reach_le : σ.reach.length ≤ σ.kept.length ^ 2

variable {d : ℕ} {Ks : Finset κ} {Ss : Finset ℕ} {σ : State κ ν}

/-- Let the key of each version of the list `L` be in `Ks`. Then the length of `L` is the sum of the
numbers of versions for the keys in `Ks`. -/
theorem length_eq_sum_filter {L : List (Version κ ν)} (h : ∀ e ∈ L, e.key ∈ Ks) :
    L.length = ∑ k ∈ Ks, (L.filter fun e => e.key = k).length := by
  have hs : ∀ k ∈ (↑(L.map Version.key) : Multiset κ), k ∈ Ks := by simpa using h
  simpa [List.count_eq_countP, List.countP_eq_length_filter, List.filter_map, Function.comp_def,
    Bool.beq_eq_decide_eq] using (Multiset.sum_count_eq_card hs).symm

namespace SizeInv

variable (inv : SizeInv d Ks Ss σ)
include inv

theorem length_live_le : σ.live.length ≤ Ks.card * d + Ss.card := by
  have h₁ : σ.versions.length ≤ Ks.card * d := by
    rw [length_eq_sum_filter inv.key_mem]
    exact Finset.sum_le_card_nsmul _ _ _ fun k _ => inv.count_le k
  have h₂ : σ.lasts.length ≤ Ss.card := by
    rw [← List.length_map (f := TxnId.sid), ← List.toFinset_card_of_nodup inv.lasts_nodup]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact inv.lasts_mem u hu
  rw [State.live, List.length_append, List.length_map]
  exact Nat.add_le_add h₁ h₂

theorem length_anchors_le : σ.anchors.length ≤ σ.live.length * (Ss.card * Ks.card) := by
  let f : Anchor κ → TxnId × ℕ × κ := fun e => (e.node, e.writer.sid, e.key)
  have hnd : (σ.anchors.map f).Nodup := by
    refine List.Nodup.map_on (fun e he e' he' hf => ?_) inv.anchors_nodup
    simp only [f, Prod.mk.injEq] at hf
    exact inv.anchors_inj e he e' he' hf.1 hf.2.2 hf.2.1
  rw [← List.length_map (f := f), ← List.toFinset_card_of_nodup hnd]
  refine Nat.le_trans (Finset.card_le_card (t := σ.live.toFinset ×ˢ Ss ×ˢ Ks) fun x hx => ?_) ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨h₁, h₂, h₃⟩ := inv.anchors_mem e he
    simp [f, h₁, h₂, h₃]
  · rw [Finset.card_product, Finset.card_product]
    exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-- If the size invariant holds for `Ks` and `Ss`, the state contains at most
`keptBound d Ks.card Ss.card` transactions. -/
theorem length_kept_le : σ.kept.length ≤ keptBound d Ks.card Ss.card := by
  rw [State.kept, List.length_append, List.length_map, keptBound, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add inv.length_live_le (Nat.le_trans inv.length_anchors_le
    (Nat.mul_le_mul_right _ inv.length_live_le))

/-- Let the size invariant hold for `Ks` and `Ss`, and let `M` be `keptBound d Ks.card Ss.card`.
Then the number of entries is at most the sum `M + M ^ 2`. -/
theorem entries_le :
    σ.entries ≤ keptBound d Ks.card Ss.card + keptBound d Ks.card Ss.card ^ 2 := by
  have h : σ.entries = σ.kept.length + σ.reach.length := by
    simp [State.entries, State.kept, State.live, Nat.add_assoc]
  rw [h]
  exact Nat.add_le_add inv.length_kept_le
    (Nat.le_trans inv.reach_le (Nat.pow_le_pow_left inv.length_kept_le 2))

/-- If the size invariant holds, the new identifier is different from each live transaction. -/
theorem ne_newId {u : TxnId} {s : ℕ} (hu : u ∈ σ.live) : u ≠ newId s (σ.prev s) := by
  rintro rfl
  obtain ⟨v, hv, hs, hle⟩ := inv.live_le _ hu
  cases hp : σ.prev s with
  | nil =>
    rw [hp] at hs
    have : v ∈ σ.prev s := mem_prev.mpr ⟨hv, hs⟩
    rw [hp] at this
    exact List.not_mem_nil this
  | cons w l =>
    rw [hp] at hs hle
    obtain ⟨hw, hws⟩ := mem_prev.mp (hp ▸ List.mem_cons_self : w ∈ σ.prev s)
    have hvw : v = w := List.inj_on_of_nodup_map inv.lasts_nodup hv hw (hs.trans hws.symm)
    rw [hvw] at hle
    exact Nat.not_succ_le_self _ hle

/-- Let the size invariant hold for `Ks` and `Ss`. Let the session of the new transaction be in
`Ss`, and let its written keys be in `Ks`. Then the size invariant holds after `update`. -/
theorem update {I : Level} {s : ℕ} {T : Txn κ ν} {rs : List (κ × TxnId)} (hs : s ∈ Ss)
    (hT : ∀ x ∈ T.writeKeys, x ∈ Ks) : SizeInv d Ks Ss (Staleness.update I d σ s T rs) := by
  have hsid : (newId s (σ.prev s)).sid = s := by cases σ.prev s <;> rfl
  have hlasts : ∀ u, u ∈ (Staleness.update I d σ s T rs).lasts ↔
      u = newId s (σ.prev s) ∨ u ∈ σ.lasts ∧ u.sid ≠ s := by
    intro u
    refine List.mem_cons.trans (or_congr Iff.rfl ?_)
    rw [List.mem_filter, decide_eq_true_eq]
  -- the properties of a new anchor
  have hnew : ∀ e ∈ newAnchors (candidates T σ.anchors (σ.prev s ++ rs.map Prod.snd)
      (newId s (σ.prev s))), e.node = newId s (σ.prev s) ∧ e.key ∈ Ks ∧ e.writer.sid ∈ Ss := by
    intro e he
    obtain ⟨hn, ⟨hw, hk⟩ | ⟨p, -, hA⟩⟩ := mem_candidates.mp (mem_newAnchors.mp he).1
    · exact ⟨hn, hT _ hk, by rw [hw, hsid]; exact hs⟩
    · exact ⟨hn, (inv.anchors_mem _ hA).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp (mem_of_mem_trim he) with he | he
    · exact hT _ (Txn.writes_of_lastWrite (mem_newVersions.mp he).1)
    · exact inv.key_mem e he
  · intro k
    change ((trim d _).filter _).length ≤ d
    rw [filter_trim]
    exact List.length_take_le _ _
  · intro u hu
    rcases (hlasts u).mp hu with rfl | ⟨hu, -⟩
    · rw [hsid]
      exact hs
    · exact inv.lasts_mem u hu
  · change ((newId s (σ.prev s) :: _).map TxnId.sid).Nodup
    rw [List.map_cons, List.nodup_cons, hsid]
    refine ⟨fun h => ?_, inv.lasts_nodup.sublist (List.filter_sublist.map _)⟩
    obtain ⟨u, hu, hus⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp hu).2 hus
  · intro u hu
    rcases live_update hu with rfl | hu
    · exact ⟨_, (hlasts _).mpr (Or.inl rfl), rfl, Nat.le_refl _⟩
    · obtain ⟨v, hv, hvs, hle⟩ := inv.live_le u hu
      by_cases hs' : v.sid = s
      · refine ⟨_, (hlasts _).mpr (Or.inl rfl), hsid.trans (hs'.symm.trans hvs), ?_⟩
        cases hp : σ.prev s with
        | nil =>
          have : v ∈ σ.prev s := mem_prev.mpr ⟨hv, hs'⟩
          rw [hp] at this
          exact absurd this List.not_mem_nil
        | cons w l =>
          obtain ⟨hw, hws⟩ := mem_prev.mp (hp ▸ List.mem_cons_self : w ∈ σ.prev s)
          have hvw : v = w := List.inj_on_of_nodup_map inv.lasts_nodup hv hw (hs'.trans hws.symm)
          rw [hvw] at hle
          exact Nat.le_succ_of_le hle
      · exact ⟨v, (hlasts v).mpr (Or.inr ⟨hv, hs'⟩), hvs, hle⟩
  · intro e he
    rcases mem_anchors_update.mp he with he | ⟨he, hl⟩
    · obtain ⟨hn, h⟩ := hnew e he
      exact ⟨by rw [hn]; exact newId_mem_live, h⟩
    · exact ⟨hl, (inv.anchors_mem e he).2⟩
  · refine List.nodup_append.mpr ⟨List.nodup_dedup _, inv.anchors_nodup.sublist
      List.filter_sublist, fun e he e' he' heq => ?_⟩
    subst heq
    exact inv.ne_newId (inv.anchors_mem e (List.mem_filter.mp he').1).1 (hnew e he).1
  · intro e he e' he' hn hk hsw
    rcases mem_anchors_update.mp he with he | ⟨he, -⟩ <;>
      rcases mem_anchors_update.mp he' with he' | ⟨he', -⟩
    · -- two new anchors: each one is the last
      have h₁ := (mem_newAnchors.mp he).2 e' (mem_newAnchors.mp he').1 hk.symm hsw.symm
      have h₂ := (mem_newAnchors.mp he').2 e (mem_newAnchors.mp he).1 hk hsw
      obtain ⟨u, x, s₁, i₁⟩ := e
      obtain ⟨u', x', s₂, i₂⟩ := e'
      cases hn
      cases hk
      cases hsw
      cases Nat.le_antisymm h₁ h₂
      rfl
    · exact absurd (hn.symm.trans (hnew e he).1) (inv.ne_newId (inv.anchors_mem e' he').1)
    · exact absurd (hn.trans (hnew e' he').1) (inv.ne_newId (inv.anchors_mem e he).1)
    · exact inv.anchors_inj e he e' he' hn hk hsw
  · refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [List.length_product, ← Nat.pow_two]
    exact Nat.pow_le_pow_left (List.dedup_sublist _).length_le 2

/-- Let the size invariant hold for `Ks` and `Ss`. Let the session of the arrival be in `Ss`, and
let its written keys be in `Ks`. Then the size invariant holds after the step. This is also true if
the arrival sets the flag `broken`. -/
theorem step [DecidableEq ν] {I : Level} {a : Arrival κ ν} (hs : a.sid ∈ Ss)
    (hT : ∀ x ∈ a.txn.writeKeys, x ∈ Ks) : SizeInv d Ks Ss (Staleness.step I d σ a) := by
  unfold Staleness.step
  split
  · exact inv
  · split
    · exact inv.update hs hT
    · exact { inv with }

end SizeInv

variable [DecidableEq ν] {I : Level} {l : List (Arrival κ ν)}

/-- Let the sessions of an input be in `Ss`, and let its written keys be in `Ks`. Then the size
invariant holds after the input. The input does not have to satisfy `Fresh d`. -/
theorem sizeInv_run (hS : ∀ a ∈ l, a.sid ∈ Ss) (hK : ∀ a ∈ l, ∀ x ∈ a.txn.writeKeys, x ∈ Ks) :
    SizeInv d Ks Ss ((staleChecker I d).run l) := by
  induction l using List.reverseRecOn with
  | nil =>
    change SizeInv d Ks Ss State.init
    constructor <;> simp [State.init, State.live, State.kept]
  | append_singleton l a ih =>
    have inv := ih (fun b hb => hS b (List.mem_append_left _ hb))
      fun b hb => hK b (List.mem_append_left _ hb)
    rw [OnlineChecker.run_concat]
    exact inv.step (hS a (by simp)) (hK a (by simp))

/--
Let the sessions of an input be in `Ss`, and let its written keys be in `Ks`. Then the state after
the input contains at most `keptBound d Ks.card Ss.card` transactions. This number does not depend
on the length of the input. It counts transactions. It does not count the bits of their
identifiers.
-/
theorem length_kept_run_le (hS : ∀ a ∈ l, a.sid ∈ Ss)
    (hK : ∀ a ∈ l, ∀ x ∈ a.txn.writeKeys, x ∈ Ks) :
    ((staleChecker I d).run l).kept.length ≤ keptBound d Ks.card Ss.card :=
  (sizeInv_run hS hK).length_kept_le

/-! ### General lemmas: the parameters of an input -/

omit [DecidableEq κ] [DecidableEq ν] in
theorem txn_mem_session {a : Arrival κ ν} (ha : a ∈ l) : a.txn ∈ (ofTrace l).session a.sid := by
  rw [session_ofTrace]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, decide_eq_true rfl⟩)

omit [DecidableEq κ] [DecidableEq ν] in
theorem sid_lt_numSessions {a : Arrival κ ν} (ha : a ∈ l) : a.sid < (ofTrace l).numSessions :=
  sid_lt_of_mem (t := ⟨a.sid, 0⟩) (List.length_pos_of_mem (txn_mem_session ha))

omit [DecidableEq ν] in
theorem writeKey_mem_keys {a : Arrival κ ν} (ha : a ∈ l) {x : κ} (hx : x ∈ a.txn.writeKeys) :
    x ∈ (ofTrace l).keys := by
  have hlt := sid_lt_numSessions ha
  have hs : (ofTrace l).session a.sid ∈ (ofTrace l).sessions := by
    rw [session, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hx
  refine List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨_, hs, List.mem_flatMap.mpr
    ⟨a.txn, txn_mem_session ha, List.mem_map.mpr ⟨o, ho, ?_⟩⟩⟩)
  cases o with
  | read k v => exact absurd hox (by simp [Op.writeKey?])
  | write k v => simpa [Op.writeKey?] using hox

/-! ### The bound with the parameters of the input -/

/-- After each input, the size invariant holds for the keys of the input and for the session numbers
that are less than `numSessions`. -/
theorem sizeInv_run_params (I : Level) (d : ℕ) (l : List (Arrival κ ν)) :
    SizeInv d (ofTrace l).keys.toFinset (Finset.range (ofTrace l).numSessions)
      ((staleChecker I d).run l) :=
  sizeInv_run (fun _ ha => Finset.mem_range.mpr (sid_lt_numSessions ha))
    fun _ ha _ hx => List.mem_toFinset.mpr (writeKey_mem_keys ha hx)

/--
**The number of stored transactions.** After each input with `K` keys and `k` sessions, the state
contains at most `(K * d + k) * (1 + k * K)` transactions. The formula does not contain the length
of the input. The input is arbitrary.

The number `k` is `Params.sessions`. It also counts an empty session, if a session with a larger
number is not empty. The theorem `length_kept_run_le` counts only the sessions in a given set.

The theorem does not give a bound on the number of bits. An identifier and a value still need a
number of bits that grows. See `Limits.lean`.
-/
theorem kept_run_le (I : Level) (d : ℕ) (l : List (Arrival κ ν)) :
    ((staleChecker I d).run l).kept.length ≤
      keptBound d (Params.ofTrace l).keys (Params.ofTrace l).sessions := by
  have h := (sizeInv_run_params I d l).length_kept_le
  rw [Finset.card_range] at h
  exact Nat.le_trans h (keptBound_mono (List.toFinset_card_le _) (Nat.le_refl _))

/--
**The number of list entries.** Let `M` be the bound of `kept_run_le` on the number of stored
transactions. After each input, all lists of the state together contain at most `M + M ^ 2` entries.
The formula does not contain the length of the input.

The theorem does not give a bound on the number of bits. An entry contains identifiers or a value,
and they still need a number of bits that grows. See `Limits.lean`.
-/
theorem entries_run_le (I : Level) (d : ℕ) (l : List (Arrival κ ν)) :
    ((staleChecker I d).run l).entries ≤
      keptBound d (Params.ofTrace l).keys (Params.ofTrace l).sessions +
        keptBound d (Params.ofTrace l).keys (Params.ofTrace l).sessions ^ 2 := by
  have h := (sizeInv_run_params I d l).entries_le
  rw [Finset.card_range] at h
  have hle := keptBound_mono (d := d) (List.toFinset_card_le (ofTrace l).keys)
    (Nat.le_refl (ofTrace l).numSessions)
  exact Nat.le_trans h (Nat.add_le_add hle (Nat.pow_le_pow_left hle 2))

end IsolationMonitoring.Staleness
