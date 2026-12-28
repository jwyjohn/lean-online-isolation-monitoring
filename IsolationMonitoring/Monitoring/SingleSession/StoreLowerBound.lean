module

public import IsolationMonitoring.Monitoring.SingleSession.ReadCommitted
public import IsolationMonitoring.Monitoring.SingleSession.StoreChecker
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Lower bounds for the levels from Read Atomic to Serializability

Let a prefix be differentiated, with all transactions in session 0. Let each transaction be
internally consistent and have no external read. Let the prefix have a writer for the value `v` of
key `k`. Then one more transaction reads `v` from `k`. The history satisfies a level from RA to SER
if and only if `v` is the last value of `k` after the prefix (`sat_readOne_iff`).

Now take two such prefixes and one key. Let `v` be the last value of the key after one prefix only,
and let the other prefix also have a writer for `v`. Then the two prefixes are distinguishable
(`distinguishable_of_store`). This file gives families of these prefixes. Each family gives a lower
bound for the number of states of a correct checker.

The bounds count states. They do not say that a state contains the store. The theorem
`exists_checker_same_state` in `SharedState.lean` gives a correct checker with one state for two
different stores.

## Main definitions

* `writeFun ks g`: one transaction of session 0 that writes the value `g k` to each key `k` of
  the list `ks`.
* `readOne k v`: one transaction of session 0 that reads the value `v` of key `k`.
* `WriteOnly l`: each arrival of `l` is in session 0, is internally consistent, and has no
  external read.
* `OneOrTwoWrites V l`: the input `l` is `writes [x]` or `writes [x, y]`. The values are different
  and are below `V`.
* `SmallInput V n l`: the input `l` is writer-first, and it uses session 0 and key 0 only. It has
  values below `V`, at most `n` transactions, and at most `n` operations.
* `keyFamily N m`: the first transaction writes 0 to the keys below `N`. The second transaction
  writes 1 to the keys below `N` whose bit in `m` is `true`.
* `storeFamily K V f`: `V` transactions. Each transaction writes all keys below `K`. If `k < K`
  and `f k < V`, the last value of key `k` is `f k`.

## Main statements

The number of values, with one key. The checker is correct on the inputs `OneSessionOneKey`:

* `value_bound_writes`: let the checker keep its states on the inputs `OneOrTwoWrites V` in `b`
  bits. Then `V ≤ 2 ^ (2 * b)`.
* `storeChecker_usesBits_writes`: the store checker keeps its states on these inputs in
  `Nat.clog 2 V` bits. Thus the hypotheses of `value_bound_writes` can be true.
* `finite_smallInput`: the set `SmallInput V n` is finite.
* `value_bound`: the same bound for a code on the larger set `SmallInput V 2`.
* `not_usesBits`: if the values have no bound, no number of bits is sufficient. This is also true
  for the inputs with at most two transactions and at most two operations.

The number of keys:

* `distinguishable_keyFamily`: two inputs of the key family with different indices below `2 ^ N` are
  distinguishable for each level from RA to SER.
* `spaceLowerBound_anyKeys_of_ra_le`: each level from RA to SER has the space lower bound on
  writer-first inputs with one session and no bound on the keys.
* `spaceLowerBound_anyKeys`: the same statement for all levels.

The two numbers together. The checker is correct on the inputs `OneSessionAnyKeys`:

* `distinguishable_storeFamily`: two different functions from the keys below `K` to the values below
  `V` give distinguishable inputs of the store family for each level from RA to SER.
* `pow_le_two_pow`: the store family for the functions from the keys below `K` to the values below
  `V` has `V ^ K` inputs. Let the checker keep its states on these inputs in `b` bits. Then
  `V ^ K ≤ 2 ^ b`.
* `store_memory`: the bits for the states on inputs with keys below `K` and values below `V`. The
  store checker uses `K * Nat.clog 2 (V + 1) + 1` bits. Each correct checker needs
  `K * Nat.log 2 V` bits.
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open History OnlineChecker

variable {I : Level} {C : OnlineChecker ℕ ℕ} {K V N b k v : ℕ} {l l₁ l₂ : List (Arrival ℕ ℕ)}

/-! ### Transactions with no external read, and a transaction with one read -/

/-- One transaction of session 0. It writes the value `g k` to each key `k` of the list `ks`. -/
def writeFun (ks : List ℕ) (g : ℕ → ℕ) : Arrival ℕ ℕ := ⟨0, ⟨ks.map fun k => .write k (g k)⟩⟩

/-- One transaction of session 0 that reads the value `v` of key `k`. -/
def readOne (k v : ℕ) : Arrival ℕ ℕ := ⟨0, ⟨[.read k v]⟩⟩

theorem lastWrite_writeFun (ks : List ℕ) (g : ℕ → ℕ) (k : ℕ) :
    (writeFun ks g).txn.lastWrite k = if k ∈ ks then some (g k) else none := by
  have key : ∀ w : ℕ → Option ℕ, Txn.bufAux w (ks.map fun k => Op.write k (g k)) k =
      if k ∈ ks then some (g k) else w k := by
    induction ks with
    | nil => intro w; rfl
    | cons k' ks ih =>
      intro w
      rw [List.map_cons, Txn.bufAux, ih]
      by_cases h : k ∈ ks
      · simp [h]
      · by_cases h' : k = k'
        · subst h'
          simp [h]
        · simp [h, h']
  exact key _

theorem writeFun_readsNothing (ks : List ℕ) (g : ℕ → ℕ) :
    (writeFun ks g).txn.IntConsistent ∧ (writeFun ks g).txn.extReads = [] := by
  have key : ∀ w : ℕ → Option ℕ, Txn.intConsAux w (ks.map fun k => Op.write k (g k)) = true ∧
      Txn.extReadsAux w (ks.map fun k => Op.write k (g k)) = [] := by
    induction ks with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons k ks ih => exact fun w => ih _
  exact key _

/-- Each arrival is in session 0, is internally consistent, and has no external read. -/
def WriteOnly (l : List (Arrival ℕ ℕ)) : Prop :=
  ∀ a ∈ l, a.sid = 0 ∧ a.txn.IntConsistent ∧ a.txn.extReads = []

/--
Let the input `l` be differentiated, and let it satisfy `WriteOnly`. If `l` has a writer for the
value `v` of key `k`, then `l` and one more read of this value are writer-first.
-/
theorem writerFirst_readOne (hl : WriteOnly l) (hd : (ofTrace l).Differentiated)
    (hw : ∃ a ∈ l, a.txn.lastWrite k = some v) :
    Admissible.writerFirst (l ++ [readOne k v]) := by
  refine Admissible.writerFirst_concat_iff.mpr
    ⟨Admissible.writerFirst_of_extReads_eq_nil hd fun a ha => (hl a ha).2,
      differentiated_ofTrace_concat_iff.mpr ⟨hd, fun a _ k' v' _ => nofun⟩, rfl, fun kv hkv => ?_⟩
  obtain rfl : kv = (k, v) := List.mem_singleton.mp hkv
  exact writer?_ofTrace_isSome_iff.mpr hw

/--
Let the input `l` be differentiated, and let it satisfy `WriteOnly`. Let `l` have a writer for the
value `v` of key `k`, and let one more transaction read `v` from `k`. The history satisfies a level
from RA to SER if and only if `v` is the last value of `k` after `l`.
-/
theorem sat_readOne_iff (hI : .ra ≤ I) (hl : WriteOnly l) (hd : (ofTrace l).Differentiated)
    (hw : ∃ a ∈ l, a.txn.lastWrite k = some v) :
    ofTrace (l ++ [readOne k v]) ⊨ I ↔ applyAll Store.empty (l.map Arrival.txn) k = some v := by
  have h := writerFirst_readOne hl hd hw
  have hs : SingleSession (l ++ [readOne k v]) := by
    refine ⟨0, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact (hl a ha).1
    · rw [List.mem_singleton.mp ha]
      rfl
  have hex : execAll Store.empty (l.map Arrival.txn) =
      some (applyAll Store.empty (l.map Arrival.txn)) := by
    refine execAll_of_extReads_eq_nil _ _ fun T hT => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hT
    exact (hl a ha).2
  rw [sat_iff_execAll hs h.differentiated h.wellFormed hI, List.map_append, execAll_append, hex,
    Option.bind_some, List.map_singleton, execAll_cons_isSome]
  refine ⟨fun h => h.2.1 (k, v) List.mem_cons_self, fun h => ⟨rfl, fun kv hkv => ?_, rfl⟩⟩
  obtain rfl : kv = (k, v) := List.mem_singleton.mp hkv
  exact h

/--
Let the inputs `l₁` and `l₂` be differentiated, let them satisfy `WriteOnly`, and let their keys be
below `K`. For a key `k < K`, let `v` be the last value after `l₁` and not after `l₂`. Let `l₂` have
a writer for the value `v` of `k`.

Then a read of `v` from `k` distinguishes the two inputs for each level from RA to SER. The two
extended inputs are writer-first, and they use session 0 and keys below `K` only.
-/
theorem distinguishable_of_store (hI : .ra ≤ I) (h₁ : WriteOnly l₁) (h₂ : WriteOnly l₂)
    (hd₁ : (ofTrace l₁).Differentiated) (hd₂ : (ofTrace l₂).Differentiated)
    (hk₁ : ∀ a ∈ l₁, ∀ o ∈ a.txn.ops, o.key < K) (hk₂ : ∀ a ∈ l₂, ∀ o ∈ a.txn.ops, o.key < K)
    (hk : k < K) (hv₁ : applyAll Store.empty (l₁.map Arrival.txn) k = some v)
    (hv₂ : applyAll Store.empty (l₂.map Arrival.txn) k ≠ some v)
    (hw₂ : ∃ a ∈ l₂, a.txn.lastWrite k = some v) :
    Distinguishable I (fun l => Admissible.writerFirst l ∧
      ∀ a ∈ l, a.sid = 0 ∧ ∀ o ∈ a.txn.ops, o.key < K) l₁ l₂ := by
  have hw₁ : ∃ a ∈ l₁, a.txn.lastWrite k = some v := by
    obtain ⟨p₁, a, p₂, rfl, ha, -⟩ := exists_split_of_applyAll Arrival.txn l₁ hv₁
    exact ⟨a, by simp, ha⟩
  have hadm : ∀ l, WriteOnly l → (∀ a ∈ l, ∀ o ∈ a.txn.ops, o.key < K) →
      ∀ a ∈ l ++ [readOne k v], a.sid = 0 ∧ ∀ o ∈ a.txn.ops, o.key < K := by
    intro l hl hkl a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ⟨(hl a ha).1, hkl a ha⟩
    · rw [List.mem_singleton.mp ha]
      refine ⟨rfl, fun o ho => ?_⟩
      rw [List.mem_singleton.mp ho]
      exact hk
  refine ⟨[readOne k v], ⟨writerFirst_readOne h₁ hd₁ hw₁, hadm _ h₁ hk₁⟩,
    ⟨writerFirst_readOne h₂ hd₂ hw₂, hadm _ h₂ hk₂⟩, ?_⟩
  rw [sat_readOne_iff hI h₁ hd₁ hw₁, sat_readOne_iff hI h₂ hd₂ hw₂]
  exact fun h => hv₂ (h.mp hv₁)

/-! ### The number of values, with one key -/

/--
The inputs with one or two transactions of session 0. Each transaction writes one value below `V`
to key 0. If there are two transactions, the values are different.
-/
def OneOrTwoWrites (V : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  (∃ x < V, l = writes [x]) ∨ ∃ x < V, ∃ y < V, x ≠ y ∧ l = writes [x, y]

/--
The writer-first inputs with these limits. Each arrival is in session 0, and each operation uses
key 0. The values are below `V`. The input has at most `n` transactions and at most `n`
operations.
-/
def SmallInput (V n : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  OneSessionOneKey l ∧ BoundedInput 1 V l ∧ l.length ≤ n ∧ (Params.ofTrace l).ops ≤ n

/-- The set of the small inputs is finite. -/
theorem finite_smallInput (V n : ℕ) : {l | SmallInput V n l}.Finite := by
  have hops : {o : Op ℕ ℕ | o.key < 1 ∧ o.val < V}.Finite := by
    refine (((Set.finite_Iio_nat V).image (Op.read 0)).union
      ((Set.finite_Iio_nat V).image (Op.write 0))).subset ?_
    rintro (⟨k, v⟩ | ⟨k, v⟩) ⟨hk, hv⟩ <;> obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  have harr := (finite_setOf_list_of_forall_mem hops n).image fun ops : List (Op ℕ ℕ) =>
    (⟨0, ⟨ops⟩⟩ : Arrival ℕ ℕ)
  refine (finite_setOf_list_of_forall_mem harr n).subset ?_
  rintro l ⟨hs, hb, hlen, hn⟩
  refine ⟨hlen, fun a ha => ⟨a.txn.ops, ⟨?_, hb a ha⟩, ?_⟩⟩
  · refine le_trans ?_ hn
    rw [show (Params.ofTrace l).ops = _ from numOps_ofTrace l]
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => a.txn.size) ha)
  · obtain ⟨s, T⟩ := a
    obtain rfl : s = 0 := (hs.2 _ ha).1
    rfl

theorem writeOnly_writes (xs : List ℕ) : WriteOnly (writes xs) := by
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl, rfl, rfl⟩

/-- Session 0 writes two different values to key 0. Each transaction consists of one write. The two
orders are distinguishable on `OneSessionOneKey` for each level from RA to SER. -/
theorem distinguishable_swap (hI : .ra ≤ I) {x y : ℕ} (hne : x ≠ y) :
    Distinguishable I OneSessionOneKey (writes [x, y]) (writes [y, x]) := by
  have hxy : [x, y].Nodup := by simp [hne]
  have hyx : [y, x].Nodup := by simp [hne.symm]
  have hkey : ∀ xs, ∀ a ∈ writes xs, ∀ o ∈ a.txn.ops, o.key < 1 := fun xs a ha o ho =>
    Nat.lt_one_iff.mpr ((sid_writes a ha).2 o ho)
  refine Targets.distinguishable_mono (fun l h => ⟨h.1, fun a ha => ⟨(h.2 a ha).1, fun o ho =>
    Nat.lt_one_iff.mp ((h.2 a ha).2 o ho)⟩⟩) (distinguishable_of_store (K := 1) (k := 0) (v := y)
      hI (writeOnly_writes _) (writeOnly_writes _) (oneSessionOneKey_writes hxy).1.differentiated
      (oneSessionOneKey_writes hyx).1.differentiated (hkey _) (hkey _) Nat.zero_lt_one ?_ ?_
      (exists_writer (by simp)))
  · simp [writes, applyAll, Txn.apply, lastWrite_write]
  · simpa [writes, applyAll, Txn.apply, lastWrite_write] using hne

theorem smallInput_writes {xs : List ℕ} (hxs : xs.Nodup) (hV : ∀ x ∈ xs, x < V) {n : ℕ}
    (hn : xs.length ≤ n) : SmallInput V n (writes xs) := by
  refine ⟨oneSessionOneKey_writes hxs, fun a ha o ho => ?_, length_writes.trans_le hn,
    (ops_writes xs).trans_le hn⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_singleton.mp ho]
  exact ⟨Nat.zero_lt_one, hV x hx⟩

/-- The inputs with one or two writes are small inputs. -/
theorem OneOrTwoWrites.smallInput (h : OneOrTwoWrites V l) : SmallInput V 2 l := by
  rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hne, rfl⟩
  · exact smallInput_writes (by simp) (by simpa using hx) (by simp)
  · exact smallInput_writes (by simpa using hne) (by simp [hx, hy]) le_rfl

/--
**The number of states grows with the number of values.** Let a checker be correct for a level from
RA to SER on the inputs `OneSessionOneKey`. Let it keep its states on the inputs `OneOrTwoWrites V`
in `b` bits. Then `V ≤ 2 ^ (2 * b)`.

The code is for the inputs with one or two writes only. The correctness must also hold for these
inputs with one more transaction that reads.
-/
theorem value_bound_writes (hI : .ra ≤ I) (hC : C.Monitors I OneSessionOneKey)
    (hb : C.UsesBits (OneOrTwoWrites V) b) : V ≤ 2 ^ (2 * b) := by
  obtain ⟨enc, henc⟩ := hb
  have hone : ∀ x : Fin V, OneOrTwoWrites V (writes [x.val]) := fun x => Or.inl ⟨x, x.isLt, rfl⟩
  have htwo : ∀ x y : Fin V, x ≠ y → OneOrTwoWrites V (writes [x.val, y.val]) := fun x y hne =>
    Or.inr ⟨x, x.isLt, y, y.isLt, Fin.val_ne_of_ne hne, rfl⟩
  let code (x : Fin V) := (enc (C.run (writes [x.val])), enc (C.run (writes [x.val, x.val])))
  have hinj : Function.Injective code := by
    intro x y he
    by_contra hne
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    -- The states after one write are equal. Thus the states after a second write are equal.
    have e := henc _ _ (hone x) (hone y) e₁
    have ex : C.run (writes [x.val, x.val]) = C.run (writes [y.val, x.val]) :=
      run_append_of_run_eq e (writes [x.val])
    have ey : C.run (writes [x.val, y.val]) = C.run (writes [y.val, y.val]) :=
      run_append_of_run_eq e (writes [y.val])
    refine hC.run_ne_of_distinguishable (distinguishable_swap hI (Fin.val_ne_of_ne hne)) ?_
    refine henc _ _ (htwo x y hne) (htwo y x (Ne.symm hne)) ?_
    rw [ey, ← ex]
    exact e₂.symm
  simpa [Nat.two_mul, Nat.pow_add] using Fintype.card_le_of_injective code hinj

/--
The store checker keeps its states on the inputs `OneOrTwoWrites V` in `Nat.clog 2 V` bits. The
state after two writes is the state after the second write. Thus the hypotheses of
`value_bound_writes` can be true.
-/
theorem storeChecker_usesBits_writes (V : ℕ) :
    (storeChecker ℕ ℕ).UsesBits (OneOrTwoWrites V) (Nat.clog 2 V) := by
  have hrun : ∀ x y, (storeChecker ℕ ℕ).run (writes [x, y]) =
      (storeChecker ℕ ℕ).run (writes [y]) := fun x y => by
    simp [OnlineChecker.run, storeChecker, storeStep, writes, Txn.exec, runOps, stateOf]
  have hrep : ∀ l, OneOrTwoWrites V l →
      ∃ x : Fin V, (storeChecker ℕ ℕ).run l = (storeChecker ℕ ℕ).run (writes [x.val]) := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, -, y, hy, -, rfl⟩)
    · exact ⟨⟨x, hx⟩, rfl⟩
    · exact ⟨⟨y, hy⟩, hrun x y⟩
  obtain ⟨enc, henc⟩ := (storeChecker ℕ ℕ).usesBits_of_card_le (fun x : Fin V => writes [x.val])
    (b := Nat.clog 2 V) (by simpa using Nat.le_pow_clog (by decide) V)
  refine ⟨enc, fun l₁ l₂ h₁ h₂ h => ?_⟩
  obtain ⟨x, hx⟩ := hrep l₁ h₁
  obtain ⟨y, hy⟩ := hrep l₂ h₂
  rw [hx, hy] at h ⊢
  exact henc _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ h

/--
The bound of `value_bound_writes` for a code on the larger set `SmallInput V 2`.
This set contains the empty input. It contains inputs with reads if and only if `0 < V`.

The store checker keeps its states on this set in `Nat.clog 2 (V + 1) + 1` bits
(`storeChecker_usesBits`).
-/
theorem value_bound (hI : .ra ≤ I) (hC : C.Monitors I OneSessionOneKey)
    (hb : C.UsesBits (SmallInput V 2) b) : V ≤ 2 ^ (2 * b) :=
  value_bound_writes hI hC (hb.mono fun _ h => h.smallInput)

/--
**If the values have no bound, no number of bits is sufficient.** Let a checker be correct for a
level from RA to SER on the inputs `OneSessionOneKey`. Then no number of bits is sufficient for its
states on these inputs. This is also true for the inputs with at most two transactions and at most
two operations.
-/
theorem not_usesBits (hI : .ra ≤ I) (hC : C.Monitors I OneSessionOneKey) (b : ℕ) :
    ¬ C.UsesBits (fun l => OneSessionOneKey l ∧ l.length ≤ 2 ∧ (Params.ofTrace l).ops ≤ 2) b :=
  fun hb => Nat.not_succ_le_self _
    (value_bound (V := 2 ^ (2 * b) + 1) hI hC (hb.mono fun _ h => ⟨h.1, h.2.2⟩))

/-! ### The number of keys -/

/--
The input of the key family with the index `m`. The first transaction writes 0 to each key below
`N`. The second transaction writes 1 to the keys below `N` whose bit in `m` is `true`.
-/
def keyFamily (N m : ℕ) : List (Arrival ℕ ℕ) :=
  [writeFun (List.range N) fun _ => 0, writeFun ((List.range N).filter m.testBit) fun _ => 1]

theorem writeOnly_keyFamily (N m : ℕ) : WriteOnly (keyFamily N m) := by
  intro a ha
  simp only [keyFamily, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact ⟨rfl, writeFun_readsNothing _ _⟩

theorem key_lt_keyFamily (N m : ℕ) : ∀ a ∈ keyFamily N m, ∀ o ∈ a.txn.ops, o.key < N := by
  intro a ha o ho
  simp only [keyFamily, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
  · exact List.mem_range.mp hk
  · exact List.mem_range.mp (List.mem_filter.mp hk).1

theorem differentiated_keyFamily (N m : ℕ) : (ofTrace (keyFamily N m)).Differentiated := by
  refine differentiated_ofTrace_iff.mpr (List.pairwise_pair.mpr fun k v h h' => ?_)
  rw [lastWrite_writeFun] at h h'
  split at h <;> split at h' <;> cases h <;> cases h'

/-- Each input of the key family has at most `2 * N` operations. -/
theorem ops_keyFamily_le (N m : ℕ) : (Params.ofTrace (keyFamily N m)).ops ≤ 2 * N := by
  have h : ((List.range N).filter m.testBit).length ≤ N :=
    (List.length_filter_le _ _).trans_eq List.length_range
  have e : (Params.ofTrace (keyFamily N m)).ops = N + ((List.range N).filter m.testBit).length := by
    refine (numOps_ofTrace _).trans ?_
    simp [keyFamily, writeFun, Txn.size]
  omega

/-- Let `k < N`. After an input of the key family, the last value of key `k` is 1 if the bit `k` of
the index is `true`. If the bit is `false`, the last value is 0. -/
theorem applyAll_keyFamily (m : ℕ) (hk : k < N) :
    applyAll Store.empty ((keyFamily N m).map Arrival.txn) k =
      some (if m.testBit k then 1 else 0) := by
  simp only [keyFamily, List.map_cons, List.map_nil, applyAll, List.foldl_cons, List.foldl_nil,
    Txn.apply, lastWrite_writeFun, List.mem_filter, List.mem_range, hk, true_and]
  split <;> rfl

/-- Two inputs of the key family with different indices below `2 ^ N` are distinguishable for each
level from RA to SER. -/
theorem distinguishable_keyFamily (hI : .ra ≤ I) {m m' : ℕ} (hm : m < 2 ^ N) (hm' : m' < 2 ^ N)
    (hne : m ≠ m') : Distinguishable I OneSessionAnyKeys (keyFamily N m) (keyFamily N m') := by
  -- If the bit `k` is `false` only in the first index, a read of 0 from key `k` is sufficient.
  have key : ∀ {m m' k : ℕ}, k < N → m.testBit k = false → m'.testBit k = true →
      Distinguishable I OneSessionAnyKeys (keyFamily N m) (keyFamily N m') := by
    intro m m' k hk h h'
    refine Targets.distinguishable_mono (fun l hl => ⟨hl.1, 0, fun a ha => (hl.2 a ha).1⟩)
      (distinguishable_of_store (v := 0) hI (writeOnly_keyFamily _ _) (writeOnly_keyFamily _ _)
        (differentiated_keyFamily _ _) (differentiated_keyFamily _ _) (key_lt_keyFamily _ _)
        (key_lt_keyFamily _ _) hk ?_ ?_ ⟨_, List.mem_cons_self, ?_⟩)
    · rw [applyAll_keyFamily m hk, h]
      rfl
    · rw [applyAll_keyFamily m' hk, h']
      simp
    · rw [lastWrite_writeFun, ite_eq_left (List.mem_range.mpr hk)]
  obtain ⟨k, hk, hbit, -⟩ := exists_first_testBit_ne hm hm' hne
  cases h : m.testBit k with
  | false => exact key hk h (by simpa [h] using hbit)
  | true => exact distinguishable_symm (key hk (by simpa [h] using hbit) h)

/--
**Each level from RA to SER has the space lower bound if the keys have no bound.** The inputs are
writer-first and have one session. For each `N`, the proof uses the `2 ^ N` inputs `keyFamily N m`.
Each of these inputs has two transactions, keys below `N`, and at most `2 * N` operations.
-/
theorem spaceLowerBound_anyKeys_of_ra_le (hI : .ra ≤ I) :
    Targets.SpaceLowerBound I OneSessionAnyKeys := by
  refine ⟨2, fun N => ⟨fun m => keyFamily N m, fun m => ?_, fun m m' hne => ?_⟩⟩
  · exact (ops_keyFamily_le N m).trans (by omega)
  · exact distinguishable_keyFamily hI m.isLt m'.isLt fun h => hne (Fin.ext h)

/-- **Each level has the space lower bound** on writer-first inputs with one session and no bound
on the keys. -/
theorem spaceLowerBound_anyKeys (I : Level) : Targets.SpaceLowerBound I OneSessionAnyKeys := by
  by_cases hI : .ra ≤ I
  · exact spaceLowerBound_anyKeys_of_ra_le hI
  · obtain rfl : I = .rc := by cases I <;> first | rfl | exact absurd (by decide) hI
    exact spaceLowerBound_rc.mono fun _ h => ⟨h.1, h.singleSession⟩

/-! ### The number of keys and the number of values -/

/--
The input of the store family for the function `f`. It has `V` transactions. The transaction with
the position `j` writes the value `(f k + 1 + j) % V` to each key `k < K`. Thus each key below `K`
gets each value below `V` one time.

If `k < K` and `f k < V`, the last value of key `k` is `f k` (`applyAll_storeFamily`).
-/
def storeFamily (K V : ℕ) (f : ℕ → ℕ) : List (Arrival ℕ ℕ) :=
  (List.range V).map fun j => writeFun (List.range K) fun k => (f k + 1 + j) % V

variable {f : ℕ → ℕ}

theorem writeOnly_storeFamily : WriteOnly (storeFamily K V f) := by
  intro a ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl, writeFun_readsNothing _ _⟩

theorem boundedInput_storeFamily : BoundedInput K V (storeFamily K V f) := by
  intro a ha o ho
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
  exact ⟨List.mem_range.mp hk, Nat.mod_lt _ (Nat.zero_lt_of_lt (List.mem_range.mp hj))⟩

theorem differentiated_storeFamily : (ofTrace (storeFamily K V f)).Differentiated := by
  refine differentiated_ofTrace_iff.mpr (List.pairwise_map.mpr ?_)
  refine List.nodup_range.imp_of_mem fun {i j} hi hj hne k v h h' => hne ?_
  rw [lastWrite_writeFun] at h h'
  split at h
  · rw [ite_eq_left ‹_›] at h'
    have e : (f k + 1 + i) % V = (f k + 1 + j) % V := Option.some.inj (h.trans h'.symm)
    have e' : i % V = j % V := Nat.ModEq.add_left_cancel' (f k + 1) e
    rwa [Nat.mod_eq_of_lt (List.mem_range.mp hi), Nat.mod_eq_of_lt (List.mem_range.mp hj)] at e'
  · cases h

/-- Let `k < K` and `f k < V`. After the input of the store family for `f`, the last value of key
`k` is `f k`. -/
theorem applyAll_storeFamily (hk : k < K) (hf : f k < V) :
    applyAll Store.empty ((storeFamily K V f).map Arrival.txn) k = some (f k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hf)
  rw [storeFamily, List.range_succ, List.map_append, List.map_append, applyAll_append]
  change ((writeFun (List.range K) fun k => (f k + 1 + n) % (n + 1)).txn.lastWrite k).or _ = _
  rw [lastWrite_writeFun, ite_eq_left (List.mem_range.mpr hk), Option.some_or,
    show f k + 1 + n = f k + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hf]

/-- Let `k < K` and `f k < V`. Then the input of the store family for `f` has a writer for each
value `v < V` of key `k`. -/
theorem exists_writer_storeFamily (hk : k < K) (hf : f k < V) (hv : v < V) :
    ∃ a ∈ storeFamily K V f, a.txn.lastWrite k = some v := by
  refine ⟨_, List.mem_map_of_mem (List.mem_range.mpr
    (Nat.mod_lt (v + (V - 1 - f k)) (Nat.zero_lt_of_lt hv))), ?_⟩
  rw [lastWrite_writeFun, ite_eq_left (List.mem_range.mpr hk), Nat.add_mod_mod,
    show f k + 1 + (v + (V - 1 - f k)) = v + V by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-- A function on the keys below `K`, as a function on all keys. The value for the other keys
is 0. -/
def extendFun (f : Fin K → Fin V) (k : ℕ) : ℕ := if h : k < K then (f ⟨k, h⟩).val else 0

theorem extendFun_apply (f : Fin K → Fin V) (k : Fin K) : extendFun f k = f k := by
  simp [extendFun]

/-- Two different functions from the keys below `K` to the values below `V` give distinguishable
inputs of the store family. This is true for each level from RA to SER. -/
theorem distinguishable_storeFamily (hI : .ra ≤ I) {f g : Fin K → Fin V} (hne : f ≠ g) :
    Distinguishable I OneSessionAnyKeys (storeFamily K V (extendFun f))
      (storeFamily K V (extendFun g)) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hf : extendFun f k < V := by rw [extendFun_apply]; exact (f k).isLt
  have hg : extendFun g k < V := by rw [extendFun_apply]; exact (g k).isLt
  refine Targets.distinguishable_mono (fun l hl => ⟨hl.1, 0, fun a ha => (hl.2 a ha).1⟩)
    (distinguishable_of_store (v := (f k).val) hI writeOnly_storeFamily writeOnly_storeFamily
      differentiated_storeFamily differentiated_storeFamily
      (fun a ha o ho => (boundedInput_storeFamily a ha o ho).1)
      (fun a ha o ho => (boundedInput_storeFamily a ha o ho).1) k.isLt ?_ ?_
      (exists_writer_storeFamily k.isLt hg (f k).isLt))
  · rw [applyAll_storeFamily k.isLt hf, extendFun_apply]
  · rw [applyAll_storeFamily k.isLt hg, extendFun_apply]
    exact fun h => hk (Fin.ext (Option.some.inj h)).symm

/--
**A lower bound of `V ^ K` states on one family.** The family has one input `storeFamily K V f` for
each function `f` from the keys below `K` to the values below `V`. Let a checker be correct for a
level from RA to SER on the inputs `OneSessionAnyKeys`. Let it keep its states on the family in
`b` bits. Then `V ^ K ≤ 2 ^ b`.

The theorem counts states. It does not say that a state contains the store. The theorem
`exists_checker_same_state` in `SharedState.lean` gives a correct checker with one state for two
different stores.
-/
theorem pow_le_two_pow (hI : .ra ≤ I) (hC : C.Monitors I OneSessionAnyKeys)
    (hb : C.UsesBits (fun l => ∃ f : Fin K → Fin V, l = storeFamily K V (extendFun f)) b) :
    V ^ K ≤ 2 ^ b := by
  have h := hC.card_le_two_pow_of_distinguishable
    (fun f : Fin K → Fin V => storeFamily K V (extendFun f)) (fun f => ⟨f, rfl⟩)
    (fun f g hne => distinguishable_storeFamily hI hne) hb
  simpa using h

/--
**The number of bits for RA to SER on one session.** In the two parts, the checker is correct for a
level from RA to SER on all inputs `OneSessionAnyKeys`. The bits are for its states on the inputs
`BoundedInput K V`: the keys are below `K` and the values are below `V`.

* The store checker is correct and uses `K * Nat.clog 2 (V + 1) + 1` bits.
* Each correct checker needs `K * Nat.log 2 V` bits. The bound comes from the number of states on
  the store family (`pow_le_two_pow`).

The first part shows that the conditions of the second part can be true.
-/
theorem store_memory (hI : .ra ≤ I) (K V : ℕ) :
    ((storeChecker ℕ ℕ).Monitors I OneSessionAnyKeys ∧
      (storeChecker ℕ ℕ).UsesBits (BoundedInput K V) (K * Nat.clog 2 (V + 1) + 1)) ∧
      ∀ (C : OnlineChecker ℕ ℕ) (b : ℕ), C.Monitors I OneSessionAnyKeys →
        C.UsesBits (BoundedInput K V) b → K * Nat.log 2 V ≤ b := by
  refine ⟨⟨storeChecker_monitors_anyKeys hI, storeChecker_usesBits K V⟩, fun C b hC hb => ?_⟩
  have h := pow_le_two_pow (K := K) (V := V) hI hC (hb.mono fun l ⟨f, hl⟩ =>
    hl ▸ boundedInput_storeFamily)
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · simp
  · refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans ?_ h)
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hV.ne') K

end IsolationMonitoring.SingleSession
