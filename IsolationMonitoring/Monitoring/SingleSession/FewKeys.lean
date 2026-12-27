module

public import IsolationMonitoring.Monitoring.SingleSession.StoreChecker
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Inputs with one session and a fixed range of keys

This file uses clean inputs with one session and keys below `K`. It shows that the levels from Read
Atomic to Serializability do not have the space lower bound on these inputs.

Let each input of a family have at most `m` operations. Let the inputs be distinguishable in
pairs, such that each extended input is clean and has one session and keys below `K`. Then the
family has at most `2 * (2 * m + 2) ^ K + 1` members (`card_le_of_distinguishable`). For a fixed
`K`, this number is a polynomial in `m`. The space lower bound needs an exponential number.

The condition "keys below `K`" is a fixed range of keys. The range is the same for all inputs. It
is not a bound on the number of different keys of one input. The file gives no count for inputs
that use different sets of at most `K` keys.

The file has no bound on the values. Thus the statement is about the number of inputs that are
distinguishable in pairs. It is not a bound in bits for one checker on all inputs.

## The proof

At most one input of the family has no possible serial execution: the store checker has the same
state after all these inputs. The proof counts this input separately.

Now let the serial execution of two different inputs of the family be possible. Then a key below
`K` has a last value after one input that it does not have after the other input. The other input
also writes this value to this key (`exists_value_of_distinguishable`).

The proof replaces each value by a hash with `2 * m + 1` possible results. For each operation of an
input, compare the value of the operation with the last value of its key. A hash is bad for the
input if two such values are different but have the same result. By `exists_hash`, a hash exists
that is bad for at most one half of the inputs with a possible serial execution. For the other
inputs with a possible serial execution, the hashes of the last values are different in pairs. Thus
the number of these other inputs is at most `(2 * m + 2) ^ K`.

## Main definitions

* `KeysBelow K l`: each key of the input `l` is less than `K`.
* `inputOps l`: the operations of the input `l`.

## Main statements

* `exists_hash`: let a finite set of pairs have two different values in each pair. For each
  `q > 0`, a hash with `q` results gives the same result for at most the fraction `1 / q` of the
  pairs.
* `card_le_of_distinguishable`: the bound for a family of inputs.
* `not_spaceLowerBound`: let the inputs be clean, with one session and keys below `K`. For each `K`,
  a level from RA to SER does not have the space lower bound on these inputs.
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open History OnlineChecker

/-! ### General lemmas

These definitions and lemmas do not depend on the number of sessions or on a family of inputs.
-/

/--
Let each member `e` of the finite set `E` have two different values `a e` and `b e`. For each
`q > 0`, a hash `c` with `q` results exists such that the two values have the same result for at
most `E.card / q` members.
-/
theorem exists_hash {ε : Type*} (E : Finset ε) (a b : ε → ℕ) (hab : ∀ e ∈ E, a e ≠ b e) {q : ℕ}
    (hq : 0 < q) :
    ∃ c : ℕ → Fin q, q * (E.filter fun e => c (a e) = c (b e)).card ≤ E.card := by
  -- Define the hash for one value after the other. The number `n` is the next value.
  have key : ∀ n : ℕ, ∃ c : ℕ → Fin q,
      q * (E.filter fun e => max (a e) (b e) < n ∧ c (a e) = c (b e)).card ≤
        (E.filter fun e => max (a e) (b e) < n).card := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => ⟨0, hq⟩, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      let F := E.filter fun e => max (a e) (b e) = n
      obtain ⟨t, ht⟩ : ∃ t : Fin q,
          q * (F.filter fun e => c (min (a e) (b e)) = t).card ≤ F.card := by
        by_contra hno
        have hlt : ∀ t : Fin q, F.card < q * (F.filter fun e => c (min (a e) (b e)) = t).card :=
          fun t => Nat.lt_of_not_le fun h => hno ⟨t, h⟩
        have hsum : F.card = ∑ t : Fin q, (F.filter fun e => c (min (a e) (b e)) = t).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
        have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin q)))
          ⟨⟨0, hq⟩, Finset.mem_univ _⟩ fun t _ => hlt t
        rw [← Finset.mul_sum, ← hsum] at h
        simp at h
      refine ⟨Function.update c n t, ?_⟩
      have h₁ : (E.filter fun e => max (a e) (b e) < n + 1 ∧
          Function.update c n t (a e) = Function.update c n t (b e)).card ≤
            (E.filter fun e => max (a e) (b e) < n ∧ c (a e) = c (b e)).card +
              (F.filter fun e => c (min (a e) (b e)) = t).card := by
        classical
        refine le_trans (Finset.card_le_card fun e he => ?_) (Finset.card_union_le _ _)
        obtain ⟨heE, hlt, heq⟩ := Finset.mem_filter.mp he
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | hmax
        · have ha : a e ≠ n := by omega
          have hb : b e ≠ n := by omega
          rw [Function.update_of_ne ha, Function.update_of_ne hb] at heq
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hlt, heq⟩)
        · refine Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hmax⟩, ?_⟩)
          have hne := hab e heE
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · obtain rfl : b e = n := by omega
            rw [Function.update_self, Function.update_of_ne hne] at heq
            rw [Nat.min_eq_left h.le]
            exact heq
          · obtain rfl : a e = n := by omega
            rw [Function.update_self, Function.update_of_ne hne.symm] at heq
            rw [Nat.min_eq_right h.le]
            exact heq.symm
      have h₂ : (E.filter fun e => max (a e) (b e) < n + 1).card =
          (E.filter fun e => max (a e) (b e) < n).card + F.card := by
        classical
        rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
        · refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
          omega
        · refine Finset.disjoint_filter.mpr fun e _ h h' => ?_
          omega
      calc _ ≤ q * _ := Nat.mul_le_mul_left q h₁
        _ ≤ _ := by rw [Nat.mul_add, h₂]; exact Nat.add_le_add hc ht
  obtain ⟨c, hc⟩ := key (E.sup (fun e => max (a e) (b e)) + 1)
  have hall : ∀ e ∈ E, max (a e) (b e) < E.sup (fun e => max (a e) (b e)) + 1 := fun e he =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun e => max (a e) (b e)) he)
  refine ⟨c, ?_⟩
  rw [Finset.filter_true_of_mem hall] at hc
  refine le_trans (Nat.mul_le_mul_left q (Finset.card_le_card fun e he => ?_)) hc
  obtain ⟨heE, heq⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heE, hall e heE, heq⟩

/-- For each `c` and `K`, a number `N` exists such that `2 ^ N` is larger than this polynomial
in `N`. -/
theorem exists_pow_lt_two_pow (c K : ℕ) : ∃ N : ℕ, 2 * (2 * (c * (N + 1)) + 2) ^ K + 1 < 2 ^ N := by
  -- A number `s` exists such that `2 ^ s` is larger than a linear function of `s`.
  obtain ⟨s, hs⟩ : ∃ s, (2 * c + 2 + s) * K + 3 ≤ 2 ^ s := by
    obtain ⟨d, hd⟩ : ∃ d, d = (2 * c + 2) * K := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = 2 * K + d + 3 := ⟨_, rfl⟩
    have h₁ : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    have h₂ : (t + 1) * (t + 1) ≤ 2 ^ (2 * t) := by
      rw [Nat.two_mul, Nat.pow_add]
      exact Nat.mul_le_mul h₁ h₁
    refine ⟨2 * t, le_trans ?_ h₂⟩
    calc (2 * c + 2 + 2 * t) * K + 3 = t * (2 * K) + (d + 3) := by rw [hd]; ring
      _ ≤ t * (2 * K) + t * 1 := by omega
      _ = t * (2 * K + 1) := (Nat.mul_add _ _ _).symm
      _ ≤ (t + 1) * (t + 1) := Nat.mul_le_mul (Nat.le_succ t) (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = 2 ^ s := ⟨2 ^ s - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hbase : 2 * (c * (M + 1)) + 2 ≤ 2 ^ (2 * c + 2 + s) := by
    have h : 2 * c + 2 ≤ 2 ^ (2 * c + 2) := Nat.lt_two_pow_self.le
    rw [Nat.pow_add, ← hM]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h)
    calc 2 * (c * (M + 1)) + 2 ≤ 2 * (c * (M + 1)) + 2 * (M + 1) := by omega
      _ = (2 * c + 2) * (M + 1) := by ring
  have hpow : (2 * (c * (M + 1)) + 2) ^ K ≤ 2 ^ ((2 * c + 2 + s) * K) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hbase K
  have hone : 1 ≤ 2 ^ ((2 * c + 2 + s) * K) := Nat.one_le_two_pow
  refine ⟨M, ?_⟩
  calc 2 * (2 * (c * (M + 1)) + 2) ^ K + 1
      < 2 ^ ((2 * c + 2 + s) * K + 2) := by rw [Nat.pow_add]; omega
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)

/--
Each key of the input is less than `K`. This is a fixed range of keys. It is not a bound on the
number of different keys of the input.
-/
def KeysBelow (K : ℕ) (l : List (Arrival ℕ ℕ)) : Prop := ∀ a ∈ l, ∀ o ∈ a.txn.ops, o.key < K

/-- The operations of the input, in arrival order. -/
def inputOps (l : List (Arrival ℕ ℕ)) : List (Op ℕ ℕ) := l.flatMap fun a => a.txn.ops

/-- For each input, a number `K` exists such that the keys are below `K`. -/
theorem exists_keysBelow (l : List (Arrival ℕ ℕ)) : ∃ K, KeysBelow K l :=
  ⟨((inputOps l).map Op.key).sum + 1, fun a ha _ ho => Nat.lt_succ_of_le (List.le_sum_of_mem
    (List.mem_map_of_mem (f := Op.key) (List.mem_flatMap.mpr ⟨a, ha, ho⟩)))⟩

/-- The number of operations of the input. -/
theorem length_inputOps (l : List (Arrival ℕ ℕ)) :
    (inputOps l).length = (Params.ofTrace l).ops := by
  refine Eq.trans ?_ (numOps_ofTrace l).symm
  simp [inputOps, List.length_flatMap, Txn.size]

variable {I : Level} {K : ℕ} {l₁ l₂ w : List (Arrival ℕ ℕ)} {σ₁ σ₂ : Store ℕ ℕ}

/--
A key with different values in two stores. The theorem has these conditions.

* The history of `l₁ ++ w` is differentiated.
* In the history of `l₂ ++ w`, each external read has a writer.
* Each key of `w` is less than `K`.
* The serial execution of `l₁` is possible, and it gives the store `σ₁`.
* The serial execution of `w` is possible from `σ₁` and not possible from `σ₂`.

Then a key below `K` has a value in `σ₁` that it does not have in `σ₂`. The input `l₂` writes this
value to this key. The theorem has no condition on the relation between `σ₂` and `l₂`.
-/
theorem exists_value_of_execAll (hd : (ofTrace (l₁ ++ w)).Differentiated)
    (hr : (ofTrace (l₂ ++ w)).ReadsResolved) (hk : KeysBelow K w)
    (h₁ : execAll Store.empty (l₁.map Arrival.txn) = some σ₁)
    (hw₁ : (execAll σ₁ (w.map Arrival.txn)).isSome)
    (hw₂ : ¬ (execAll σ₂ (w.map Arrival.txn)).isSome) :
    ∃ k < K, ∃ v, σ₁ k = some v ∧ σ₂ k ≠ some v ∧ Op.write k v ∈ inputOps l₂ := by
  rw [execAll_map_isSome_iff] at hw₁ hw₂
  obtain ⟨p₁, a, p₂, hsplit, hfail⟩ : ∃ p₁ a p₂, w = p₁ ++ a :: p₂ ∧ ¬ (a.txn.IntConsistent ∧
      ∀ kv ∈ a.txn.extReads, applyAll σ₂ (p₁.map Arrival.txn) kv.1 = some kv.2) := by
    by_contra hno
    exact hw₂ fun p₁ a p₂ hsplit => by_contra fun hf => hno ⟨p₁, a, p₂, hsplit, hf⟩
  obtain ⟨hic, hreads⟩ := hw₁ p₁ a p₂ hsplit
  obtain ⟨⟨k, v⟩, hkv, hne⟩ : ∃ kv ∈ a.txn.extReads,
      applyAll σ₂ (p₁.map Arrival.txn) kv.1 ≠ some kv.2 := by
    by_contra hno
    exact hfail ⟨hic, fun kv hkv => by_contra fun hf => hno ⟨kv, hkv, hf⟩⟩
  have heq := hreads (k, v) hkv
  have haw : a ∈ w := by rw [hsplit]; simp
  simp only at heq hne
  rw [applyAll_eq_or] at heq hne
  have hσ : σ₁ k = some v ∧ σ₂ k ≠ some v := by
    cases hX : applyAll Store.empty (p₁.map Arrival.txn) k with
    | none =>
      rw [hX, Option.none_or] at heq hne
      exact ⟨heq, hne⟩
    | some x =>
      rw [hX, Option.some_or] at heq hne
      exact absurd heq hne
  refine ⟨k, hk a haw _ (mem_ops_of_mem_extReads hkv), v, hσ.1, hσ.2, ?_⟩
  obtain ⟨x, hx, hxv⟩ :=
    readsResolved_ofTrace_iff.mp hr a (List.mem_append_right l₂ haw) (k, v) hkv
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_flatMap.mpr ⟨x, hx, mem_ops_of_lastWrite hxv⟩
  · exfalso
    have hσ₁ := hσ.1
    rw [eq_applyAll_of_execAll h₁] at hσ₁
    obtain ⟨q₁, y, q₂, hq, hyv, -⟩ := exists_split_of_applyAll Arrival.txn l₁ hσ₁
    have hy : y ∈ l₁ := by rw [hq]; simp
    exact (List.pairwise_append.mp (differentiated_ofTrace_iff.mp hd)).2.2 y hy x hx k v hyv hxv

/-! ### Two distinguishable inputs -/

/--
Let two inputs be distinguishable for a level from RA to SER. Let each extended input be clean, with
one session and keys below `K`. Let the serial execution of each input be possible, with the stores
`σ₁` and `σ₂`.

Then a key below `K` has a value in one of the two stores that it does not have in the other store.
The input of the other store writes this value to this key.
-/
theorem exists_value_of_distinguishable (hI : .ra ≤ I)
    (hd : Distinguishable I (fun l => Targets.Clean l ∧ SingleSession l ∧ KeysBelow K l) l₁ l₂)
    (h₁ : execAll Store.empty (l₁.map Arrival.txn) = some σ₁)
    (h₂ : execAll Store.empty (l₂.map Arrival.txn) = some σ₂) :
    (∃ k < K, ∃ v, σ₁ k = some v ∧ σ₂ k ≠ some v ∧ Op.write k v ∈ inputOps l₂) ∨
      ∃ k < K, ∃ v, σ₂ k = some v ∧ σ₁ k ≠ some v ∧ Op.write k v ∈ inputOps l₁ := by
  obtain ⟨w, ⟨hc₁, hs₁, hk⟩, ⟨hc₂, hs₂, -⟩, hne⟩ := hd
  obtain ⟨hd₁, hwf₁⟩ := Targets.clean_iff.mp hc₁
  obtain ⟨hd₂, hwf₂⟩ := Targets.clean_iff.mp hc₂
  have hkw : KeysBelow K w := fun a ha => hk a (List.mem_append_right _ ha)
  rw [sat_iff_execAll hs₁ hd₁ hwf₁ hI, sat_iff_execAll hs₂ hd₂ hwf₂ hI, List.map_append,
    List.map_append, execAll_append, execAll_append, h₁, h₂, Option.bind_some,
    Option.bind_some] at hne
  by_cases hw₁ : (execAll σ₁ (w.map Arrival.txn)).isSome
  · exact Or.inl (exists_value_of_execAll hd₁ hwf₂.2 hkw h₁ hw₁ fun h => hne (iff_of_true hw₁ h))
  · exact Or.inr (exists_value_of_execAll hd₂ hwf₁.2 hkw h₂
      (by_contra fun h => hne (iff_of_false hw₁ h)) hw₁)

/-! ### The count -/

/--
**A level from RA to SER has few distinguishable inputs.** Let each input of a family have at most
`m` operations. Let the inputs be distinguishable in pairs, such that each extended input is clean
and has one session and keys below `K`. Then the family has at most `2 * (2 * m + 2) ^ K + 1`
members.
-/
theorem card_le_of_distinguishable (hI : .ra ≤ I) {n m : ℕ} (u : Fin n → List (Arrival ℕ ℕ))
    (hops : ∀ i, (Params.ofTrace (u i)).ops ≤ m)
    (hu : ∀ i j, i ≠ j → Distinguishable I
      (fun l => Targets.Clean l ∧ SingleSession l ∧ KeysBelow K l) (u i) (u j)) :
    n ≤ 2 * (2 * m + 2) ^ K + 1 := by
  let res : Fin n → Option (Store ℕ ℕ) := fun i => execAll Store.empty ((u i).map Arrival.txn)
  let σ : Fin n → Store ℕ ℕ := fun i => (res i).getD Store.empty
  let G : Finset (Fin n) := Finset.univ.filter fun i => (res i).isSome
  have hσ : ∀ i ∈ G, res i = some (σ i) := by
    intro i hi
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    simp only [σ, hτ, Option.getD_some]
  -- At most one member of the family is a violation.
  have hviol : (Finset.univ.filter fun i => ¬ (res i).isSome).card ≤ 1 := by
    have hmon : (storeChecker ℕ ℕ).Monitors I
        fun l => Targets.Clean l ∧ SingleSession l ∧ KeysBelow K l :=
      (storeChecker_monitors hI).mono fun _ h => ⟨h.1, h.2.1⟩
    refine Finset.card_le_one.mpr fun i hi j hj => by_contra fun hij => ?_
    refine hmon.run_ne_of_distinguishable (hu i j hij) ?_
    have hi' : res i = none := by simpa using hi
    have hj' : res j = none := by simpa using hj
    rw [run_storeChecker, run_storeChecker]
    exact congrArg stateOf (hi'.trans hj'.symm)
  -- The pair `(i, p)` is the operation with position `p` of the input `i`. Its first value is the
  -- last value of the key of the operation. Its second value is the value of the operation.
  let a : Fin n × Fin m → ℕ := fun e =>
    ((inputOps (u e.1))[e.2.val]?).elim 0 fun o => (σ e.1 o.key).getD 0
  let b : Fin n × Fin m → ℕ := fun e => ((inputOps (u e.1))[e.2.val]?).elim 0 Op.val
  let E : Finset (Fin n × Fin m) := (G ×ˢ Finset.univ).filter fun e => a e ≠ b e
  have hE : E.card ≤ G.card * m :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product]; simp)
  obtain ⟨c, hc⟩ := exists_hash E a b (fun e he => (Finset.mem_filter.mp he).2)
    (q := 2 * m + 1) (Nat.succ_pos _)
  let good : Fin n → Prop := fun i => ∀ p : Fin m, a (i, p) ≠ b (i, p) → c (a (i, p)) ≠ c (b (i, p))
  classical
  -- The hash is bad for one half or less of the inputs.
  have hbad : 2 * (G.filter fun i => ¬ good i).card ≤ G.card := by
    have h₁ : (G.filter fun i => ¬ good i).card ≤ (E.filter fun e => c (a e) = c (b e)).card := by
      refine le_trans (Finset.card_le_card fun i hi => ?_) (Finset.card_image_le (f := Prod.fst))
      obtain ⟨hiG, hi⟩ := Finset.mem_filter.mp hi
      obtain ⟨p, hp⟩ := Classical.not_forall.mp hi
      obtain ⟨hne, heq⟩ := Classical.not_imp.mp hp
      exact Finset.mem_image.mpr ⟨(i, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hiG, Finset.mem_univ _⟩, hne⟩, not_not.mp heq⟩, rfl⟩
    have h₂ := (Nat.mul_le_mul_left (2 * m + 1) h₁).trans (hc.trans hE)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    · refine Nat.le_of_mul_le_mul_right ?_ hm
      nlinarith
  -- For the other inputs, the hashes of the last values are different in pairs.
  have hgood : (G.filter good).card ≤ (2 * m + 2) ^ K := by
    let code : Fin n → Fin K → Option (Fin (2 * m + 1)) := fun i k => (σ i k).map c
    have hne : ∀ i j, good j → code i = code j → ∀ k < K, ∀ v, σ i k = some v →
        σ j k ≠ some v → Op.write k v ∉ inputOps (u j) := by
      intro i j hj hcode k hk v hi hjv hmem
      have hk' := congrFun hcode ⟨k, hk⟩
      simp only [code, hi, Option.map_some] at hk'
      obtain ⟨v', hv', hcv⟩ := Option.map_eq_some_iff.mp hk'.symm
      obtain ⟨p, hp⟩ := List.getElem?_of_mem hmem
      have hpm : p < m := (List.getElem?_eq_some_iff.mp hp).1.trans_le
        ((length_inputOps _).trans_le (hops j))
      have ha : a (j, ⟨p, hpm⟩) = v' := by simp [a, hp, hv']
      have hb : b (j, ⟨p, hpm⟩) = v := by simp [b, hp]
      refine hj ⟨p, hpm⟩ ?_ ?_
      · rw [ha, hb]
        exact fun e => hjv (e ▸ hv')
      · rw [ha, hb, hcv]
    have hinj : Set.InjOn code (G.filter good) := by
      intro i hi j hj hcode
      by_contra hij
      obtain ⟨hiG, hi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjG, hj⟩ := Finset.mem_filter.mp hj
      rcases exists_value_of_distinguishable hI (hu i j hij) (hσ i hiG) (hσ j hjG) with
        ⟨k, hk, v, h₁, h₂, h₃⟩ | ⟨k, hk, v, h₁, h₂, h₃⟩
      · exact hne i j hj hcode k hk v h₁ h₂ h₃
      · exact hne j i hi hcode.symm k hk v h₁ h₂ h₃
    have h := Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _) hinj
    simpa using h
  have hG := Finset.card_filter_add_card_filter_not (s := G) good
  have hall := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun i => (res i).isSome
  rw [Finset.card_univ, Fintype.card_fin] at hall
  have hGdef : G.card = (Finset.univ.filter fun i => (res i).isSome).card := rfl
  omega

/--
**With a fixed range of keys, a level from RA to SER does not have the space lower bound.** The
inputs are clean and have one session and keys below `K`. The number `K` is the same for all
inputs. The values have no bound.
-/
theorem not_spaceLowerBound (hI : .ra ≤ I) (K : ℕ) : ¬ Targets.SpaceLowerBound I
    fun l => Targets.Clean l ∧ SingleSession l ∧ KeysBelow K l := by
  rintro ⟨c, hc⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_two_pow c K
  obtain ⟨u, hops, hu⟩ := hc N
  exact absurd (card_le_of_distinguishable hI u hops hu) (Nat.not_le.mpr hN)

end IsolationMonitoring.SingleSession
