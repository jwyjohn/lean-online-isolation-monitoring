module

public import IsolationMonitoring.Foundations.Counting
public import IsolationMonitoring.Monitoring.SingleSession.StoreChecker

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

`Complexity/Params.lean` defines `KeysBelow` and `inputOps`.
`Foundations/Counting.lean` gives the counting lemma `exists_hash`.

## Main statements

* `exists_value_of_distinguishable` finds a key with different values in the two stores.
* `card_le_of_distinguishable`: the bound for a family of inputs.
* `not_spaceLowerBound`: let the inputs be clean, with one session and keys below `K`. For each `K`,
  a level from RA to SER does not have the space lower bound on these inputs.
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open History OnlineChecker

variable {I : Level} {K : ℕ} {l₁ l₂ : List (Arrival ℕ ℕ)} {σ₁ σ₂ : Store ℕ ℕ}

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
