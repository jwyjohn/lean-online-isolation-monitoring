module

public import IsolationMonitoring.Monitoring.Incremental.Total
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Families of inputs with a quadratic number of queries

The incremental checker with the rule `fullRule` can make a quadratic number of queries on an input
that satisfies the level. This file gives two families of writer-first inputs that show this.

* `rectangle m` is for RA and CC. It has `3 * m` transactions with one operation each. It satisfies
  each level. For `1 ≤ m`, it has one key and two sessions.
* `denseRC m` is for RC. It has `m` writers and one transaction that reads all values. It has
  `2 * m` operations. For `2 ≤ m`, it has one key and two sessions, and it satisfies RC and no other
  level.

The family for RC has one large transaction. Let the input satisfy `prefixResolved`, and let the
number of external reads in each transaction have a fixed bound. Then the total for RC is linear in
the number of transactions (`Incremental.totalQueries_rc_le`).

## Main definitions

* `Incremental.rectangle m`, `Incremental.denseRC m`: the two families.

## Main statements

Each total is for the rule `fullRule` of the level, and for each implementation of the queries. The
subtraction is the subtraction of `ℕ`.

* `Incremental.rectangle_writerFirst`, `Incremental.rectangle_sat`: the input `rectangle m` is
  writer-first and satisfies each level.
* `Incremental.totalQueries_rectangle_ra`, `Incremental.totalQueries_rectangle_cc`: the exact
  totals `2 * m ^ 2 + 4 * m - 2` for RA and `3 * m ^ 2 + 3 * m - 2` for CC, for each `m`.
* `Incremental.denseRC_writerFirst`, `Incremental.denseRC_sat_iff`: the input `denseRC m` is
  writer-first, and it satisfies the level `I` if and only if `I = rc` or `m ≤ 1`.
* `Incremental.totalQueries_denseRC`: the exact total `m ^ 2 + m - 1` for RC and `2 ≤ m`.
* `Incremental.le_totalQueries_rectangle`, `Incremental.le_totalQueries_denseRC`: the quadratic
  lower bounds `2 * m ^ 2` for RA and CC, and `m * (m - 1)` for RC, for each `m`.
* `Incremental.no_linear_bound`: **no linear bound.** For RC, RA, and CC, no constant `c` bounds
  the total by `c * (ops + 1)` on all writer-first inputs that satisfy the level. The keys and the
  values are natural numbers.
* `Incremental.no_linear_bound_of_size_one`: for RA and CC, this is also true for the inputs with
  one operation in each transaction.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation

/-! ### General lemmas -/

/-- The number of pairs `(i, j)` with `j ∈ s` and `i < f j` is the sum of `f j` for `j ∈ s`. -/
theorem ncard_pairs_below (s : Finset ℕ) (f : ℕ → ℕ) :
    {p : ℕ × ℕ | p.2 ∈ s ∧ p.1 < f p.2}.ncard = ∑ j ∈ s, f j := by
  have himg : {p : ℕ × ℕ | p.2 ∈ s ∧ p.1 < f p.2} =
      (fun x : (_ : ℕ) × ℕ => (x.2, x.1)) '' (s.sigma fun j => Finset.range (f j)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, Finset.mem_sigma,
      Finset.mem_range]
    constructor
    · exact fun h => ⟨⟨j, i⟩, h, rfl⟩
    · rintro ⟨⟨j', i'⟩, h, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact h
  have hinj : Function.Injective fun x : (_ : ℕ) × ℕ => (x.2, x.1) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_sigma]
  simp

section Inferred

variable {τ κ : Type*} {H : AbsHistory τ κ} {t₁ t₂ : τ}

/-- The inferred edges of RA do not depend on the index of the read. -/
theorem inferred_ra_iff : H.inferred Level.ra.premise t₂ t₁ ↔
    ∃ t₃ k, H.wrK k t₁ t₃ ∧ t₂ ≠ t₁ ∧ H.Writes t₂ k ∧ H.rel t₂ t₃ := by
  constructor
  · rintro ⟨t₃, j, k, hj, hne, hw, hp⟩
    exact ⟨t₃, k, List.mem_of_getElem? hj, hne, hw, hp⟩
  · rintro ⟨t₃, k, hk, hne, hw, hp⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
    exact ⟨t₃, j, k, hj, hne, hw, hp⟩

/-- The inferred edges of CC do not depend on the index of the read. -/
theorem inferred_cc_iff : H.inferred Level.cc.premise t₂ t₁ ↔
    ∃ t₃ k, H.wrK k t₁ t₃ ∧ t₂ ≠ t₁ ∧ H.Writes t₂ k ∧ TransGen H.rel t₂ t₃ := by
  constructor
  · rintro ⟨t₃, j, k, hj, hne, hw, hp⟩
    exact ⟨t₃, k, List.mem_of_getElem? hj, hne, hw, hp⟩
  · rintro ⟨t₃, k, hk, hne, hw, hp⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
    exact ⟨t₃, j, k, hj, hne, hw, hp⟩

end Inferred

/-! ### Transactions with one operation on one key -/

/-- The arrival in session `s` that writes the value `v` to key 0. -/
def writeArrival (s v : ℕ) : Arrival ℕ ℕ := ⟨s, ⟨[.write 0 v]⟩⟩

/-- The arrival in session `s` that reads the value `v` of key 0. -/
def readArrival (s v : ℕ) : Arrival ℕ ℕ := ⟨s, ⟨[.read 0 v]⟩⟩

@[simp] theorem sid_writeArrival (s v : ℕ) : (writeArrival s v).sid = s := rfl
@[simp] theorem sid_readArrival (s v : ℕ) : (readArrival s v).sid = s := rfl
@[simp] theorem size_writeArrival (s v : ℕ) : (writeArrival s v).txn.size = 1 := rfl
@[simp] theorem size_readArrival (s v : ℕ) : (readArrival s v).txn.size = 1 := rfl
@[simp] theorem extReads_writeArrival (s v : ℕ) : (writeArrival s v).txn.extReads = [] := rfl
@[simp] theorem extReads_readArrival (s v : ℕ) : (readArrival s v).txn.extReads = [(0, v)] := rfl
@[simp] theorem writes_readArrival (s v k : ℕ) : ¬ (readArrival s v).txn.Writes k :=
  List.not_mem_nil
@[simp] theorem writes_writeArrival (s v k : ℕ) : (writeArrival s v).txn.Writes k ↔ k = 0 :=
  List.mem_singleton
theorem intConsistent_writeArrival (s v : ℕ) : (writeArrival s v).txn.IntConsistent := rfl
theorem intConsistent_readArrival (s v : ℕ) : (readArrival s v).txn.IntConsistent := rfl

@[simp] theorem lastWrite_writeArrival {s v k x : ℕ} :
    (writeArrival s v).txn.lastWrite k = some x ↔ k = 0 ∧ v = x := by
  simp only [Txn.lastWrite, writeArrival, Txn.bufAux, Function.update_apply]
  split <;> simp_all

@[simp] theorem lastWrite_readArrival (s v k : ℕ) : (readArrival s v).txn.lastWrite k = none := rfl

/-! ### The family for RA and CC -/

/-- The arrival with the index `i` of the input `rectangle m`, for `i < 3 * m`. The input does not
use the values for a larger `i`. -/
def rectangleArrival (m i : ℕ) : Arrival ℕ ℕ :=
  if i < m then writeArrival 0 (i + 1)
  else if i < 2 * m then writeArrival 1 (i + 1)
  else readArrival 0 (i - m + 1)

/--
The family for RA and CC. It has `3 * m` transactions with one operation each. All operations are on
key 0:

* first, session 0 writes the values `1` to `m`;
* then session 1 writes the values `m + 1` to `2 * m`;
* then session 0 reads the values `m + 1` to `2 * m`, in the order of the writes.

For `1 ≤ m`, the input has one key and two sessions. For `m = 0`, the input is empty.

At RA, each of the `m` readers gives an inferred edge from each of the `m` writers of session 0. The
edge goes to the writer that the reader reads.
-/
def rectangle (m : ℕ) : List (Arrival ℕ ℕ) := (List.range (3 * m)).map (rectangleArrival m)

section Rectangle

variable {m i j k : ℕ}

@[simp] theorem length_rectangle (m : ℕ) : (rectangle m).length = 3 * m := by simp [rectangle]

theorem getElem?_rectangle {a : Arrival ℕ ℕ} :
    (rectangle m)[i]? = some a ↔ i < 3 * m ∧ rectangleArrival m i = a := by
  simp [rectangle, List.getElem?_eq_some_iff]

theorem getElem?_rectangle_of_lt (h : i < 3 * m) :
    (rectangle m)[i]? = some (rectangleArrival m i) := getElem?_rectangle.mpr ⟨h, rfl⟩

theorem lastWrite_rectangleArrival {x : ℕ} :
    (rectangleArrival m i).txn.lastWrite k = some x ↔ i < 2 * m ∧ k = 0 ∧ x = i + 1 := by
  unfold rectangleArrival
  split
  · rw [lastWrite_writeArrival]
    omega
  · split
    · rw [lastWrite_writeArrival]
      omega
    · simp only [lastWrite_readArrival, reduceCtorEq, false_iff]
      omega

theorem writes_rectangleArrival :
    (rectangleArrival m i).txn.Writes k ↔ i < 2 * m ∧ k = 0 := by
  unfold rectangleArrival
  split
  · rw [writes_writeArrival]
    omega
  · split
    · rw [writes_writeArrival]
      omega
    · simp only [writes_readArrival, false_iff]
      omega

theorem mem_extReads_rectangleArrival {x : ℕ} :
    (k, x) ∈ (rectangleArrival m i).txn.extReads ↔ 2 * m ≤ i ∧ k = 0 ∧ x = i - m + 1 := by
  unfold rectangleArrival
  split
  · simp only [extReads_writeArrival, List.not_mem_nil, false_iff]
    omega
  · split
    · simp only [extReads_writeArrival, List.not_mem_nil, false_iff]
      omega
    · simp only [extReads_readArrival, List.mem_singleton, Prod.mk.injEq]
      omega

theorem sid_rectangleArrival :
    (rectangleArrival m i).sid = if m ≤ i ∧ i < 2 * m then 1 else 0 := by
  unfold rectangleArrival
  split
  · rw [ite_eq_right (by omega)]
    rfl
  · split
    · rw [ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right (by omega)]
      rfl

/-- The input `rectangle m` is writer-first. -/
theorem rectangle_writerFirst (m : ℕ) : Admissible.writerFirst (rectangle m) := by
  refine writerFirst_iff_getElem?.mpr ⟨?_, ?_, ?_⟩
  · intro i j a b hij ha hb k x hx hy
    obtain ⟨-, rfl⟩ := getElem?_rectangle.mp ha
    obtain ⟨-, rfl⟩ := getElem?_rectangle.mp hb
    have h₁ := lastWrite_rectangleArrival.mp hx
    have h₂ := lastWrite_rectangleArrival.mp hy
    omega
  · intro i a ha
    obtain ⟨-, rfl⟩ := getElem?_rectangle.mp ha
    unfold rectangleArrival
    split
    · exact intConsistent_writeArrival _ _
    · split
      · exact intConsistent_writeArrival _ _
      · exact intConsistent_readArrival _ _
  · rintro j b hb ⟨k, x⟩ hkx
    obtain ⟨hj, rfl⟩ := getElem?_rectangle.mp hb
    obtain ⟨h₁, h₂, h₃⟩ := mem_extReads_rectangleArrival.mp hkx
    exact ⟨j - m, by omega, _, getElem?_rectangle_of_lt (by omega),
      lastWrite_rectangleArrival.mpr ⟨by omega, h₂, by omega⟩⟩

theorem rectangle_differentiated (m : ℕ) : (ofTrace (rectangle m)).Differentiated :=
  (rectangle_writerFirst m).differentiated

theorem rectangle_wrK_iff (hi : i < 3 * m) (hj : j < 3 * m) :
    (ofTrace (rectangle m)).toAbs.wrK k (arrivalId (rectangle m) i) (arrivalId (rectangle m) j) ↔
      k = 0 ∧ m ≤ i ∧ j = i + m := by
  rw [wrK_arrivalId_iff (rectangle_differentiated m) (getElem?_rectangle_of_lt hi)
    (getElem?_rectangle_of_lt hj)]
  simp only [mem_extReads_rectangleArrival, lastWrite_rectangleArrival]
  constructor
  · rintro ⟨x, h₁, h₂⟩
    omega
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨i + 1, by omega, by omega⟩

theorem rectangle_wr_iff (hi : i < 3 * m) (hj : j < 3 * m) :
    (ofTrace (rectangle m)).toAbs.wr (arrivalId (rectangle m) i) (arrivalId (rectangle m) j) ↔
      m ≤ i ∧ j = i + m := by
  simp only [AbsHistory.wr_iff, rectangle_wrK_iff hi hj, exists_eq_left]

theorem rectangle_so_iff (hi : i < 3 * m) (hj : j < 3 * m) :
    (ofTrace (rectangle m)).so (arrivalId (rectangle m) i) (arrivalId (rectangle m) j) ↔
      i < j ∧ (m ≤ i ∧ i < 2 * m ↔ m ≤ j ∧ j < 2 * m) := by
  rw [so_arrivalId_iff (getElem?_rectangle_of_lt hi) (getElem?_rectangle_of_lt hj),
    sid_rectangleArrival, sid_rectangleArrival]
  refine and_congr_right fun _ => ?_
  split <;> split <;> omega

theorem rectangle_writes_iff (hi : i < 3 * m) :
    (ofTrace (rectangle m)).toAbs.Writes (arrivalId (rectangle m) i) k ↔ i < 2 * m ∧ k = 0 := by
  rw [writes_arrivalId_iff (getElem?_rectangle_of_lt hi), writes_rectangleArrival]

/-- The position of the transaction with the arrival position `i < 3 * m` in a serial order of
`rectangle m`. First come the writers of session 0. Then each writer of session 1 comes directly
before its reader. -/
def rectangleRank (m i : ℕ) : ℕ :=
  if i < m then i else if i < 2 * m then 2 * i - m else 2 * i - 3 * m + 1

theorem rectangleRank_inj (hi : i < 3 * m) (hj : j < 3 * m)
    (h : rectangleRank m i = rectangleRank m j) : i = j := by
  unfold rectangleRank at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem rectangleRank_lt_of_rel (hi : i < 3 * m) (hj : j < 3 * m)
    (h : (ofTrace (rectangle m)).toAbs.rel (arrivalId (rectangle m) i)
      (arrivalId (rectangle m) j)) : rectangleRank m i < rectangleRank m j := by
  have h' : (i < j ∧ (m ≤ i ∧ i < 2 * m ↔ m ≤ j ∧ j < 2 * m)) ∨ (m ≤ i ∧ j = i + m) :=
    h.imp (rectangle_so_iff hi hj).mp (rectangle_wr_iff hi hj).mp
  unfold rectangleRank
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- The input `rectangle m` satisfies each level, also SER. -/
theorem rectangle_sat (m : ℕ) (I : Level) : ofTrace (rectangle m) ⊨ I := by
  have hser : ofTrace (rectangle m) ⊨ .ser := by
    have hpos : ∀ {i}, i < 3 * m → arrivalPos (rectangle m) (arrivalId (rectangle m) i) = i :=
      fun hi => arrivalPos_arrivalId (by simpa using hi)
    have hex : ∀ {t}, t ∈ ofTrace (rectangle m) → ∃ i < 3 * m, t = arrivalId (rectangle m) i :=
      fun ht => by simpa using exists_arrivalId ht
    refine sat_ser_of_rank (fun t => rectangleRank m (arrivalPos (rectangle m) t)) ?_ ?_ ?_
    · intro u hu v hv h
      obtain ⟨i, hi, rfl⟩ := hex hu
      obtain ⟨j, hj, rfl⟩ := hex hv
      rw [hpos hi, hpos hj] at h
      rw [rectangleRank_inj hi hj h]
    · intro u v h
      obtain ⟨i, hi, rfl⟩ := hex (mem_of_rel h).1
      obtain ⟨j, hj, rfl⟩ := hex (mem_of_rel h).2
      rw [hpos hi, hpos hj]
      exact rectangleRank_lt_of_rel hi hj h
    · intro t₁ t₂ t₃ k hk hne hw h
      obtain ⟨i, hi, rfl⟩ := hex (writer_mem_of_mem_reads hk)
      obtain ⟨p, hp, rfl⟩ := hex (mem_of_toAbs_writes hw)
      obtain ⟨j, hj, rfl⟩ := hex (mem_of_mem_reads hk)
      rw [hpos hp, hpos hj] at h
      rw [hpos hp, hpos hi]
      have h₁ := (rectangle_wrK_iff hi hj).mp hk
      have h₂ := (rectangle_writes_iff hp).mp hw
      have h₃ : p ≠ i := fun e => hne (e ▸ rfl)
      unfold rectangleRank at h ⊢
      split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> split <;>
        split <;> (try split) <;> omega
  exact hser.mono (by cases I <;> decide)

theorem rectangle_inferred_ra_iff (hi : i < 3 * m) (hj : j < 3 * m) :
    (ofTrace (rectangle m)).toAbs.inferred Level.ra.premise (arrivalId (rectangle m) i)
      (arrivalId (rectangle m) j) ↔ (m ≤ j ∧ j < 2 * m) ∧ i < m := by
  rw [inferred_ra_iff]
  constructor
  · rintro ⟨t₃, k, hk, hne, hw, hr⟩
    obtain ⟨p, hp, rfl⟩ := exists_arrivalId (mem_of_mem_reads hk)
    rw [length_rectangle] at hp
    have h₁ := (rectangle_wrK_iff hj hp).mp hk
    have h₂ := (rectangle_writes_iff hi).mp hw
    have h₃ : i ≠ j := fun e => hne (e ▸ rfl)
    have h₄ := hr.imp (rectangle_so_iff hi hp).mp (rectangle_wr_iff hi hp).mp
    omega
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨arrivalId (rectangle m) (j + m), 0,
      (rectangle_wrK_iff hj (by omega)).mpr ⟨rfl, h₁, rfl⟩, ?_,
      (rectangle_writes_iff hi).mpr ⟨by omega, rfl⟩,
      Or.inl ((rectangle_so_iff hi (by omega)).mpr (by omega))⟩
    rw [Ne, arrivalId_inj (by simpa using hi) (by simpa using hj)]
    omega

theorem rectangle_inferred_cc_iff (hi : i < 3 * m) (hj : j < 3 * m) :
    (ofTrace (rectangle m)).toAbs.inferred Level.cc.premise (arrivalId (rectangle m) i)
      (arrivalId (rectangle m) j) ↔ (m ≤ j ∧ j < 2 * m) ∧ i < j := by
  have hrank : ∀ {u v}, TransGen (ofTrace (rectangle m)).toAbs.rel u v →
      rectangleRank m (arrivalPos (rectangle m) u) <
        rectangleRank m (arrivalPos (rectangle m) v) := by
    have hstep : ∀ {u v}, (ofTrace (rectangle m)).toAbs.rel u v →
        rectangleRank m (arrivalPos (rectangle m) u) <
          rectangleRank m (arrivalPos (rectangle m) v) := by
      intro u v h
      have hu := arrivalPos_lt (mem_of_rel h).1
      have hv := arrivalPos_lt (mem_of_rel h).2
      rw [length_rectangle] at hu hv
      refine rectangleRank_lt_of_rel hu hv ?_
      rwa [arrivalId_arrivalPos (mem_of_rel h).1, arrivalId_arrivalPos (mem_of_rel h).2]
    intro u v h
    induction h with
    | single h => exact hstep h
    | tail _ h ih => exact ih.trans (hstep h)
  rw [inferred_cc_iff]
  constructor
  · rintro ⟨t₃, k, hk, hne, hw, hr⟩
    obtain ⟨p, hp, rfl⟩ := exists_arrivalId (mem_of_mem_reads hk)
    have h₄ := hrank hr
    rw [arrivalPos_arrivalId hp, arrivalPos_arrivalId (by simpa using hi)] at h₄
    rw [length_rectangle] at hp
    have h₁ := (rectangle_wrK_iff hj hp).mp hk
    have h₂ := (rectangle_writes_iff hi).mp hw
    have h₃ : i ≠ j := fun e => hne (e ▸ rfl)
    unfold rectangleRank at h₄
    split at h₄ <;> split at h₄ <;> (try split at h₄) <;> (try split at h₄) <;> omega
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨arrivalId (rectangle m) (j + m), 0,
      (rectangle_wrK_iff hj (by omega)).mpr ⟨rfl, h₁, rfl⟩, ?_,
      (rectangle_writes_iff hi).mpr ⟨by omega, rfl⟩, ?_⟩
    · rw [Ne, arrivalId_inj (by simpa using hi) (by simpa using hj)]
      omega
    · by_cases him : i < m
      · exact TransGen.single (Or.inl ((rectangle_so_iff hi (by omega)).mpr (by omega)))
      · exact TransGen.head (Or.inl ((rectangle_so_iff hi hj).mpr (by omega)))
          (TransGen.single (Or.inr ((rectangle_wr_iff hj (by omega)).mpr ⟨h₁, rfl⟩)))

theorem rectangle_ncard_sessions (hm : 1 ≤ m) :
    {s | (ofTrace (rectangle m)).session s ≠ []}.ncard = 2 := by
  have hset : {s | (ofTrace (rectangle m)).session s ≠ []} = {0, 1} := by
    ext s
    rw [Set.mem_ofPred_eq, session_ofTrace_ne_nil_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      obtain ⟨-, rfl⟩ := getElem?_rectangle.mp hi
      rw [sid_rectangleArrival]
      split <;> simp
    · rintro (rfl | rfl)
      · refine ⟨_, List.mem_of_getElem? (getElem?_rectangle_of_lt (i := 0) (by omega)), ?_⟩
        rw [sid_rectangleArrival, ite_eq_right (by omega)]
      · refine ⟨_, List.mem_of_getElem? (getElem?_rectangle_of_lt (i := m) (by omega)), ?_⟩
        rw [sid_rectangleArrival, ite_eq_left (by omega)]
  rw [hset, Set.ncard_pair Nat.zero_ne_one]

theorem rectangle_ncard_wr (m : ℕ) :
    {e : TxnId × TxnId | (ofTrace (rectangle m)).toAbs.wr e.1 e.2}.ncard = m := by
  have hset : {p : ℕ × ℕ | p.1 < (rectangle m).length ∧ p.2 < (rectangle m).length ∧
      (ofTrace (rectangle m)).toAbs.wr (arrivalId (rectangle m) p.1)
        (arrivalId (rectangle m) p.2)} =
      (fun i => (m + i, 2 * m + i)) '' (Finset.range m : Set ℕ) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, length_rectangle, Set.mem_image, SetLike.mem_coe,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj, h⟩
      have h := (rectangle_wr_iff hi hj).mp h
      exact ⟨i - m, by omega, by omega, by omega⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨by omega, by omega,
        (rectangle_wr_iff (by omega) (by omega)).mpr ⟨by omega, by omega⟩⟩
  rw [ncard_pairs_eq fun _ _ => mem_of_wr, hset, Set.ncard_image_of_injective _ fun x y h => by
    have := (Prod.mk.inj h).1
    omega, Set.ncard_coe_finset, Finset.card_range]

theorem rectangle_ncard_inferred_ra (m : ℕ) :
    {e : TxnId × TxnId | (ofTrace (rectangle m)).toAbs.inferred Level.ra.premise e.1 e.2}.ncard =
      m * m := by
  have hset : {p : ℕ × ℕ | p.1 < (rectangle m).length ∧ p.2 < (rectangle m).length ∧
      (ofTrace (rectangle m)).toAbs.inferred Level.ra.premise (arrivalId (rectangle m) p.1)
        (arrivalId (rectangle m) p.2)} =
      {p : ℕ × ℕ | p.2 ∈ Finset.Ico m (2 * m) ∧ p.1 < m} := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, length_rectangle, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hj, h⟩
      exact (rectangle_inferred_ra_iff hi hj).mp h
    · intro h
      exact ⟨by omega, by omega, (rectangle_inferred_ra_iff (by omega) (by omega)).mpr h⟩
  rw [ncard_pairs_eq fun _ _ => mem_of_inferred, hset, ncard_pairs_below _ fun _ => m,
    Finset.sum_const, Nat.card_Ico, Nat.nsmul_eq_mul]
  congr 1
  omega

theorem rectangle_ncard_inferred_cc (m : ℕ) :
    2 * {e : TxnId × TxnId |
      (ofTrace (rectangle m)).toAbs.inferred Level.cc.premise e.1 e.2}.ncard =
        3 * (m * m) - m := by
  have hset : {p : ℕ × ℕ | p.1 < (rectangle m).length ∧ p.2 < (rectangle m).length ∧
      (ofTrace (rectangle m)).toAbs.inferred Level.cc.premise (arrivalId (rectangle m) p.1)
        (arrivalId (rectangle m) p.2)} =
      {p : ℕ × ℕ | p.2 ∈ Finset.Ico m (2 * m) ∧ p.1 < p.2} := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, length_rectangle, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hj, h⟩
      exact (rectangle_inferred_cc_iff hi hj).mp h
    · intro h
      exact ⟨by omega, by omega, (rectangle_inferred_cc_iff (by omega) (by omega)).mpr h⟩
  rw [ncard_pairs_eq fun _ _ => mem_of_inferred, hset, ncard_pairs_below _ fun j => j,
    Finset.sum_Ico_eq_sum_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    Nat.nsmul_eq_mul, show 2 * m - m = m by omega]
  have h := Finset.sum_range_id_mul_two m
  rw [Nat.mul_sub, Nat.mul_one] at h
  have hle : m ≤ m * m := Nat.le_mul_self m
  omega

/-- **The exact total for RA** on the input `rectangle m`. The rule `fullRule .ra` gives
`2 * m ^ 2 + 4 * m - 2` queries, for each `m` and each implementation. The input has `3 * m`
transactions. For `m = 0` the subtraction of `ℕ` gives 0. -/
theorem totalQueries_rectangle_ra (M : ReachImpl TxnId) (m : ℕ) :
    totalQueries (fullRule .ra) M (rectangle m) = 2 * m ^ 2 + 4 * m - 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · have h := totalQueries_checker_of_writerFirst (I := .ra) (by decide) M (rectangle_writerFirst m)
    rw [rectangle_ncard_sessions hm, rectangle_ncard_wr, rectangle_ncard_inferred_ra,
      numTxns_ofTrace, length_rectangle] at h
    rw [Nat.pow_two]
    omega

/-- **The exact total for CC** on the input `rectangle m`. The rule `fullRule .cc` gives
`3 * m ^ 2 + 3 * m - 2` queries, for each `m` and each implementation. The input has `3 * m`
transactions. For `m = 0` the subtraction of `ℕ` gives 0. -/
theorem totalQueries_rectangle_cc (M : ReachImpl TxnId) (m : ℕ) :
    totalQueries (fullRule .cc) M (rectangle m) = 3 * m ^ 2 + 3 * m - 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · have h := totalQueries_checker_of_writerFirst (I := .cc) (by decide) M (rectangle_writerFirst m)
    rw [rectangle_ncard_sessions hm, rectangle_ncard_wr, rectangle_ncard_inferred_cc,
      numTxns_ofTrace, length_rectangle] at h
    have hle : m ≤ m * m := Nat.le_mul_self m
    rw [Nat.pow_two]
    omega

/-- **The quadratic lower bound for RA and CC** on the input `rectangle m`. The total for `fullRule`
is at least `2 * m ^ 2`, for each `m` and each implementation. -/
theorem le_totalQueries_rectangle {I : Level} (hI : I = .ra ∨ I = .cc) (M : ReachImpl TxnId)
    (m : ℕ) : 2 * m ^ 2 ≤ totalQueries (fullRule I) M (rectangle m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · rcases hI with rfl | rfl
    · rw [totalQueries_rectangle_ra]
      omega
    · rw [totalQueries_rectangle_cc]
      omega

/-- Each transaction of `rectangle m` has one operation. -/
theorem size_rectangle {a : Arrival ℕ ℕ} (h : a ∈ rectangle m) : a.txn.size = 1 := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  obtain ⟨-, rfl⟩ := getElem?_rectangle.mp hi
  unfold rectangleArrival
  split
  · rfl
  · split <;> rfl

/-- The input `rectangle m` has `3 * m` operations. -/
theorem ops_rectangle (m : ℕ) : (Params.ofTrace (rectangle m)).ops = 3 * m := by
  change (ofTrace (rectangle m)).numOps = _
  rw [numOps_ofTrace, List.map_congr_left (g := fun _ => 1) fun a ha => size_rectangle ha]
  simp

end Rectangle

/-! ### The family for RC -/

/-- The last arrival of `denseRC m`: one transaction of session 0 that reads the values `1` to `m`
of key 0. -/
def denseReader (m : ℕ) : Arrival ℕ ℕ := ⟨0, ⟨(List.range m).map fun i => .read 0 (i + 1)⟩⟩

/--
The family for RC. It has `m + 1` transactions, and all operations are on key 0. First, `m`
transactions write the values `1` to `m`, in the sessions 0 and 1 in turns. Then one transaction of
session 0 reads the `m` values in the order of the writes.

For `2 ≤ m`, the input has one key and two sessions. For `m = 1`, it has one key and one session.
For `m = 0`, it has only the last transaction, which has no operation.

At RC, the reader gives an inferred edge from each writer to each later writer.
-/
def denseRC (m : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range m).map (fun i => writeArrival (i % 2) (i + 1)) ++ [denseReader m]

section DenseRC

variable {m i j k : ℕ}

@[simp] theorem length_denseRC (m : ℕ) : (denseRC m).length = m + 1 := by simp [denseRC]

theorem getElem?_denseRC_of_lt (h : i < m) :
    (denseRC m)[i]? = some (writeArrival (i % 2) (i + 1)) := by
  rw [denseRC, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem getElem?_denseRC_last (m : ℕ) : (denseRC m)[m]? = some (denseReader m) := by
  rw [denseRC, List.getElem?_append_right (by simp)]
  simp

/-- An arrival of `denseRC m` is a writer or the last arrival. -/
theorem getElem?_denseRC_cases {a : Arrival ℕ ℕ} (h : (denseRC m)[i]? = some a) :
    (i < m ∧ a = writeArrival (i % 2) (i + 1)) ∨ (i = m ∧ a = denseReader m) := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [length_denseRC] at hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
  · rw [getElem?_denseRC_of_lt hlt] at h
    exact Or.inl ⟨hlt, (Option.some.inj h).symm⟩
  · rw [getElem?_denseRC_last] at h
    exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩

theorem extReadsAux_reads (L : List ℕ) :
    Txn.extReadsAux (κ := ℕ) (ν := ℕ) (fun _ => none) (L.map fun i => .read 0 (i + 1)) =
      L.map fun i => (0, i + 1) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [Txn.extReadsAux, ih]

theorem intConsAux_reads (L : List ℕ) :
    Txn.intConsAux (κ := ℕ) (ν := ℕ) (fun _ => none) (L.map fun i => .read 0 (i + 1)) = true := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [Txn.intConsAux, ih]

theorem extReads_denseReader (m : ℕ) :
    (denseReader m).txn.extReads = (List.range m).map fun i => (0, i + 1) := extReadsAux_reads _

theorem intConsistent_denseReader (m : ℕ) : (denseReader m).txn.IntConsistent := intConsAux_reads _

theorem not_writes_denseReader (m k : ℕ) : ¬ (denseReader m).txn.Writes k := by
  simp [Txn.Writes, Txn.writeKeys, denseReader, Op.writeKey?]

theorem lastWrite_denseReader (m k : ℕ) : (denseReader m).txn.lastWrite k = none :=
  Txn.lastWrite_eq_none.mpr (not_writes_denseReader m k)

/-- The input `denseRC m` is writer-first. -/
theorem denseRC_writerFirst (m : ℕ) : Admissible.writerFirst (denseRC m) := by
  refine writerFirst_iff_getElem?.mpr ⟨?_, ?_, ?_⟩
  · intro i j a b hij ha hb k x hx hy
    rcases getElem?_denseRC_cases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rcases getElem?_denseRC_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have h₁ := lastWrite_writeArrival.mp hx
        have h₂ := lastWrite_writeArrival.mp hy
        omega
      · simp [lastWrite_denseReader] at hy
    · simp [lastWrite_denseReader] at hx
  · intro i a ha
    rcases getElem?_denseRC_cases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact intConsistent_writeArrival _ _
    · exact intConsistent_denseReader m
  · intro j b hb kx hkx
    rcases getElem?_denseRC_cases hb with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hkx
    · rw [extReads_denseReader] at hkx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hkx
      have hi := List.mem_range.mp hi
      exact ⟨i, hi, _, getElem?_denseRC_of_lt hi, lastWrite_writeArrival.mpr ⟨rfl, rfl⟩⟩

theorem denseRC_differentiated (m : ℕ) : (ofTrace (denseRC m)).Differentiated :=
  (denseRC_writerFirst m).differentiated

/-- The reads of the last transaction, with their writers. -/
theorem reads_denseRC_last (m : ℕ) :
    (ofTrace (denseRC m)).toAbs.reads (arrivalId (denseRC m) m) =
      (List.range m).map fun i => (0, arrivalId (denseRC m) i) := by
  rw [toAbs_reads, txn_arrivalId (getElem?_denseRC_last m), extReads_denseReader,
    List.filterMap_map]
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr rfl fun i hi => ?_
  have hi := List.mem_range.mp hi
  simp [resolve, writer?_arrivalId (denseRC_differentiated m) (getElem?_denseRC_of_lt hi)
    (lastWrite_writeArrival.mpr ⟨rfl, rfl⟩)]

/-- Only the last transaction reads. -/
theorem eq_last_of_mem_reads_denseRC {t : TxnId} {x : ℕ × TxnId}
    (h : x ∈ (ofTrace (denseRC m)).toAbs.reads t) : t = arrivalId (denseRC m) m := by
  obtain ⟨i, hi, rfl⟩ := exists_arrivalId (mem_of_mem_reads h)
  have ha := List.getElem?_eq_getElem hi
  rcases getElem?_denseRC_cases ha with ⟨-, he⟩ | ⟨rfl, -⟩
  · rw [toAbs_reads, txn_arrivalId ha, he] at h
    simp at h
  · rfl

theorem denseRC_writes (h : i < m) :
    (ofTrace (denseRC m)).toAbs.Writes (arrivalId (denseRC m) i) 0 :=
  (writes_arrivalId_iff (getElem?_denseRC_of_lt h)).mpr ((writes_writeArrival _ _ _).mpr rfl)

theorem denseRC_wr_iff (hi : i < m + 1) (hj : j < m + 1) :
    (ofTrace (denseRC m)).toAbs.wr (arrivalId (denseRC m) i) (arrivalId (denseRC m) j) ↔
      j = m ∧ i < m := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    have hj' := (arrivalId_inj (by simpa using hj) (by simp)).mp (eq_last_of_mem_reads_denseRC hx)
    subst hj'
    rw [reads_denseRC_last] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hp := List.mem_range.mp hp
    have := (arrivalId_inj (l := denseRC j) (by simp; omega) (by simpa using hi)).mp he
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, hi⟩
    refine List.mem_map.mpr ⟨(0, arrivalId (denseRC j) i), ?_, rfl⟩
    rw [reads_denseRC_last]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem denseRC_inferred_rc_iff (hi : i < m + 1) (hj : j < m + 1) :
    (ofTrace (denseRC m)).toAbs.inferred Level.rc.premise (arrivalId (denseRC m) i)
      (arrivalId (denseRC m) j) ↔ j < m ∧ i < j := by
  have hget : ∀ {p : ℕ} {y : ℕ × TxnId},
      ((ofTrace (denseRC m)).toAbs.reads (arrivalId (denseRC m) m))[p]? = some y →
        p < m ∧ y = (0, arrivalId (denseRC m) p) := by
    intro p y h
    rw [reads_denseRC_last, List.getElem?_map] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    simpa using hp
  constructor
  · rintro ⟨t₃, p, k, hp, -, -, q, hqp, hq⟩
    obtain rfl := eq_last_of_mem_reads_denseRC (List.mem_of_getElem? hp)
    obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨hpm, h₁⟩ := hget hp
    obtain ⟨hqm, rfl⟩ := hget hy
    have h₂ := (arrivalId_inj (l := denseRC m) (by simpa using hj) (by simp; omega)).mp
      (Prod.mk.inj h₁).2
    have h₃ := (arrivalId_inj (l := denseRC m) (by simp; omega) (by simpa using hi)).mp he
    omega
  · rintro ⟨hjm, hij⟩
    refine ⟨arrivalId (denseRC m) m, j, 0, ?_, ?_, denseRC_writes (by omega), i, hij, ?_⟩
    · simp [reads_denseRC_last, hjm]
    · rw [Ne, arrivalId_inj (by simpa using hi) (by simpa using hj)]
      omega
    · simp [reads_denseRC_last, Nat.lt_trans hij hjm]

/-- The input `denseRC m` satisfies RC. -/
theorem denseRC_sat_rc (m : ℕ) : ofTrace (denseRC m) ⊨ .rc := by
  refine sat_of_forward (by decide) fun u v h => ?_
  rcases h with h | h
  · exact rel_forward (denseRC_writerFirst m) h
  · obtain ⟨i, hi, rfl⟩ := exists_arrivalId (mem_of_inferred (I := .rc) h).1
    obtain ⟨j, hj, rfl⟩ := exists_arrivalId (mem_of_inferred (I := .rc) h).2
    rw [arrivalPos_arrivalId hi, arrivalPos_arrivalId hj]
    rw [length_denseRC] at hi hj
    exact ((denseRC_inferred_rc_iff hi hj).mp h).2

/-- For `2 ≤ m`, the input `denseRC m` violates RA. The reader reads from the first two writers,
and each of the two writers must commit before the other. -/
theorem denseRC_not_sat_ra (hm : 2 ≤ m) : ¬ ofTrace (denseRC m) ⊨ .ra := by
  intro hs
  have hac := (sat_iff_acyclic (by decide)).mp hs
  have hedge : ∀ i j, i < m → j < m → i ≠ j → (ofTrace (denseRC m)).toAbs.saturation .ra
      (arrivalId (denseRC m) i) (arrivalId (denseRC m) j) := by
    intro i j hi hj hij
    refine Or.inr (inferred_ra_iff.mpr ⟨arrivalId (denseRC m) m, 0, ?_, ?_, denseRC_writes hi,
      Or.inr ((denseRC_wr_iff (by omega) (by omega)).mpr ⟨rfl, hi⟩)⟩)
    · rw [AbsHistory.wrK, reads_denseRC_last]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    · rw [Ne, arrivalId_inj (by simp; omega) (by simp; omega)]
      exact hij
  exact hac.irrefl _ (TransGen.head (hedge 0 1 (by omega) (by omega) (by omega))
    (TransGen.single (hedge 1 0 (by omega) (by omega) (by omega))))

/-- **The levels of `denseRC m`.** For `m ≤ 1` the input satisfies each level. For `2 ≤ m` it
satisfies RC and no other level. -/
theorem denseRC_sat_iff (m : ℕ) (I : Level) : ofTrace (denseRC m) ⊨ I ↔ I = .rc ∨ m ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    have hI : Level.ra ≤ I := by
      have : I ≠ .rc := fun e => hn (Or.inl e)
      cases I <;> first | exact absurd rfl this | decide
    exact denseRC_not_sat_ra (by omega) (h.mono hI)
  · rintro (rfl | hm)
    · exact denseRC_sat_rc m
    · have hser : ofTrace (denseRC m) ⊨ .ser := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> decide +kernel
      exact hser.mono (by cases I <;> decide)

theorem denseRC_ncard_sessions (hm : 2 ≤ m) :
    {s | (ofTrace (denseRC m)).session s ≠ []}.ncard = 2 := by
  have hset : {s | (ofTrace (denseRC m)).session s ≠ []} = {0, 1} := by
    ext s
    rw [Set.mem_ofPred_eq, session_ofTrace_ne_nil_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      rcases getElem?_denseRC_cases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [sid_writeArrival]
        omega
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨_, List.mem_of_getElem? (getElem?_denseRC_of_lt (i := 0) (by omega)), rfl⟩
      · exact ⟨_, List.mem_of_getElem? (getElem?_denseRC_of_lt (i := 1) (by omega)), rfl⟩
  rw [hset, Set.ncard_pair Nat.zero_ne_one]

theorem denseRC_ncard_wr (m : ℕ) :
    {e : TxnId × TxnId | (ofTrace (denseRC m)).toAbs.wr e.1 e.2}.ncard = m := by
  have hset : {p : ℕ × ℕ | p.1 < (denseRC m).length ∧ p.2 < (denseRC m).length ∧
      (ofTrace (denseRC m)).toAbs.wr (arrivalId (denseRC m) p.1) (arrivalId (denseRC m) p.2)} =
      {p : ℕ × ℕ | p.2 ∈ ({m} : Finset ℕ) ∧ p.1 < m} := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, length_denseRC, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hj, h⟩
      exact (denseRC_wr_iff hi hj).mp h
    · intro h
      exact ⟨by omega, by omega, (denseRC_wr_iff (by omega) (by omega)).mpr h⟩
  rw [ncard_pairs_eq fun _ _ => mem_of_wr, hset, ncard_pairs_below _ fun _ => m,
    Finset.sum_singleton]

theorem denseRC_ncard_inferred_rc (m : ℕ) :
    2 * {e : TxnId × TxnId |
      (ofTrace (denseRC m)).toAbs.inferred Level.rc.premise e.1 e.2}.ncard = m * (m - 1) := by
  have hset : {p : ℕ × ℕ | p.1 < (denseRC m).length ∧ p.2 < (denseRC m).length ∧
      (ofTrace (denseRC m)).toAbs.inferred Level.rc.premise (arrivalId (denseRC m) p.1)
        (arrivalId (denseRC m) p.2)} = {p : ℕ × ℕ | p.2 ∈ Finset.range m ∧ p.1 < p.2} := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, length_denseRC, Finset.mem_range]
    constructor
    · rintro ⟨hi, hj, h⟩
      exact (denseRC_inferred_rc_iff hi hj).mp h
    · intro h
      exact ⟨by omega, by omega, (denseRC_inferred_rc_iff (by omega) (by omega)).mpr h⟩
  rw [ncard_pairs_eq fun _ _ => mem_of_inferred, hset, ncard_pairs_below _ fun j => j,
    Nat.mul_comm, Finset.sum_range_id_mul_two]

/-- **The exact total for RC** on the input `denseRC m`, for `2 ≤ m`. The rule `fullRule .rc` gives
`m ^ 2 + m - 1` queries, for each implementation. The input has `2 * m` operations. -/
theorem totalQueries_denseRC (M : ReachImpl TxnId) (hm : 2 ≤ m) :
    totalQueries (fullRule .rc) M (denseRC m) = m ^ 2 + m - 1 := by
  have h := totalQueries_checker_of_writerFirst (I := .rc) (by decide) M (denseRC_writerFirst m)
  rw [denseRC_ncard_sessions hm, denseRC_ncard_wr, denseRC_ncard_inferred_rc, numTxns_ofTrace,
    length_denseRC, Nat.mul_sub, Nat.mul_one] at h
  have hle : m ≤ m * m := Nat.le_mul_self m
  rw [Nat.pow_two]
  omega

/-- **The quadratic lower bound for RC** on the input `denseRC m`. The total for `fullRule .rc` is
at least `m * (m - 1)`, for each `m` and each implementation. -/
theorem le_totalQueries_denseRC (M : ReachImpl TxnId) (m : ℕ) :
    m * (m - 1) ≤ totalQueries (fullRule .rc) M (denseRC m) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h : m * (m - 1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hm) with rfl | rfl <;> rfl
    omega
  · rw [totalQueries_denseRC M hm, Nat.mul_sub, Nat.pow_two, Nat.mul_one]
    omega

/-- The input `denseRC m` has `2 * m` operations. -/
theorem ops_denseRC (m : ℕ) : (Params.ofTrace (denseRC m)).ops = 2 * m := by
  change (ofTrace (denseRC m)).numOps = _
  have hreader : (denseReader m).txn.size = m := by simp [Txn.size, denseReader]
  rw [numOps_ofTrace, denseRC, List.map_append, List.sum_append, List.map_map]
  simp [hreader, Function.comp_def, Nat.two_mul]

end DenseRC

/-! ### No linear bound -/

/--
**No linear bound with one operation in each transaction.** Let the level be RA or CC. No constant
`c` bounds the total for `fullRule` by `c * (ops + 1)` on all inputs with these properties:

* the input is writer-first, and its history satisfies the level;
* each transaction has one operation;
* the keys and the values are natural numbers.

Here `ops` is the number of operations. The statement is true for each implementation `M`.

The theorem does not include RC. For RC and inputs of this kind, the total is at most two queries
for each transaction (`totalQueries_rc_le_of_size_one`).
-/
theorem no_linear_bound_of_size_one {I : Level} (hI : I = .ra ∨ I = .cc) (M : ReachImpl TxnId) :
    ¬ ∃ c : ℕ, ∀ l : List (Arrival ℕ ℕ), Admissible.writerFirst l → ofTrace l ⊨ I →
      (∀ a ∈ l, a.txn.size = 1) →
        totalQueries (fullRule I) M l ≤ c * ((Params.ofTrace l).ops + 1) := by
  rintro ⟨c, hc⟩
  have h := hc (rectangle (2 * c + 1)) (rectangle_writerFirst _) (rectangle_sat _ I)
    fun a ha => size_rectangle ha
  have hlow := le_totalQueries_rectangle hI M (2 * c + 1)
  rw [ops_rectangle] at h
  have hring : 2 * (2 * c + 1) ^ 2 =
      c * (3 * (2 * c + 1) + 1) + (2 * (c * c) + 4 * c + 2) := by ring
  omega

/--
**No linear bound.** Let the level be RC, RA, or CC. No constant `c` bounds the total for `fullRule`
by `c * (ops + 1)` on all writer-first inputs that satisfy the level. Here `ops` is the number of
operations, and the keys and the values are natural numbers. The statement is true for each
implementation `M`.
-/
theorem no_linear_bound {I : Level} (hI : I ≤ .cc) (M : ReachImpl TxnId) :
    ¬ ∃ c : ℕ, ∀ l : List (Arrival ℕ ℕ), Admissible.writerFirst l → ofTrace l ⊨ I →
      totalQueries (fullRule I) M l ≤ c * ((Params.ofTrace l).ops + 1) := by
  rintro ⟨c, hc⟩
  have hcases : I = .rc ∨ I = .ra ∨ I = .cc := by revert hI; cases I <;> decide
  rcases hcases with rfl | hI'
  · have h := hc (denseRC (2 * c + 2)) (denseRC_writerFirst _) (denseRC_sat_rc _)
    rw [totalQueries_denseRC M (by omega), ops_denseRC] at h
    have hring : (2 * c + 2) ^ 2 = c * (2 * (2 * c + 2) + 1) + (3 * c + 4) := by ring
    omega
  · exact no_linear_bound_of_size_one hI' M ⟨c, fun l hw hs _ => hc l hw hs⟩

end IsolationMonitoring.Incremental
