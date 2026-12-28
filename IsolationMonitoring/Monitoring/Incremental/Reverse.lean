module

public import IsolationMonitoring.Monitoring.Incremental.Arrivals
public import IsolationMonitoring.Monitoring.Incremental.Count

/-!
# Reverse edges and the age of a read

A checker can keep the arrival order as a topological order of its graph while each added edge
agrees with this order. This file compares the inferred edges with the arrival order.

Let the transaction `t` read key `k` from the writer `w`. An inferred edge that this read gives is
`(u, w)`, where `u ≠ w` also writes `k`. The edge is *reverse* if `u` arrived after `w`. The edge is
*forward* if `u` arrived before `w`. The *age* of the read is the number of transactions that
arrived after `w` and before `t` and that write `k`.

All main statements are for writer-first inputs. In such an input, each edge of `so ∪ wr` goes to a
later arrival (`rel_forward`).

## Main definitions

* `Incremental.readInferredBy I H t j u w`: the read `j` of `t` gives the inferred edge `(u, w)`.
* `Incremental.readAge l t k w`: the age of a read of key `k` by `t` from the writer `w`.
* `Incremental.reverseCycleInput`: a closed input in which a forward edge closes a cycle.

## Main statements

* `Incremental.ncard_reverse_le_readAge`: for `I ≤ cc`, one read gives at most as many reverse edges
  as its age.
* `Incremental.saturation_forward_of_readAge_eq_zero`: let `I ≤ cc`. If each external read has the
  age 0, each saturation edge goes from an earlier arrival to a later arrival.
* `Incremental.sat_of_readAge_eq_zero`: if each external read has the age 0, the history satisfies
  each level of the framework.
* `Incremental.forward_edge_closes_cycle`: in `reverseCycleInput`, a forward edge closes a cycle.
  The two reads of the transaction that gives this edge have the age 0.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)} {I : Level}
  {t u v w : TxnId} {j : ℕ} {k : κ}

/-! ### General lemmas -/

/-- The inferred edges that one reader of a concrete history gives are decidable. -/
instance (H : History κ ν) (I : Level) (t₃ t₂ t₁ : TxnId) :
    Decidable (inferredBy I H.toAbs t₃ t₂ t₁) :=
  decidable_of_iff ((t₂, t₁) ∈ readerEdges I H.toAbs H.ids t₃) (mem_readerEdges (toAbs_support H))

/-! ### The edges of one read -/

omit [DecidableEq κ] in
/-- The read `j` of `t` gives the inferred edge `(u, w)`. The read gets a key from `w`, and the
transaction `u ≠ w` writes the key. The premise of the level holds for `u` and the read. -/
def readInferredBy {τ : Type*} (I : Level) (H : AbsHistory τ κ) (t : τ) (j : ℕ) (u w : τ) : Prop :=
  ∃ k, (H.reads t)[j]? = some (k, w) ∧ u ≠ w ∧ H.Writes u k ∧
    I.premise H (fun _ _ => False) u t j

omit [DecidableEq κ] in
/-- The inferred edges of a history are the edges that its reads give. -/
theorem inferred_iff_exists_read {τ : Type*} {H : AbsHistory τ κ} {u w : τ} :
    H.inferred I.premise u w ↔ ∃ t j, readInferredBy I H t j u w := Iff.rfl

/--
The age of a read of key `k` by the transaction `t` from the writer `w`. It is the number of
transactions that write `k` and that arrived after `w` and before `t`.

The definition accepts each `t`, `k`, and `w`. In a writer-first input, a read with the age 0
returns the last version of its key that arrived before `t`.
-/
def readAge (l : List (Arrival κ ν)) (t : TxnId) (k : κ) (w : TxnId) : ℕ :=
  ((arrivalIds l).filter fun u => k ∈ ((ofTrace l).txn u).writeKeys ∧
    arrivalPos l w < arrivalPos l u ∧ arrivalPos l u < arrivalPos l t).length

omit [DecidableEq ν] in
theorem readAge_eq_zero_iff : readAge l t k w = 0 ↔
    ∀ u ∈ ofTrace l, ((ofTrace l).txn u).Writes k → arrivalPos l w < arrivalPos l u →
      ¬ arrivalPos l u < arrivalPos l t := by
  simp [readAge, List.filter_eq_nil_iff, mem_arrivalIds, Txn.Writes]

/-! ### The number of reverse edges -/

/--
**The reverse edges of one read.** Let the input `l` be writer-first, and let `I ≤ cc`. Let the read
`j` of the transaction `t` read key `k` from `w`. The number of reverse edges `(u, w)` that the read
gives is at most the age of the read. The history can violate the level.
-/
theorem ncard_reverse_le_readAge (hI : I ≤ .cc) (hw : Admissible.writerFirst l)
    (hj : ((ofTrace l).toAbs.reads t)[j]? = some (k, w)) :
    {u | readInferredBy I (ofTrace l).toAbs t j u w ∧ arrivalPos l w < arrivalPos l u}.ncard ≤
      readAge l t k w := by
  refine ncard_le_length ?_
  rintro u ⟨⟨k', hj', -, hu, hp⟩, hpos⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hj.symm.trans hj'))
  refine List.mem_filter.mpr ⟨mem_arrivalIds.mpr (mem_of_toAbs_writes hu), decide_eq_true ?_⟩
  exact ⟨hu, hpos, transGen_rel_forward hw (transGen_of_premise hI hp)⟩

/-- **The reverse edges of one read of a new transaction** (`ncard_reverse_le_readAge`), for
`I ≤ cc` and a writer-first input `l ++ [a]`. The new transaction is the transaction of the last
arrival `a`. -/
theorem ncard_reverse_new_le_readAge {a : Arrival κ ν} (hI : I ≤ .cc)
    (hw : Admissible.writerFirst (l ++ [a]))
    (hj : ((ofTrace (l ++ [a])).toAbs.reads (newId l a))[j]? = some (k, w)) :
    {u | readInferredBy I (ofTrace (l ++ [a])).toAbs (newId l a) j u w ∧
      arrivalPos (l ++ [a]) w < arrivalPos (l ++ [a]) u}.ncard ≤
        readAge (l ++ [a]) (newId l a) k w :=
  ncard_reverse_le_readAge hI hw hj

/-! ### Inputs in which each read returns the last version -/

/--
**No reverse edge.** Let the input be writer-first, let `I ≤ cc`, and let each external read have
the age 0. Then each edge of the saturation relation goes from an earlier arrival to a later
arrival. In particular, no inferred edge is reverse.
-/
theorem saturation_forward_of_readAge_eq_zero (hI : I ≤ .cc) (hw : Admissible.writerFirst l)
    (hage : ∀ t k w, (ofTrace l).toAbs.wrK k w t → readAge l t k w = 0)
    (h : (ofTrace l).toAbs.saturation I u v) : arrivalPos l u < arrivalPos l v := by
  rcases h with h | ⟨t, j, k, hj, hne, hu, hp⟩
  · exact rel_forward hw h
  · have hk : (ofTrace l).toAbs.wrK k v t := List.mem_of_getElem? hj
    have hum := mem_of_toAbs_writes hu
    have hpos := transGen_rel_forward hw (transGen_of_premise hI hp)
    have hle : ¬ arrivalPos l v < arrivalPos l u :=
      fun h => readAge_eq_zero_iff.mp (hage t k v hk) u hum hu h hpos
    have hne' := mt (arrivalPos_inj hum (writer_mem_of_mem_reads hk)).mp hne
    omega

/--
**Each level holds.** Let the input be writer-first, and let each external read have the age 0. Then
the history satisfies each level `I`, also PC, SI, and SER.

The proof extends the arrival order of the transactions to a strict total order on all identifiers.
This extension is a commit order for SER.
-/
theorem sat_of_readAge_eq_zero (I : Level) (hw : Admissible.writerFirst l)
    (hage : ∀ t k w, (ofTrace l).toAbs.wrK k w t → readAge l t k w = 0) : ofTrace l ⊨ I := by
  have hser : ofTrace l ⊨ .ser := by
    refine sat_ser_of_rank (arrivalPos l) (fun u hu v hv => (arrivalPos_inj hu hv).mp)
      (fun u v => rel_forward hw) fun t₁ t₂ t₃ k hk hne h₂ hpos => ?_
    have h₂m := mem_of_toAbs_writes h₂
    have hle : ¬ arrivalPos l t₁ < arrivalPos l t₂ :=
      fun h => readAge_eq_zero_iff.mp (hage t₃ k t₁ hk) t₂ h₂m h₂ h hpos
    have hne' := mt (arrivalPos_inj h₂m (writer_mem_of_mem_reads hk)).mp hne
    omega
  exact hser.mono (by cases I <;> decide)

/-! ### A forward edge that closes a cycle -/

/-- Four arrivals in four sessions. Key `x` is `0`, key `y` is `1`, and key `z` is `2`.

* `A = (0, 0)` writes `x := 1` and `y := 1`.
* `B = (1, 0)` writes `x := 2` and `z := 2`.
* `P = (2, 0)` reads `z = 2` from `B`, and then `x = 1` from `A`.
* `Q = (3, 0)` reads `y = 1` from `A`, and then `x = 2` from `B`.
-/
def reverseCycleInput : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩, ⟨1, ⟨[.write 0 2, .write 2 2]⟩⟩,
    ⟨2, ⟨[.read 2 2, .read 0 1]⟩⟩, ⟨3, ⟨[.read 1 1, .read 0 2]⟩⟩]

/--
**A forward edge can close a cycle.** The input `reverseCycleInput` is writer-first, and `A` arrived
before `B`. The two reads of `Q` have the age 0. For RC, RA, and CC, these statements are true:

* the history satisfies the level after `P`, and it violates the level after `Q`;
* in the full history, the reader `P` gives the inferred edge `(B, A)`, which is reverse;
* in the full history, the reader `Q` gives the inferred edge `(A, B)`, which is forward.

The two inferred edges make a cycle. Thus an arrival can violate the level, also if each of its
reads has the age 0 and the history before it satisfies the level.
-/
theorem forward_edge_closes_cycle :
    Admissible.writerFirst reverseCycleInput ∧
      arrivalPos reverseCycleInput ⟨0, 0⟩ < arrivalPos reverseCycleInput ⟨1, 0⟩ ∧
      readAge reverseCycleInput ⟨3, 0⟩ 1 ⟨0, 0⟩ = 0 ∧
      readAge reverseCycleInput ⟨3, 0⟩ 0 ⟨1, 0⟩ = 0 ∧
      ∀ I ∈ [Level.rc, Level.ra, Level.cc],
        ofTrace (reverseCycleInput.take 3) ⊨ I ∧ ¬ ofTrace reverseCycleInput ⊨ I ∧
          inferredBy I (ofTrace reverseCycleInput).toAbs ⟨2, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ∧
          inferredBy I (ofTrace reverseCycleInput).toAbs ⟨3, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ := by
  decide +kernel

end IsolationMonitoring.Incremental
