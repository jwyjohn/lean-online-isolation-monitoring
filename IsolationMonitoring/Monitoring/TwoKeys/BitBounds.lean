module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.TwoKeys.LowerBound
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset

/-!
# Bit bounds on finite and on infinite sets of inputs

The file `Monitoring/TwoKeys/LowerBound.lean` gives a lower bound of `N` bits on a family of
`2 ^ N` inputs. This file examines two other sets of inputs.

* The first set contains the small inputs with at most `N + 2` transactions and values at most `N`.
  This set is finite. Let a checker be correct on this set. Then it needs at least `N` bits for its
  states on this set, and some number of bits is sufficient.
* The second set contains the small inputs with at most `m` operations, for `m ≥ 2`. The values have
  no bound, and the set is infinite. Let a checker be correct on a set that contains all small
  inputs. Then no number of bits is sufficient for its states on the second set.

## Main definitions

* `TwoKeys.twoWriters a c`: two sessions write the values `a + 1` and `c + 1` to key 1.
* `TwoKeys.oldValueReader v`: the continuation for these inputs.

## Main statements

The finite set:

* `TwoKeys.finite_small_bounded`: the set of the small and bounded inputs is finite.
* `TwoKeys.le_bits_bounded`: a checker that is correct on this set needs `N` bits for its states on
  this set.
* `TwoKeys.exists_usesBits_bounded`: for each checker, some number of bits is sufficient for its
  states on this set.
* `TwoKeys.rerun_search_bounded`: the rerun of the search checker is correct on this set. Some
  number of bits is sufficient for its states on this set.
* `TwoKeys.exists_finite_monitors_bounded`: a checker with a finite number of states is correct on
  this set.

The infinite set:

* `TwoKeys.distinguishable_twoWriters`: the inputs `twoWriters a c` and `twoWriters c d` are
  distinguishable for `a ≠ c` and `c ≠ d`.
* `TwoKeys.not_usesBits_of_twoWriters`: let a checker be correct on the small inputs. No number of
  bits is sufficient for its states on a set that contains `twoWriters a c` for all `a ≠ c`.
* `TwoKeys.not_usesBits_small_ops_le`: let `m ≥ 2`, and let a checker be correct on a set that
  contains the small inputs. No number of bits is sufficient for its states on the small inputs with
  at most `m` operations.
* `TwoKeys.not_usesBits_ops_le`: under the same conditions, no number of bits is sufficient for its
  states on all inputs with at most `m` operations.
-/

@[expose] public section

namespace IsolationMonitoring.TwoKeys

open History OnlineChecker

variable {I : Level} {C : OnlineChecker ℕ ℕ} {A P : List (Arrival ℕ ℕ) → Prop} {N n m : ℕ}

/-! ### The small and bounded inputs -/

/-- The set of the small inputs with at most `N + 2` transactions and values at most `N` is
finite. -/
theorem finite_small_bounded (N : ℕ) : {l | Small l ∧ Bounded N l}.Finite := by
  have hkv := (Set.finite_lt_nat 2).prod (Set.finite_le_nat N)
  have hops : {o : Op ℕ ℕ | o.key < 2 ∧ o.val ≤ N}.Finite := by
    refine ((hkv.image fun x => Op.read x.1 x.2).union (hkv.image fun x => Op.write x.1 x.2)).subset
      ?_
    rintro (⟨k, v⟩ | ⟨k, v⟩) h
    · exact Or.inl ⟨(k, v), h, rfl⟩
    · exact Or.inr ⟨(k, v), h, rfl⟩
  have harr := ((Set.finite_lt_nat 2).prod (finite_setOf_list_of_forall_mem hops 2)).image
    fun x => (⟨x.1, ⟨x.2⟩⟩ : Arrival ℕ ℕ)
  refine (finite_setOf_list_of_forall_mem harr (N + 2)).subset ?_
  rintro l ⟨hs, hb⟩
  refine ⟨hb.1, fun a ha => ⟨(a.sid, a.txn.ops), ?_, rfl⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := hs.2 a ha
  exact ⟨h₁, h₂, fun o ho => ⟨h₃ o ho, hb.2 a ha o ho⟩⟩

/--
**The bit bound on a finite set.** Let the online checker `C` be correct for a level on the small
and bounded inputs. If `C` keeps its states on these inputs in `n` bits, then `N ≤ n`.
-/
theorem le_bits_bounded (hC : C.Monitors I fun l => Small l ∧ Bounded N l)
    (hn : C.UsesBits (fun l => Small l ∧ Bounded N l) n) : N ≤ n :=
  hC.le_bits_of_distinguishable (family N) (fun m => ⟨small_family N m, bounded_family N m⟩)
    (fun _ _ => distinguishable_family_bounded I) hn

/-- Each online checker has a bit bound on the small and bounded inputs. -/
theorem exists_usesBits_bounded (C : OnlineChecker ℕ ℕ) (N : ℕ) :
    ∃ n, C.UsesBits (fun l => Small l ∧ Bounded N l) n :=
  C.exists_usesBits_of_finite (finite_small_bounded N)

/--
The hypotheses of `le_bits_bounded` can hold. The rerun of the search checker is correct on the
small and bounded inputs, and some number of bits is sufficient for its states.
-/
theorem rerun_search_bounded (I : Level) (N : ℕ) :
    (Reference.search I : OfflineChecker ℕ ℕ).rerun.Monitors I (fun l => Small l ∧ Bounded N l) ∧
      ∃ n, (Reference.search I : OfflineChecker ℕ ℕ).rerun.UsesBits
        (fun l => Small l ∧ Bounded N l) n :=
  ⟨(Reference.search_decides I).rerun_monitors.mono fun _ _ => trivial, exists_usesBits_bounded _ N⟩

/--
For each `N`, an online checker with a finite number of states is correct on the small and bounded
inputs. By `not_finite_small`, no such checker is correct on all small inputs.
-/
theorem exists_finite_monitors_bounded (I : Level) (N : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors I fun l => Small l ∧ Bounded N l :=
  exists_finite_monitors I (fun _ _ hp h => ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩)
    (finite_small_bounded N)

/-! ### Inputs with no bound on the values -/

/-- Session 0 writes the value `a + 1` to key 1. Then session 1 writes the value `c + 1` to
key 1. -/
def twoWriters (a c : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 1 (a + 1)]⟩⟩, ⟨1, ⟨[.write 1 (c + 1)]⟩⟩]

/--
The continuation for `twoWriters`. Session 0 writes the value 0 to the two keys. Then session 1
reads the value 0 of key 0 and the value `v + 1` of key 1.
-/
def oldValueReader (v : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, reader 0 (v + 1)]

/-- Let `a ≠ c`, and let `v` be `a` or `c`. Then the two writers and the continuation are a small
input. The reader reads key 1 from one of the two writers. -/
theorem small_twoWriters_oldValueReader {a c v : ℕ} (hac : a ≠ c) (hv : v = a ∨ v = c) :
    Small (twoWriters a c ++ oldValueReader v) := by
  have hw : Admissible.writerFirst (twoWriters a c ++ [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩]) := by
    refine Admissible.writerFirst_of_extReads_eq_nil (differentiated_ofTrace_iff.mpr ?_) ?_
    · simp only [twoWriters, List.cons_append, List.nil_append, List.pairwise_cons,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Txn.lastWrite,
        Txn.bufAux, Function.update_apply, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
        implies_true]
      refine ⟨⟨fun k w => ?_, fun k w => ?_⟩, fun k w => ?_⟩ <;> split_ifs <;> simp <;> omega
    · simp only [twoWriters, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  have e : twoWriters a c ++ oldValueReader v =
      twoWriters a c ++ [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩] ++ [reader 0 (v + 1)] := rfl
  refine ⟨?_, by simp [twoWriters, oldValueReader, reader]⟩
  rw [e]
  refine Admissible.writerFirst_concat_iff.mpr ⟨hw, differentiated_ofTrace_concat_iff.mpr
    ⟨hw.1, fun _ _ k w _ => by simp [reader_lastWrite]⟩, rfl, fun kv hkv => ?_⟩
  refine writer?_ofTrace_isSome_iff.mpr ?_
  simp only [reader_extReads, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl
  · exact ⟨⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, by simp, rfl⟩
  · rcases hv with rfl | rfl
    · exact ⟨⟨0, ⟨[.write 1 (v + 1)]⟩⟩, by simp [twoWriters], rfl⟩
    · exact ⟨⟨1, ⟨[.write 1 (v + 1)]⟩⟩, by simp [twoWriters], rfl⟩

/--
Let `a ≠ c` and `c ≠ d`. Then the inputs `twoWriters a c` and `twoWriters c d` are distinguishable
for each level on the small inputs. In the continuation, session 0 writes 0 to the two keys. Then
session 1 reads the value 0 of key 0 and the value `c + 1` of key 1.

* After the first input, session 1 wrote `c + 1`. It can commit its write after the writes of
  session 0. Thus the history satisfies each level.
* After the second input, session 0 wrote `c + 1` before it wrote 0. The reader sees the new value
  of key 0 and the old value of key 1. Thus the history violates each level.
-/
theorem distinguishable_twoWriters (I : Level) {a c d : ℕ} (hac : a ≠ c) (hcd : c ≠ d) :
    Distinguishable I Small (twoWriters a c) (twoWriters c d) := by
  have h₁ := small_twoWriters_oldValueReader hac (Or.inr (rfl : c = c))
  have h₂ := small_twoWriters_oldValueReader hcd (Or.inl (rfl : c = c))
  have hs : ofTrace (twoWriters a c ++ oldValueReader c) ⊨ .ser := by
    refine sat_ser_of_exec (l' := [⟨0, ⟨[.write 1 (a + 1)]⟩⟩, ⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩,
      ⟨1, ⟨[.write 1 (c + 1)]⟩⟩, reader 0 (c + 1)]) (fun s => ?_) h₁.1.1 ?_
    · by_cases h₀ : 0 = s
      · subst h₀
        rfl
      · by_cases h : 1 = s <;> simp [twoWriters, oldValueReader, reader, h₀, h]
    · simp [reader, execAll, Txn.exec, runOps]
  have hn : ¬ ofTrace (twoWriters c d ++ oldValueReader c) ⊨ I := by
    refine not_sat_ofTrace_of_stale_read (a := ⟨0, ⟨[.write 1 (c + 1)]⟩⟩)
      (b := ⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩) (r := reader 0 (c + 1)) (k := 1) (v := c + 1)
      (k' := 0) (v' := 0) h₂.1.1 ?_ rfl (by simp [oldValueReader]) (List.Sublist.refl _) rfl rfl
      (by decide) I
    exact .cons_cons _ (.cons _ (List.singleton_sublist.mpr List.mem_cons_self))
  exact ⟨oldValueReader c, h₁, h₂, fun e => hn (e.mp (hs.mono (by cases I <;> decide)))⟩

/--
Let the online checker `C` be correct for a level on all small inputs. Let the set `P` contain each
input `twoWriters a c` with `a ≠ c`. Then no number of bits is sufficient for the states of `C` on
`P`.

The proof assumes a code. For each `a`, it collects the codes of the inputs `twoWriters a c` with
`a ≠ c`. The number of sets of codes is finite. Thus two different numbers `a` and `c` have the same
set. Then some input `twoWriters c d` with `c ≠ d` has the code of `twoWriters a c`, but the two
inputs are distinguishable.
-/
theorem not_usesBits_of_twoWriters (hC : C.Monitors I Small)
    (hP : ∀ a c, a ≠ c → P (twoWriters a c)) (n : ℕ) : ¬ C.UsesBits P n := by
  rintro ⟨enc, henc⟩
  let codes : ℕ → Set (Fin (2 ^ n)) := fun a =>
    {z | ∃ c, a ≠ c ∧ enc (C.run (twoWriters a c)) = z}
  obtain ⟨a, c, hac, heq⟩ := Finite.exists_ne_map_eq_of_infinite codes
  have hmem : enc (C.run (twoWriters a c)) ∈ codes a := ⟨c, hac, rfl⟩
  rw [heq] at hmem
  obtain ⟨d, hcd, hcode⟩ := hmem
  exact hC.run_ne_of_distinguishable (distinguishable_twoWriters I hac hcd)
    (henc _ _ (hP a c hac) (hP c d hcd) hcode.symm)

/--
**No bit bound on the small inputs with at most `m ≥ 2` operations.** Let the online checker `C` be
correct for a level on a set `A` that contains the small inputs. Let `m ≥ 2`. No number of bits is
sufficient for the states of `C` on the small inputs with at most `m` operations.
-/
theorem not_usesBits_small_ops_le (hA : ∀ l, Small l → A l) (hC : C.Monitors I A) (hm : 2 ≤ m)
    (n : ℕ) : ¬ C.UsesBits (fun l => Small l ∧ (Params.ofTrace l).ops ≤ m) n :=
  not_usesBits_of_twoWriters (hC.mono hA) (fun _ _ hac =>
    ⟨(small_twoWriters_oldValueReader hac (Or.inl rfl)).of_prefix (List.prefix_append _ _), hm⟩) n

/--
Let the online checker `C` be correct for a level on a set `A` that contains the small inputs. Let
`m ≥ 2`. No number of bits is sufficient for the states of `C` on all inputs with at most `m`
operations.
-/
theorem not_usesBits_ops_le (hA : ∀ l, Small l → A l) (hC : C.Monitors I A) (hm : 2 ≤ m) (n : ℕ) :
    ¬ C.UsesBits (fun l => (Params.ofTrace l).ops ≤ m) n :=
  fun h => not_usesBits_small_ops_le hA hC hm n (h.mono fun _ hl => hl.2)

/-- The statement of `not_usesBits_ops_le` for a checker that is correct on the clean inputs. -/
theorem not_usesBits_ops_le_clean (hC : C.Monitors I Targets.Clean) (hm : 2 ≤ m) (n : ℕ) :
    ¬ C.UsesBits (fun l => (Params.ofTrace l).ops ≤ m) n :=
  not_usesBits_ops_le (fun _ h => h.clean) hC hm n

end IsolationMonitoring.TwoKeys
