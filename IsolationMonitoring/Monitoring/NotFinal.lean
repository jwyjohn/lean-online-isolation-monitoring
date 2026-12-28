module

public import IsolationMonitoring.Monitoring.Trace

/-!
# A satisfied verdict is never final

A violation of an isolation level is final on differentiated inputs. If the longer input is
differentiated (for example, if it is clean), then a violation in a prefix is a violation of the
longer input. This file proves that satisfaction is not final. Each clean input has a clean
extension with three more transactions that violates Read Committed, and thus all six levels. If
the input is writer-first, then a writer-first extension with these properties exists.

## The extension

Let `x` be a key. Let `a` and `b` be two different values that no transaction of the input has as
its last write of `x`. The extension has three transactions:

* `A = [w(x, a)]` in session `s`;
* `B = [r(x, a), w(x, b)]` in session `s`;
* `R = [r(x, b), r(x, a)]` in session `s'`.

`B` comes after `A` in session `s`, and `B` reads from `A`. Thus `A` is before `B` in each commit
order. `R` reads `x` from `B` and then reads `x` from `A`, so Read Committed puts `B` before `A`.
Thus no commit order exists. The argument is correct for all `s` and `s'`. They can be sessions of
the input or new sessions, and they can be equal.

## Main definitions

* `NotFinal.Unwritten H k v`: no transaction of `H` has `v` as its last write of key `k`.
* `NotFinal.extension x a b s s'`: the three arrivals `A`, `B`, and `R`.
* `NotFinal.IsBadPrefix I A l`: each admissible extension of `l` violates the level `I`.
* `NotFinal.IsGoodPrefix I A l`: each admissible extension of `l` satisfies the level `I`.

## Main statements

* `NotFinal.not_sat_append_extension`: if the extended input is differentiated, then it violates
  each level.
* `NotFinal.selfContained_append_extension`, `NotFinal.prefixResolved_append_extension`,
  `NotFinal.writerFirst_append_extension`: the extension with two different unwritten values keeps
  each of the three assumptions about the input.
* `NotFinal.exists_violating_extension`, `NotFinal.exists_violating_extension_writerFirst`,
  `NotFinal.exists_violating_extension_prefixResolved`: each admissible input of natural numbers
  has an admissible extension with three more transactions that violates each level.
* `NotFinal.exists_violating_extension_of_infinite`,
  `NotFinal.exists_violating_extension_writerFirst_of_infinite`,
  `NotFinal.exists_violating_extension_prefixResolved_of_infinite`: the same statements for each
  nonempty key type and each infinite value type.
* `NotFinal.exists_verdict_false`, `NotFinal.exists_verdict_false_writerFirst`,
  `NotFinal.exists_verdict_false_prefixResolved`: let an online checker be correct on the
  admissible inputs. Then it reports a violation on some admissible extension of each admissible
  input.
* `NotFinal.violation_final_and_satisfaction_not_final`: the summary for one level and the clean
  inputs.
* `NotFinal.isBadPrefix_iff`, `NotFinal.not_isGoodPrefix`: a clean input is a bad prefix if and
  only if it violates the level, and no clean input is a good prefix.
* `NotFinal.verdict_final_iff_false`: let an online checker be correct on clean inputs. Then its
  verdict after a clean input is final if and only if the verdict is `false`.
-/

@[expose] public section

namespace IsolationMonitoring.NotFinal

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)} {x : κ} {a b : ν}

/-! ### General lemmas -/

/-- No transaction of `H` has the value `v` as its last write of key `k`. -/
def Unwritten (H : History κ ν) (k : κ) (v : ν) : Prop :=
  ∀ t ∈ H, (H.txn t).lastWrite k ≠ some v

omit [DecidableEq ν] in
/-- A value is unwritten if and only if no arrival has it as its last write of the key. -/
theorem unwritten_ofTrace_iff {k : κ} {v : ν} :
    Unwritten (ofTrace l) k v ↔ ∀ c ∈ l, c.txn.lastWrite k ≠ some v := by
  simpa only [Unwritten, mem_ids] using
    forall_ids_ofTrace_iff (P := fun T => T.lastWrite k ≠ some v)

omit [DecidableEq ν] in
/-- If the value type is infinite, two different values are unwritten for each key. -/
theorem exists_unwritten [Infinite ν] (H : History κ ν) (k : κ) :
    ∃ a b : ν, a ≠ b ∧ Unwritten H k a ∧ Unwritten H k b := by
  classical
  let used : Finset ν := (H.ids.filterMap fun t => (H.txn t).lastWrite k).toFinset
  have key : ∀ v, v ∉ used → Unwritten H k v := by
    intro v hv t ht heq
    exact hv (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨t, mem_ids.mpr ht, heq⟩))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset used
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a used)
  rw [Finset.mem_insert, not_or] at hb
  exact ⟨a, b, fun h => hb.1 h.symm, key a ha, key b hb.2⟩

/-! ### The three transactions -/

/-- The transaction `A`: it writes `a` to `x`. -/
def txnA (x : κ) (a : ν) : Txn κ ν := ⟨[.write x a]⟩

/-- The transaction `B`: it reads `a` from `x` and then writes `b` to `x`. -/
def txnB (x : κ) (a b : ν) : Txn κ ν := ⟨[.read x a, .write x b]⟩

/-- The transaction `R`: it reads `b` from `x` and then reads `a` from `x`. -/
def txnR (x : κ) (a b : ν) : Txn κ ν := ⟨[.read x b, .read x a]⟩

/--
The three arrivals of the extension. `A = [w(x, a)]` and `B = [r(x, a), w(x, b)]` arrive in session
`s`, and then `R = [r(x, b), r(x, a)]` arrives in session `s'`.

The definition has no condition on the values. The list is a violating extension of a differentiated
input if `a` and `b` are different and `Unwritten` for `x`. Without these conditions, a violation
is not certain. For example, if `a = b`, then the extension of the empty input satisfies each level.
-/
def extension (x : κ) (a b : ν) (s s' : ℕ) : List (Arrival κ ν) :=
  [⟨s, txnA x a⟩, ⟨s, txnB x a b⟩, ⟨s', txnR x a b⟩]

omit [DecidableEq κ] [DecidableEq ν] in
/-- The extension has three transactions. -/
@[simp] theorem length_extension (x : κ) (a b : ν) (s s' : ℕ) :
    (extension x a b s s').length = 3 := rfl

section Txns

variable (x : κ) (a b : ν)

omit [DecidableEq ν]

theorem lastWrite_txnA (k : κ) : (txnA x a).lastWrite k = if k = x then some a else none := by
  simp [txnA, Txn.lastWrite, Txn.bufAux, Function.update_apply]

theorem lastWrite_txnB (k : κ) : (txnB x a b).lastWrite k = if k = x then some b else none := by
  simp [txnB, Txn.lastWrite, Txn.bufAux, Function.update_apply]

theorem lastWrite_txnR (k : κ) : (txnR x a b).lastWrite k = none := rfl

theorem extReads_txnA : (txnA x a).extReads = [] := rfl

theorem extReads_txnB : (txnB x a b).extReads = [(x, a)] := rfl

theorem extReads_txnR : (txnR x a b).extReads = [(x, b), (x, a)] := rfl

end Txns

/-! ### The violation -/

/--
If the extended input is differentiated, then it violates each of the six levels. The transaction
`R` reads the last write of `B` and later reads the last write of `A`.
-/
theorem not_sat_append_extension (s s' : ℕ)
    (hd : (ofTrace (l ++ extension x a b s s')).Differentiated) (I : Level) :
    ¬ ofTrace (l ++ extension x a b s s') ⊨ I :=
  not_sat_ofTrace_of_stale_read (a := ⟨s, txnA x a⟩) (b := ⟨s, txnB x a b⟩)
    (r := ⟨s', txnR x a b⟩) hd
    ((List.prefix_append [_, _] [_]).sublist.trans (List.sublist_append_right l _)) rfl
    (by simp [extension]) (List.Sublist.refl _) (by simp [lastWrite_txnA])
    (by simp [lastWrite_txnB]) (List.mem_singleton_self x) I

/-! ### The extension is admissible -/

omit [DecidableEq ν] in
/-- The extension with two different unwritten values keeps the history differentiated. -/
theorem differentiated_append_extension (hd : (ofTrace l).Differentiated) (hab : a ≠ b)
    (ha : Unwritten (ofTrace l) x a) (hb : Unwritten (ofTrace l) x b) (s s' : ℕ) :
    (ofTrace (l ++ extension x a b s s')).Differentiated := by
  rw [unwritten_ofTrace_iff] at ha hb
  rw [differentiated_ofTrace_iff] at hd ⊢
  refine List.pairwise_append.mpr ⟨hd, ?_, fun c hc d hd' k v hv hw => ?_⟩
  · simp [extension, lastWrite_txnA, lastWrite_txnB, lastWrite_txnR, hab.symm]
  · simp only [extension, List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with rfl | rfl | rfl
    · simp only [lastWrite_txnA, Option.ite_none_right_eq_some, Option.some.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ha c hc hv
    · simp only [lastWrite_txnB, Option.ite_none_right_eq_some, Option.some.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact hb c hc hv
    · simp [lastWrite_txnR] at hw

/-- The extension keeps the history internally consistent. -/
theorem intConsistent_append_extension (hi : (ofTrace l).IntConsistent) (x : κ) (a b : ν)
    (s s' : ℕ) : (ofTrace (l ++ extension x a b s s')).IntConsistent := by
  rw [intConsistent_ofTrace_iff] at hi ⊢
  refine List.forall_mem_append.mpr ⟨hi, ?_⟩
  simp only [extension, List.forall_mem_cons]
  exact ⟨rfl, rfl, rfl, by simp⟩

/--
Let each external read of the input have a writer in the input. Then each external read has a
writer after each prefix of the extension.
-/
theorem readsResolved_append_prefix (hr : (ofTrace l).ReadsResolved) {s s' : ℕ}
    {q : List (Arrival κ ν)} (hq : q <+: extension x a b s s') :
    (ofTrace (l ++ q)).ReadsResolved := by
  rw [readsResolved_ofTrace_iff] at hr ⊢
  refine List.forall_mem_append.mpr ⟨fun c hc kv hkv => ?_, fun c hc kv hkv => ?_⟩
  · obtain ⟨d, hd, hv⟩ := hr c hc kv hkv
    exact ⟨d, List.mem_append_left _ hd, hv⟩
  · suffices h : ∃ d ∈ q, d.txn.lastWrite kv.1 = some kv.2 by
      obtain ⟨d, hd, hv⟩ := h
      exact ⟨d, List.mem_append_right _ hd, hv⟩
    rw [← List.mem_inits] at hq
    simp only [extension, List.inits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    · subst hc
      simp [extReads_txnA] at hkv
    · rcases hc with rfl | rfl
      · simp [extReads_txnA] at hkv
      · simp only [extReads_txnB, List.mem_singleton] at hkv
        simp [hkv, lastWrite_txnA]
    · rcases hc with rfl | rfl | rfl
      · simp [extReads_txnA] at hkv
      · simp only [extReads_txnB, List.mem_singleton] at hkv
        simp [hkv, lastWrite_txnA]
      · simp only [extReads_txnR, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp [lastWrite_txnA, lastWrite_txnB]

/--
Let the input be self-contained and internally consistent. Then the extension with two different
unwritten values is self-contained and internally consistent. The three new transactions are one
batch.
-/
theorem selfContained_append_extension (h : Admissible.selfContained l)
    (hi : (ofTrace l).IntConsistent) (hab : a ≠ b) (ha : Unwritten (ofTrace l) x a)
    (hb : Unwritten (ofTrace l) x b) (s s' : ℕ) :
    Admissible.selfContained (l ++ extension x a b s s') ∧
      (ofTrace (l ++ extension x a b s s')).IntConsistent := by
  obtain ⟨S, rfl, hS, hd⟩ := h
  have htr : Stream.trace (S ++ [extension x a b s s']) = S.trace ++ extension x a b s s' := by
    simp [Stream.trace]
  refine ⟨⟨S ++ [extension x a b s s'], htr, fun S' hS' => ?_, ?_⟩,
    intConsistent_append_extension hi x a b s s'⟩
  · rcases List.prefix_concat_iff.mp hS' with rfl | hS'
    · rw [Stream.history, htr]
      exact readsResolved_append_prefix hS.readsResolved (List.prefix_refl _)
    · exact hS S' hS'
  · rw [Stream.history, htr]
    exact differentiated_append_extension hd hab ha hb s s'

/--
Let the input satisfy `prefixResolved`. Then the extension with two different unwritten values
satisfies `prefixResolved`.
-/
theorem prefixResolved_append_extension (h : Admissible.prefixResolved l) (hab : a ≠ b)
    (ha : Unwritten (ofTrace l) x a) (hb : Unwritten (ofTrace l) x b) (s s' : ℕ) :
    Admissible.prefixResolved (l ++ extension x a b s s') := by
  refine ⟨differentiated_append_extension h.differentiated hab ha hb s s',
    intConsistent_append_extension h.intConsistent x a b s s', fun p hp => ?_⟩
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append l _) with hpl | ⟨q, rfl⟩
  · exact h.2.2 p hpl
  · exact readsResolved_append_prefix h.readsResolved ((List.prefix_append_right_inj l).mp hp)

/--
The extension of a writer-first input with two different unwritten values is writer-first. `B`
reads from `A`, and `R` reads from `B` and from `A`. Thus each new read has an earlier writer.
-/
theorem writerFirst_append_extension (h : Admissible.writerFirst l) (hab : a ≠ b)
    (ha : Unwritten (ofTrace l) x a) (hb : Unwritten (ofTrace l) x b) (s s' : ℕ) :
    Admissible.writerFirst (l ++ extension x a b s s') := by
  obtain ⟨hp, hown⟩ := Admissible.writerFirst_iff_prefixResolved_and.mp h
  refine Admissible.writerFirst_iff_prefixResolved_and.mpr
    ⟨prefixResolved_append_extension hp hab ha hb s s', List.forall_mem_append.mpr ⟨hown, ?_⟩⟩
  simp [extension, extReads_txnA, extReads_txnB, extReads_txnR, lastWrite_txnB, lastWrite_txnR,
    hab.symm]

/-! ### A violating extension exists -/

/--
Let the key type be nonempty and let the value type be infinite. Each self-contained and
internally consistent input has an extension with three more transactions that is also
self-contained and internally consistent. The extension violates all six levels.
-/
theorem exists_violating_extension_of_infinite [Nonempty κ] [Infinite ν]
    {l : List (Arrival κ ν)} (h : Admissible.selfContained l) (hi : (ofTrace l).IntConsistent) :
    ∃ w : List (Arrival κ ν), w.length = 3 ∧
      (Admissible.selfContained (l ++ w) ∧ (ofTrace (l ++ w)).IntConsistent) ∧
        ∀ I : Level, ¬ ofTrace (l ++ w) ⊨ I := by
  obtain ⟨x⟩ := ‹Nonempty κ›
  obtain ⟨a, b, hab, ha, hb⟩ := exists_unwritten (ofTrace l) x
  have hc := selfContained_append_extension h hi hab ha hb 0 1
  exact ⟨extension x a b 0 1, rfl, hc, not_sat_append_extension 0 1 hc.1.differentiated⟩

/--
Let the key type be nonempty and let the value type be infinite. Each writer-first input has a
writer-first extension with three more transactions that violates each of the six levels.
-/
theorem exists_violating_extension_writerFirst_of_infinite [Nonempty κ] [Infinite ν]
    {l : List (Arrival κ ν)} (h : Admissible.writerFirst l) :
    ∃ w : List (Arrival κ ν), w.length = 3 ∧ Admissible.writerFirst (l ++ w) ∧
      ∀ I : Level, ¬ ofTrace (l ++ w) ⊨ I := by
  obtain ⟨x⟩ := ‹Nonempty κ›
  obtain ⟨a, b, hab, ha, hb⟩ := exists_unwritten (ofTrace l) x
  have hc := writerFirst_append_extension h hab ha hb 0 1
  exact ⟨extension x a b 0 1, rfl, hc, not_sat_append_extension 0 1 hc.differentiated⟩

/--
Let the key type be nonempty and let the value type be infinite. Each input that satisfies
`prefixResolved` has an extension with three more transactions that also satisfies it. The
extension violates all six levels.
-/
theorem exists_violating_extension_prefixResolved_of_infinite [Nonempty κ] [Infinite ν]
    {l : List (Arrival κ ν)} (h : Admissible.prefixResolved l) :
    ∃ w : List (Arrival κ ν), w.length = 3 ∧ Admissible.prefixResolved (l ++ w) ∧
      ∀ I : Level, ¬ ofTrace (l ++ w) ⊨ I := by
  obtain ⟨x⟩ := ‹Nonempty κ›
  obtain ⟨a, b, hab, ha, hb⟩ := exists_unwritten (ofTrace l) x
  have hc := prefixResolved_append_extension h hab ha hb 0 1
  exact ⟨extension x a b 0 1, rfl, hc, not_sat_append_extension 0 1 hc.differentiated⟩

/--
**A satisfied verdict is never final.** Each clean input has a clean extension with three more
transactions that violates each of the six levels.
-/
theorem exists_violating_extension {l : List (Arrival ℕ ℕ)} (h : Targets.Clean l) :
    ∃ w : List (Arrival ℕ ℕ), w.length = 3 ∧ Targets.Clean (l ++ w) ∧
      ∀ I : Level, ¬ History.ofTrace (l ++ w) ⊨ I :=
  exists_violating_extension_of_infinite h.1 h.2

/--
**A satisfied verdict is never final, writer-first inputs.** Each writer-first input has a
writer-first extension with three more transactions that violates each of the six levels.
-/
theorem exists_violating_extension_writerFirst {l : List (Arrival ℕ ℕ)}
    (h : Admissible.writerFirst l) :
    ∃ w : List (Arrival ℕ ℕ), w.length = 3 ∧ Admissible.writerFirst (l ++ w) ∧
      ∀ I : Level, ¬ History.ofTrace (l ++ w) ⊨ I :=
  exists_violating_extension_writerFirst_of_infinite h

/--
**A satisfied verdict is never final, inputs with resolved reads in each prefix.** Each input that
satisfies `prefixResolved` has an extension with three more transactions that also satisfies it.
The extension violates all six levels.
-/
theorem exists_violating_extension_prefixResolved {l : List (Arrival ℕ ℕ)}
    (h : Admissible.prefixResolved l) :
    ∃ w : List (Arrival ℕ ℕ), w.length = 3 ∧ Admissible.prefixResolved (l ++ w) ∧
      ∀ I : Level, ¬ History.ofTrace (l ++ w) ⊨ I :=
  exists_violating_extension_prefixResolved_of_infinite h

/-! ### Online checkers -/

/--
Each online checker that is correct on clean inputs reports a violation on some clean extension
of each clean input. The extension has three more transactions.
-/
theorem exists_verdict_false {I : Level} {C : OnlineChecker ℕ ℕ} (hC : C.Monitors I Targets.Clean)
    {l : List (Arrival ℕ ℕ)} (h : Targets.Clean l) :
    ∃ w : List (Arrival ℕ ℕ), w.length = 3 ∧ Targets.Clean (l ++ w) ∧
      C.verdictAfter (l ++ w) = false := by
  obtain ⟨w, hlen, hc, hv⟩ := exists_violating_extension h
  exact ⟨w, hlen, hc, hC.complete _ hc (hv I)⟩

/--
Each online checker that is correct on writer-first inputs reports a violation on some
writer-first extension of each writer-first input. The extension has three more transactions.
-/
theorem exists_verdict_false_writerFirst {I : Level} {C : OnlineChecker ℕ ℕ}
    (hC : C.Monitors I Admissible.writerFirst) {l : List (Arrival ℕ ℕ)}
    (h : Admissible.writerFirst l) :
    ∃ w : List (Arrival ℕ ℕ), w.length = 3 ∧ Admissible.writerFirst (l ++ w) ∧
      C.verdictAfter (l ++ w) = false := by
  obtain ⟨w, hlen, hc, hv⟩ := exists_violating_extension_writerFirst h
  exact ⟨w, hlen, hc, hC.complete _ hc (hv I)⟩

/--
Let an online checker be correct on the inputs that satisfy `prefixResolved`. For each such input,
the checker reports a violation on some extension that also satisfies `prefixResolved`. The
extension has three more transactions.
-/
theorem exists_verdict_false_prefixResolved {I : Level} {C : OnlineChecker ℕ ℕ}
    (hC : C.Monitors I Admissible.prefixResolved) {l : List (Arrival ℕ ℕ)}
    (h : Admissible.prefixResolved l) :
    ∃ w : List (Arrival ℕ ℕ), w.length = 3 ∧ Admissible.prefixResolved (l ++ w) ∧
      C.verdictAfter (l ++ w) = false := by
  obtain ⟨w, hlen, hc, hv⟩ := exists_violating_extension_prefixResolved h
  exact ⟨w, hlen, hc, hC.complete _ hc (hv I)⟩

/-! ### Summary: violations are final, satisfaction is not -/

/--
**Each isolation level is a safety property with no good prefix.** The statement has two parts
for each level `I` and the clean inputs.

* A violation is final. If the history of a prefix of a clean input violates `I`, then the
  history of the input violates `I`.
* Satisfaction is not final. Each clean input has a clean extension with three more transactions
  that violates `I`.

Thus, on clean inputs, an online checker can confirm a violation: no clean extension removes it. An
online checker can never confirm satisfaction: after each clean input, a violation is possible.
-/
theorem violation_final_and_satisfaction_not_final (I : Level) :
    (∀ l₁ l₂ : List (Arrival ℕ ℕ), l₁ <+: l₂ → Targets.Clean l₂ → ¬ ofTrace l₁ ⊨ I →
      ¬ ofTrace l₂ ⊨ I) ∧
    ∀ l : List (Arrival ℕ ℕ), Targets.Clean l →
      ∃ w : List (Arrival ℕ ℕ), w.length = 3 ∧ Targets.Clean (l ++ w) ∧
        ¬ ofTrace (l ++ w) ⊨ I := by
  refine ⟨fun l₁ l₂ hpre h₂ hv => ?_, fun l h => ?_⟩
  · exact not_sat_of_le (ofTrace_le_of_prefix hpre) h₂.1.differentiated hv
  · obtain ⟨w, hlen, hc, hv⟩ := exists_violating_extension h
    exact ⟨w, hlen, hc, hv I⟩

/--
A bad prefix: each admissible extension of `l` violates the level `I`. The extension can be
empty. If `l` has no admissible extension, then `l` is a bad prefix and also a good prefix. For
example, no extension is clean if two transactions of `l` have the same last write of a key.
-/
def IsBadPrefix (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  ∀ w, A (l ++ w) → ¬ ofTrace (l ++ w) ⊨ I

/--
A good prefix: each admissible extension of `l` satisfies the level `I`. The extension can be
empty. If `l` has no admissible extension, then `l` is a good prefix and also a bad prefix.
-/
def IsGoodPrefix (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  ∀ w, A (l ++ w) → ofTrace (l ++ w) ⊨ I

/-- An admissible input is not a bad prefix and a good prefix at the same time. -/
theorem not_isBadPrefix_and_isGoodPrefix {I : Level} {A : List (Arrival κ ν) → Prop} (h : A l) :
    ¬ (IsBadPrefix I A l ∧ IsGoodPrefix I A l) := by
  rintro ⟨hb, hg⟩
  have h' : A (l ++ []) := by rwa [List.append_nil]
  exact hb [] h' (hg [] h')

/-- A clean input is a bad prefix if and only if its history violates the level. -/
theorem isBadPrefix_iff {I : Level} {l : List (Arrival ℕ ℕ)} (h : Targets.Clean l) :
    IsBadPrefix I Targets.Clean l ↔ ¬ ofTrace l ⊨ I := by
  constructor
  · intro hb
    simpa using hb [] (by simpa using h)
  · intro hv w hw
    exact (violation_final_and_satisfaction_not_final I).1 l _ (List.prefix_append l w) hw hv

/-- No clean input is a good prefix. -/
theorem not_isGoodPrefix {I : Level} {l : List (Arrival ℕ ℕ)} (h : Targets.Clean l) :
    ¬ IsGoodPrefix I Targets.Clean l := by
  intro hg
  obtain ⟨w, -, hc, hv⟩ := exists_violating_extension h
  exact hv I (hg w hc)

/--
Let an online checker be correct on clean inputs, and let the input `l` be clean. Then the verdict
after `l` is final if and only if it is `false`. The verdict after `l` is final if it is the same
after each clean extension of `l`.
-/
theorem verdict_final_iff_false {I : Level} {C : OnlineChecker ℕ ℕ}
    (hC : C.Monitors I Targets.Clean) {l : List (Arrival ℕ ℕ)} (h : Targets.Clean l) :
    (∀ w, Targets.Clean (l ++ w) → C.verdictAfter (l ++ w) = C.verdictAfter l) ↔
      C.verdictAfter l = false := by
  constructor
  · intro hfin
    obtain ⟨w, -, hc, hv⟩ := exists_verdict_false hC h
    rw [← hfin w hc, hv]
  · intro hf w hw
    rw [hf]
    exact hC.verdict_false_of_prefix (List.prefix_append l w) h hw hw.1.differentiated hf

end IsolationMonitoring.NotFinal
