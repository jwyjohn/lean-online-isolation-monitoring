module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.Forget.Insert
public import IsolationMonitoring.Monitoring.Trace

/-!
# Smaller states and distinguishable inputs

A checker forgets data if it joins two states. This file shows when this is correct. Let a rule for
joined inputs be a stable equivalence relation. "Stable" has this meaning: if the rule joins two
inputs, it also joins them after each new arrival. A correct checker can obey the rule if and only
if the rule joins no two distinguishable inputs. The relation "the checker is in the same state" is
a stable equivalence relation for each checker.

A rule that is stable but not an equivalence relation is not sufficient. The relation "not
distinguishable" is stable, and it joins no two distinguishable inputs. But it is not transitive on
clean inputs, and no correct checker on clean inputs can obey it. For this reason, the main
statements start from a stable equivalence relation.

## Main definitions

* `Forget.quotientChecker r hr V`: the checker whose states are the classes of the stable
  equivalence relation `r` on inputs, with the verdict function `V`.
* `Forget.SameShape a b`: the arrivals `a` and `b` have the same session, the same written keys,
  and the same external reads.
* `Forget.twoWrites x y`: one session writes `x` and then `y` to the key `0`.

## Main statements

* `Forget.not_distinguishable_of_run_eq`: if a correct checker is in the same state after two
  inputs, the two inputs are not distinguishable.
* `Forget.not_distinguishable_of_state_map`: let the state of a correct checker `D` be a function
  `f` of the state of a checker `C`. Then `f` joins no two states of distinguishable inputs.
* `Forget.exists_monitors_iff`: let `r` be a stable equivalence relation. A correct checker that
  joins the inputs of each class exists if and only if no two inputs of a class are
  distinguishable.
* `Forget.exists_monitors_state_map_iff`: the same statement for a function on the states of a
  checker that agrees with the steps of the checker.
* `Forget.exists_monitors_run_eq_iff`: let two inputs have the same length. A correct checker that
  joins the two inputs exists if and only if they are not distinguishable.
* `Forget.not_distinguishable_of_sameShape`: let two inputs have the same shape and no last write
  in common. Then they are not distinguishable on clean inputs.
* `Forget.not_distinguishable_not_transitive`: let `A` contain each writer-first input, and let each
  input in `A` be clean. Then **the relation "not distinguishable" is not transitive** on `A`, for
  each level.
* `Forget.not_exists_monitors_join`: let `A` contain each writer-first input, and let each input in
  `A` be clean. Then no correct checker on `A` joins all pairs of inputs that are not
  distinguishable on `A`.

## General lemmas

* `Forget.not_distinguishable_self`, `Forget.distinguishable_symm`: no input is distinguishable from
  itself, and the relation "distinguishable" is symmetric.
* `Forget.distinguishable_of_append`: two inputs are distinguishable if they are distinguishable
  after the same new arrivals.
* `Forget.not_distinguishable_of_not_sat`: let each admissible input be differentiated. Then two
  inputs with a violation are not distinguishable.
-/

@[expose] public section

namespace IsolationMonitoring.Forget

open History OnlineChecker

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level}
  {A : List (Arrival κ ν) → Prop} {l₁ l₂ : List (Arrival κ ν)}

/-! ### General lemmas -/

/-- No input is distinguishable from itself. -/
theorem not_distinguishable_self (l : List (Arrival κ ν)) : ¬ Distinguishable I A l l :=
  fun ⟨_, _, _, hne⟩ => hne Iff.rfl

/-- The relation "distinguishable" is symmetric. -/
theorem distinguishable_symm (h : Distinguishable I A l₁ l₂) : Distinguishable I A l₂ l₁ := by
  obtain ⟨w, h₁, h₂, hne⟩ := h
  exact ⟨w, h₂, h₁, fun e => hne e.symm⟩

/-- If two inputs are distinguishable after the same arrivals `w`, they are distinguishable. -/
theorem distinguishable_of_append {w : List (Arrival κ ν)}
    (h : Distinguishable I A (l₁ ++ w) (l₂ ++ w)) : Distinguishable I A l₁ l₂ := by
  obtain ⟨w', h₁, h₂, hne⟩ := h
  rw [List.append_assoc] at h₁ h₂
  rw [List.append_assoc, List.append_assoc] at hne
  exact ⟨w ++ w', h₁, h₂, hne⟩

/-- Let each admissible input be differentiated. Then a violation is final, and two inputs with a
violation are not distinguishable. -/
theorem not_distinguishable_of_not_sat (hA : ∀ l, A l → (ofTrace l).Differentiated)
    (h₁ : ¬ ofTrace l₁ ⊨ I) (h₂ : ¬ ofTrace l₂ ⊨ I) : ¬ Distinguishable I A l₁ l₂ := by
  rintro ⟨w, hw₁, hw₂, hne⟩
  have hp : ∀ l, l <+: l ++ w := fun l => List.prefix_append l w
  exact hne (iff_of_false (not_sat_of_le (ofTrace_le_of_prefix (hp l₁)) (hA _ hw₁) h₁)
    (not_sat_of_le (ofTrace_le_of_prefix (hp l₂)) (hA _ hw₂) h₂))

/-! ### Functions of the state -/

/-- If a correct checker is in the same state after two inputs, the two inputs are not
distinguishable. -/
theorem not_distinguishable_of_run_eq {C : OnlineChecker κ ν} (h : C.Monitors I A)
    (he : C.run l₁ = C.run l₂) : ¬ Distinguishable I A l₁ l₂ :=
  fun hd => h.run_ne_of_distinguishable hd he

/--
Let the state of the checker `D` be the function `f` of the state of the checker `C`. If `D` is
correct, then `f` joins no two states of distinguishable inputs.
-/
theorem not_distinguishable_of_state_map {C D : OnlineChecker κ ν} (f : C.State → D.State)
    (hf : ∀ l, D.run l = f (C.run l)) (hD : D.Monitors I A)
    (he : f (C.run l₁) = f (C.run l₂)) : ¬ Distinguishable I A l₁ l₂ :=
  not_distinguishable_of_run_eq hD (by rw [hf, hf, he])

/-! ### Stable equivalence relations -/

omit [DecidableEq κ] [DecidableEq ν] in
/-- The checker whose states are the classes of the stable equivalence relation `r`. -/
def quotientChecker (r : Setoid (List (Arrival κ ν)))
    (hr : ∀ l₁ l₂ a, r l₁ l₂ → r (l₁ ++ [a]) (l₂ ++ [a])) (V : Quotient r → Bool) :
    OnlineChecker κ ν where
  State := Quotient r
  init := Quotient.mk r []
  step q a := Quotient.map (fun l => l ++ [a]) (fun l₁ l₂ h => hr l₁ l₂ a h) q
  verdict := V

omit [DecidableEq κ] [DecidableEq ν] in
/-- The state after the input `l` is the class of `l`. -/
theorem run_quotientChecker (r : Setoid (List (Arrival κ ν)))
    (hr : ∀ l₁ l₂ a, r l₁ l₂ → r (l₁ ++ [a]) (l₂ ++ [a])) (V : Quotient r → Bool)
    (l : List (Arrival κ ν)) : (quotientChecker r hr V).run l = Quotient.mk r l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [run_concat, ih]
    rfl

/--
**Correct state reduction.** Let `r` be an equivalence relation on inputs that is stable under
new arrivals. The two statements are equivalent:

* A correct checker exists that is in the same state after the inputs of each class.
* No two inputs of a class are distinguishable.

The relation `r` is a parameter, because the relation "not distinguishable" is not an equivalence
relation on clean inputs (`not_distinguishable_not_transitive`). The verdict function of the proof
is classical. Thus the statement gives no algorithm.
-/
theorem exists_monitors_iff (r : Setoid (List (Arrival κ ν)))
    (hr : ∀ l₁ l₂ a, r l₁ l₂ → r (l₁ ++ [a]) (l₂ ++ [a])) :
    (∃ C : OnlineChecker κ ν, C.Monitors I A ∧ ∀ l₁ l₂, r l₁ l₂ → C.run l₁ = C.run l₂) ↔
      ∀ l₁ l₂, r l₁ l₂ → ¬ Distinguishable I A l₁ l₂ := by
  classical
  constructor
  · rintro ⟨C, hC, h⟩ l₁ l₂ hl
    exact not_distinguishable_of_run_eq hC (h l₁ l₂ hl)
  · intro h
    refine ⟨quotientChecker r hr fun q =>
      decide (∃ l, Quotient.mk r l = q ∧ A l ∧ ofTrace l ⊨ I), fun l hl => ?_, fun l₁ l₂ hl => ?_⟩
    · rw [verdictAfter, run_quotientChecker]
      change decide (∃ l', Quotient.mk r l' = Quotient.mk r l ∧ A l' ∧ ofTrace l' ⊨ I) = true ↔ _
      rw [decide_eq_true_iff]
      constructor
      · rintro ⟨l', he, hl', hs⟩
        by_contra hns
        refine h l' l (Quotient.exact he) ⟨[], by simpa using hl', by simpa using hl, ?_⟩
        simpa using fun e : ofTrace l' ⊨ I ↔ ofTrace l ⊨ I => hns (e.mp hs)
      · intro hs
        exact ⟨l, rfl, hl, hs⟩
    · rw [run_quotientChecker, run_quotientChecker]
      exact Quotient.sound hl

/--
**Correct state reduction for a checker.** Let `f` be a function on the states of the checker
`C` that agrees with the steps of `C`. The two statements are equivalent:

* A correct checker exists that is in the same state when `f` joins the states of `C`.
* The function `f` joins no two states of distinguishable inputs.
-/
theorem exists_monitors_state_map_iff (C : OnlineChecker κ ν) {S : Type} (f : C.State → S)
    (hf : ∀ x y a, f x = f y → f (C.step x a) = f (C.step y a)) :
    (∃ D : OnlineChecker κ ν, D.Monitors I A ∧
        ∀ l₁ l₂, f (C.run l₁) = f (C.run l₂) → D.run l₁ = D.run l₂) ↔
      ∀ l₁ l₂, f (C.run l₁) = f (C.run l₂) → ¬ Distinguishable I A l₁ l₂ :=
  exists_monitors_iff (Setoid.ker fun l => f (C.run l)) fun l₁ l₂ a h => by
    change f (C.run (l₁ ++ [a])) = f (C.run (l₂ ++ [a]))
    rw [run_concat, run_concat]
    exact hf _ _ a h

/--
**One pair of inputs.** Let two inputs have the same length. A correct checker that is in the same
state after the two inputs exists if and only if the two inputs are not distinguishable.
-/
theorem exists_monitors_run_eq_iff (hlen : l₁.length = l₂.length) :
    (∃ C : OnlineChecker κ ν, C.Monitors I A ∧ C.run l₁ = C.run l₂) ↔
      ¬ Distinguishable I A l₁ l₂ := by
  refine ⟨fun ⟨C, hC, he⟩ => not_distinguishable_of_run_eq hC he, fun h => ?_⟩
  -- The smallest stable relation that joins the two inputs. Each class has at most two inputs.
  let r : List (Arrival κ ν) → List (Arrival κ ν) → Prop := fun x y =>
    x = y ∨ ∃ w, (x = l₁ ++ w ∧ y = l₂ ++ w) ∨ (x = l₂ ++ w ∧ y = l₁ ++ w)
  have hr : Equivalence r := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨w, h | h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨w, Or.inr h.symm⟩
      · exact Or.inr ⟨w, Or.inl h.symm⟩
    · rintro x y z (rfl | ⟨w, hxy⟩) (rfl | ⟨w', hyz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨w', hyz⟩
      · exact Or.inr ⟨w, hxy⟩
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyz with ⟨e, rfl⟩ | ⟨e, rfl⟩
        · obtain ⟨rfl, rfl⟩ := List.append_inj e hlen.symm
          exact Or.inl rfl
        · rw [List.append_cancel_left e]
          exact Or.inl rfl
        · rw [List.append_cancel_left e]
          exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := List.append_inj e hlen
          exact Or.inl rfl
  obtain ⟨C, hC, hjoin⟩ := (exists_monitors_iff (I := I) (A := A) ⟨r, hr⟩ (by
    rintro x y a (rfl | ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w ++ [a], Or.inl ⟨by simp, by simp⟩⟩
    · exact Or.inr ⟨w ++ [a], Or.inr ⟨by simp, by simp⟩⟩)).mpr (by
    rintro x y (rfl | ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact not_distinguishable_self x
    · exact fun hd => h (distinguishable_of_append hd)
    · exact fun hd => h (distinguishable_symm (distinguishable_of_append hd)))
  exact ⟨C, hC, hjoin l₁ l₂ (Or.inr ⟨[], Or.inl ⟨by simp, by simp⟩⟩)⟩

/-! ### Inputs with the same shape -/

omit [DecidableEq ν] in
/-- The two arrivals have the same session, the same written keys, and the same external reads.
The written values can be different. -/
def SameShape (a b : Arrival κ ν) : Prop :=
  a.sid = b.sid ∧ a.txn.writeKeys = b.txn.writeKeys ∧ a.txn.extReads = b.txn.extReads

omit [DecidableEq ν] in
/-- Let two inputs have the same shape. Then each session has the same length in the two
histories. -/
theorem length_session_of_sameShape (h : List.Forall₂ SameShape l₁ l₂) (s : ℕ) :
    ((ofTrace l₁).session s).length = ((ofTrace l₂).session s).length := by
  rw [session_ofTrace, session_ofTrace, List.length_map, List.length_map]
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    rw [List.filter_cons, List.filter_cons, hab.1]
    split <;> simp [ih]

omit [DecidableEq ν] in
/-- Let two inputs have the same shape. Then each transaction has the same written keys and the
same external reads in the two histories. -/
theorem txn_of_sameShape (h : List.Forall₂ SameShape l₁ l₂) (t : TxnId) :
    ((ofTrace l₁).txn t).writeKeys = ((ofTrace l₂).txn t).writeKeys ∧
      ((ofTrace l₁).txn t).extReads = ((ofTrace l₂).txn t).extReads := by
  obtain ⟨s, i⟩ := t
  rw [txn, txn, session_ofTrace, session_ofTrace]
  induction h generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons hab _ ih =>
    rw [List.filter_cons, List.filter_cons, hab.1]
    split
    · cases i with
      | zero => exact hab.2
      | succ i => exact ih i
    · exact ih i

/--
Let two inputs have the same shape and no last write in common. Let `w` be a continuation, and let
the two longer inputs be differentiated. Let each external read have a writer in each of the two
longer inputs. Then the two longer inputs have the same abstract history. In the proof, the writer
of each external read is in `w`, and it has the same identifier in the two histories.
-/
theorem toAbs_eq_of_sameShape (h : List.Forall₂ SameShape l₁ l₂)
    (hne : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ k v, a.txn.lastWrite k = some v → b.txn.lastWrite k ≠ some v)
    {w : List (Arrival κ ν)} (hd₁ : (ofTrace (l₁ ++ w)).Differentiated)
    (hd₂ : (ofTrace (l₂ ++ w)).Differentiated) (hr₁ : (ofTrace (l₁ ++ w)).ReadsResolved)
    (hr₂ : (ofTrace (l₂ ++ w)).ReadsResolved) :
    (ofTrace (l₁ ++ w)).toAbs = (ofTrace (l₂ ++ w)).toAbs := by
  have happ : ∀ w, List.Forall₂ SameShape (l₁ ++ w) (l₂ ++ w) := fun w =>
    List.rel_append h (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, rfl⟩)
  have hmem : ∀ t, t ∈ ofTrace (l₁ ++ w) ↔ t ∈ ofTrace (l₂ ++ w) := fun t => by
    rw [mem_def, mem_def, length_session_of_sameShape (happ w)]
  -- An arrival of `w` gets the same identifier in the two histories.
  have hw : ∀ c ∈ w, ∀ k v, c.txn.lastWrite k = some v →
      (ofTrace (l₁ ++ w)).writer? k v = (ofTrace (l₂ ++ w)).writer? k v := by
    intro c hc k v hv
    obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hc
    rw [← List.append_assoc] at hd₁ hd₂ ⊢
    rw [← List.append_assoc, writer?_ofTrace_split hd₁ hv, writer?_ofTrace_split hd₂ hv]
    exact congrArg (fun n => some (TxnId.mk c.sid n)) (length_session_of_sameShape (happ w₁) c.sid)
  have hso : (ofTrace (l₁ ++ w)).so = (ofTrace (l₂ ++ w)).so := by
    funext a b
    exact propext (and_congr_right fun _ => and_congr_right fun _ => hmem b)
  have hreads : (fun t => ((ofTrace (l₁ ++ w)).txn t).extReads.filterMap
        (ofTrace (l₁ ++ w)).resolve) =
      fun t => ((ofTrace (l₂ ++ w)).txn t).extReads.filterMap (ofTrace (l₂ ++ w)).resolve := by
    funext t
    have he := (txn_of_sameShape (happ w) t).2
    by_cases ht : t ∈ ofTrace (l₁ ++ w)
    · refine List.filterMap_congr he fun kv hkv => ?_
      obtain ⟨a, ha, hav⟩ :=
        writer?_ofTrace_isSome_iff.mp (hr₁ t (mem_ids.mpr ht) kv hkv)
      obtain ⟨b, hb, hbv⟩ :=
        writer?_ofTrace_isSome_iff.mp (hr₂ t (mem_ids.mpr ((hmem t).mp ht)) kv (he ▸ hkv))
      rw [resolve, resolve]
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp hb with hb | hb
        · exact absurd hbv (hne a ha b hb kv.1 kv.2 hav)
        · rw [hw b hb kv.1 kv.2 hbv]
      · rw [hw a ha kv.1 kv.2 hav]
    · rw [txn_of_notMem ht, txn_of_notMem (mt (hmem t).mpr ht)]
      rfl
  unfold toAbs
  rw [hso, hreads, funext fun t => (txn_of_sameShape (happ w) t).1]

/--
**Two inputs with the same shape and no last write in common.** These two inputs are not
distinguishable on clean inputs, for each level.
-/
theorem not_distinguishable_of_sameShape (I : Level) {l₁ l₂ : List (Arrival ℕ ℕ)}
    (h : List.Forall₂ SameShape l₁ l₂)
    (hne : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ k v, a.txn.lastWrite k = some v → b.txn.lastWrite k ≠ some v) :
    ¬ Distinguishable I Targets.Clean l₁ l₂ := by
  rintro ⟨w, h₁, h₂, hiff⟩
  obtain ⟨hd₁, -, hr₁⟩ := Targets.clean_iff.mp h₁
  obtain ⟨hd₂, -, hr₂⟩ := Targets.clean_iff.mp h₂
  exact hiff (iff_of_eq (congrArg (AbsHistory.Sat · I)
    (toAbs_eq_of_sameShape h hne hd₁ hd₂ hr₁ hr₂)))

/-! ### The relation "not distinguishable" is not transitive -/

/-- The session `0` writes `x` and then `y` to the key `0`, in two transactions. -/
def twoWrites (x y : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 x]⟩⟩, ⟨0, ⟨[.write 0 y]⟩⟩]

theorem lastWrite_of_mem_twoWrites {x y k v : ℕ} {a : Arrival ℕ ℕ} (ha : a ∈ twoWrites x y)
    (h : a.txn.lastWrite k = some v) : v = x ∨ v = y := by
  simp only [twoWrites, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;>
    simp only [Txn.lastWrite, Txn.bufAux, Function.update_apply] at h <;> split at h <;> simp_all

/-- Let `twoWrites x y` and `twoWrites z u` have no value in common. Then they are not
distinguishable on clean inputs, for each level. -/
theorem not_distinguishable_twoWrites (I : Level) {x y z u : ℕ}
    (h : ∀ v, v = x ∨ v = y → ¬ (v = z ∨ v = u)) :
    ¬ Distinguishable I Targets.Clean (twoWrites x y) (twoWrites z u) :=
  not_distinguishable_of_sameShape I
    (.cons ⟨rfl, rfl, rfl⟩ (.cons ⟨rfl, rfl, rfl⟩ .nil))
    fun _ ha _ hb _ v hv hv' =>
      h v (lastWrite_of_mem_twoWrites ha hv) (lastWrite_of_mem_twoWrites hb hv')

/--
The two orders of the writes `0` and `1` are distinguishable on writer-first inputs, for each level.
The continuation has two transactions. The first reads the value `0` of key `0` and writes the keys
`0` and `1`. The second reads the key `1` from the first, and then it reads the value `1` of key
`0`. If `0` is the first write, the history satisfies Serializability. If `0` is the second write,
the history violates Read Committed.
-/
theorem distinguishable_twoWrites (I : Level) :
    Distinguishable I Admissible.writerFirst (twoWrites 0 1) (twoWrites 1 0) := by
  refine ⟨[⟨1, ⟨[.read 0 0, .write 0 4, .write 1 4]⟩⟩, ⟨1, ⟨[.read 1 4, .read 0 1]⟩⟩],
    by decide +kernel, by decide +kernel, fun h => ?_⟩
  exact (by decide +kernel : ¬ ofTrace (twoWrites 1 0 ++
      [⟨1, ⟨[.read 0 0, .write 0 4, .write 1 4]⟩⟩, ⟨1, ⟨[.read 1 4, .read 0 1]⟩⟩]) ⊨ .rc)
    ((h.mp (Sat.mono (le_ser I) (by decide +kernel))).mono (rc_le I))

/--
**The relation "not distinguishable" is not transitive.** Let `A` contain each writer-first input,
and let each input in `A` be clean. For each level, three writer-first inputs exist with these
properties. Their histories satisfy Serializability. The first and the second input are not
distinguishable on `A`, and the second and the third input are not distinguishable on `A`. The first
and the third input are distinguishable on `A`.
-/
theorem not_distinguishable_not_transitive (I : Level) {A : List (Arrival ℕ ℕ) → Prop}
    (h₁ : ∀ l, Admissible.writerFirst l → A l) (h₂ : ∀ l, A l → Targets.Clean l) :
    ∃ l₁ l₂ l₃ : List (Arrival ℕ ℕ),
      (∀ l ∈ [l₁, l₂, l₃], Admissible.writerFirst l ∧ ofTrace l ⊨ .ser) ∧
        ¬ Distinguishable I A l₁ l₂ ∧ ¬ Distinguishable I A l₂ l₃ ∧ Distinguishable I A l₁ l₃ := by
  refine ⟨twoWrites 0 1, twoWrites 2 3, twoWrites 1 0, by decide +kernel, ?_, ?_,
    Targets.distinguishable_mono h₁ (distinguishable_twoWrites I)⟩
  · exact fun h => not_distinguishable_twoWrites I (by omega) (Targets.distinguishable_mono h₂ h)
  · exact fun h => not_distinguishable_twoWrites I (by omega) (Targets.distinguishable_mono h₂ h)

/--
**No checker joins all pairs.** Let `A` contain each writer-first input, and let each input in `A`
be clean. Then no correct checker on `A` has this property: it is in the same state after each two
inputs that are not distinguishable on `A`. For one pair of inputs of the same length, a correct
checker that joins the pair exists (`exists_monitors_run_eq_iff`).
-/
theorem not_exists_monitors_join (I : Level) {A : List (Arrival ℕ ℕ) → Prop}
    (h₁ : ∀ l, Admissible.writerFirst l → A l) (h₂ : ∀ l, A l → Targets.Clean l) :
    ¬ ∃ C : OnlineChecker ℕ ℕ, C.Monitors I A ∧
      ∀ l₁ l₂, ¬ Distinguishable I A l₁ l₂ → C.run l₁ = C.run l₂ := by
  rintro ⟨C, hC, hjoin⟩
  obtain ⟨l₁, l₂, l₃, -, h₁₂, h₂₃, h₁₃⟩ := not_distinguishable_not_transitive I h₁ h₂
  exact hC.run_ne_of_distinguishable h₁₃ ((hjoin _ _ h₁₂).trans (hjoin _ _ h₂₃))

end IsolationMonitoring.Forget
