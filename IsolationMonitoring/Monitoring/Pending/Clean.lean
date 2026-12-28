module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.NotFinal
public import IsolationMonitoring.Monitoring.Pending.Completion
public import IsolationMonitoring.Monitoring.Pending.Verdict

/-!
# Verdicts for clean final inputs

This file uses the clean inputs (`Targets.Clean`) as the final inputs. It gives an exact rule for
the doomed inputs, and it gives two checkers with three verdict values.

## Main definitions

* `complete l`: the input `l`, and then one new transaction in one new session for each missing
  value.
* `staleArrivals a b`: two writers and a stale reader in one session.
* `simpleChecker I`: the checker that examines the history of the input without the unresolved
  reads.
* `exactChecker I`: the checker that examines the completion of the history.

## Main statements

* `doomed_clean_of_not_sat`: if the history of `l` violates `I`, then `l` is doomed.
* `clean_complete`: if the history of `l` is differentiated and internally consistent, then
  `complete l` is clean.
* `extendable_clean_iff`: an input has a clean extension if and only if its history is
  differentiated and internally consistent.
* `doomed_clean_iff`: **the exact rule.** An input is doomed if and only if its history is not
  differentiated, or is not internally consistent, or its completion violates the level. Thus the
  property `Doomed I Targets.Clean l` is decidable. `not_doomed_clean_iff` is the rule for an input
  that is not doomed.
* `doomed_clean_iff_of_extendable`: let the input have a clean extension. Then the input is doomed
  if and only if its completion violates the level.
* `doomed_clean_iff_saturation`: let the input have a clean extension, and let the level be RC, RA,
  or CC. Then saturation of the completion decides if the input is doomed. For an input with no
  clean extension, saturation alone is not sufficient (`inconsistentRead_saturation` in
  `Pending/Examples.lean`).
* `exists_staleArrivals`: let the history of `l` be differentiated and internally consistent. Then
  some arrivals `staleArrivals a b` after `l` keep these two properties and violate all six levels.
* `exists_violating_extension`: each input with a clean extension has a clean extension that
  violates all six levels.
* `exists_violating_extension_prefixResolved`: each input that satisfies
  `Admissible.prefixResolved` has an extension with the same property that violates all six levels.
* `exists_violating_extension_writerFirst`: each writer-first input has a writer-first extension
  that violates all six levels.
* `Checker.Monitors.exists_violated_prefixResolved`, `Checker.Monitors.exists_violated_writerFirst`:
  the same results for the verdicts. Let a correct checker have sets `A` and `B` that contain all
  inputs of the arrival order. Then each such input has an extension in the same order for which
  the verdict is `violated`.
* `open_clean_iff_not_doomed`: an input is open if and only if it is not doomed.
* `open_clean_iff`: **the exact rule for open inputs.** An input is open if and only if its history
  is differentiated and internally consistent, and its completion satisfies the level.
* `simpleChecker_monitors`: the simple checker is correct on each input.
* `exactChecker_exact`: the exact checker is correct on each input, and it reports each doomed
  input immediately.
* `open_of_pending`: let a checker be exact for the final inputs `Clean` and the inputs `B`. If it
  gives `pending` for an input in `B`, then the input is open.

## A smaller set of inputs

The specification `Checker.Monitors C I A B` has two sets of inputs. The set `B` contains the
inputs for which the checker makes a promise. The set `A` gives the extensions that count for
`Doomed`. The corollaries with `prefixResolved` or `writerFirst` in the name make only `B` smaller.
The set `A` stays `Clean`.

* `simpleChecker_monitors_prefixResolved`, `simpleChecker_monitors_writerFirst`: the simple checker.
* `exactChecker_exact_prefixResolved`, `exactChecker_exact_writerFirst`: the exact checker.
* `simpleChecker_toOnline_monitors`, `exactChecker_toOnline_monitors`: the online checkers with two
  values are correct for the clean inputs. They have the same two corollaries.

A different set `A` changes the specification. The theorem `exactChecker_not_monitors_of_final`
(file `Pending/Examples.lean`) shows this.
-/

@[expose] public section

namespace IsolationMonitoring.Pending

open History Targets

variable {l : List (Arrival ℕ ℕ)} {I : Level}

/-- A violation in the history of an input is final. The input can have unresolved reads. -/
theorem doomed_clean_of_not_sat (hv : ¬ ofTrace l ⊨ I) : Doomed I Clean l :=
  doomed_of_not_sat (fun _ h => h.1.differentiated) hv

/-! ### The exact rule -/

/-- The input `l`, and then one new transaction in one new session for each missing value. -/
def complete {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (l : List (Arrival κ ν)) :
    List (Arrival κ ν) := l ++ fillers (ofTrace l)

theorem ofTrace_complete {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (l : List (Arrival κ ν)) :
    ofTrace (complete l) = completion (ofTrace l) := ofTrace_append _ _

/-- The completion of a differentiated and internally consistent input is clean. -/
theorem clean_complete (hd : (ofTrace l).Differentiated) (hc : (ofTrace l).IntConsistent) :
    Clean (complete l) := by
  rw [clean_iff, ofTrace_complete]
  exact ⟨completion_differentiated hd, completion_intConsistent hc, completion_readsResolved _⟩

/-- An input has a clean extension if and only if its history is differentiated and internally
consistent. -/
theorem extendable_clean_iff :
    Extendable Clean l ↔ (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent := by
  constructor
  · rintro ⟨w, hw⟩
    have hle := ofTrace_le_of_prefix (List.prefix_append l w)
    obtain ⟨hd, hc, -⟩ := clean_iff.mp hw
    exact ⟨hd.of_le hle, hc.of_le hle⟩
  · rintro ⟨hd, hc⟩
    exact ⟨_, clean_complete hd hc⟩

/-- Some clean extension satisfies `I` if and only if the completion is a clean input that
satisfies `I`. -/
theorem not_doomed_clean_iff : ¬ Doomed I Clean l ↔
    (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧ completion (ofTrace l) ⊨ I := by
  rw [not_doomed_iff]
  constructor
  · rintro ⟨w, hw, hs⟩
    obtain ⟨hd, hwf⟩ := clean_iff.mp hw
    exact exists_sat_extension_iff.mp
      ⟨_, ofTrace_le_of_prefix (List.prefix_append l w), hd, hwf, hs⟩
  · rintro ⟨hd, hc, hs⟩
    exact ⟨_, clean_complete hd hc, (ofTrace_complete l).symm ▸ hs⟩

/--
**The exact rule.** The input `l` is doomed if and only if at least one of three conditions holds.
The history of `l` is not differentiated. The history is not internally consistent. The completion
of the history violates `I`. This rule holds for all six levels.
-/
theorem doomed_clean_iff : Doomed I Clean l ↔
    ¬ ((ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
      completion (ofTrace l) ⊨ I) := by
  rw [← not_doomed_clean_iff, not_not]

instance (I : Level) (l : List (Arrival ℕ ℕ)) : Decidable (Doomed I Clean l) :=
  decidable_of_iff _ doomed_clean_iff.symm

/-- For an input with a clean extension, the completion alone decides if the input is doomed. -/
theorem doomed_clean_iff_of_extendable (h : Extendable Clean l) :
    Doomed I Clean l ↔ ¬ completion (ofTrace l) ⊨ I := by
  obtain ⟨hd, hc⟩ := extendable_clean_iff.mp h
  simp [doomed_clean_iff, hd, hc]

/-- Let the input have a clean extension, and let the level be RC, RA, or CC. Then saturation of the
completion decides if the input is doomed. -/
theorem doomed_clean_iff_saturation (hI : I ≤ .cc) (h : Extendable Clean l) :
    Doomed I Clean l ↔ Reference.saturation I (completion (ofTrace l)) = false := by
  rw [doomed_clean_iff_of_extendable h, ← Reference.saturation_decides hI _ trivial,
    Bool.not_eq_true]

/-! ### No final verdict `satisfied` exists -/

/--
Three arrivals in session 0. The first writes the value `a` of key 0, and the second writes the
value `b`. The third reads `b` and then reads the old value `a`. Each writer arrives before the
reader.
-/
def staleArrivals (a b : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0, writerOf (0, a)⟩, ⟨0, writerOf (0, b)⟩, ⟨0, ⟨[.read 0 b, .read 0 a]⟩⟩]

/--
Let `l` satisfy `Admissible.prefixResolved`. If the history of `l` with the three arrivals
`staleArrivals a b` is differentiated, then the longer input satisfies `Admissible.prefixResolved`.
-/
theorem prefixResolved_append_staleArrivals {a b : ℕ} (h : Admissible.prefixResolved l)
    (hd : (ofTrace (l ++ staleArrivals a b)).Differentiated) :
    Admissible.prefixResolved (l ++ staleArrivals a b) := by
  have e : l ++ staleArrivals a b = l ++ [⟨0, writerOf (0, a)⟩] ++ [⟨0, writerOf (0, b)⟩] ++
      [⟨0, ⟨[.read 0 b, .read 0 a]⟩⟩] := by simp [staleArrivals]
  rw [e] at hd ⊢
  have hd₂ := hd.of_le (ofTrace_le_of_prefix (List.prefix_append _ _))
  have hd₁ := hd₂.of_le (ofTrace_le_of_prefix (List.prefix_append _ _))
  refine Admissible.prefixResolved_concat_iff.mpr ⟨Admissible.prefixResolved_concat_iff.mpr
    ⟨Admissible.prefixResolved_concat_iff.mpr ⟨h, hd₁, rfl, by simp [extReads_writerOf]⟩,
      hd₂, rfl, by simp [extReads_writerOf]⟩, hd, rfl, fun kv hkv => ?_⟩
  have hkv' : kv = (0, b) ∨ kv = (0, a) := by
    simpa [Txn.extReads, Txn.extReadsAux] using hkv
  rw [writer?_ofTrace_isSome_iff]
  rcases hkv' with rfl | rfl
  · exact ⟨⟨0, writerOf (0, b)⟩, by simp, lastWrite_writerOf.mpr rfl⟩
  · exact ⟨⟨0, writerOf (0, a)⟩, by simp, lastWrite_writerOf.mpr rfl⟩

/--
Each differentiated and internally consistent input has an extension by three arrivals that is
differentiated and internally consistent and violates all six levels. If the input is writer-first,
then the extension is writer-first.
-/
theorem exists_staleArrivals (hd : (ofTrace l).Differentiated) (hc : (ofTrace l).IntConsistent) :
    ∃ a b, (ofTrace (l ++ staleArrivals a b)).Differentiated ∧
      (ofTrace (l ++ staleArrivals a b)).IntConsistent ∧
        (∀ I : Level, ¬ ofTrace (l ++ staleArrivals a b) ⊨ I) ∧
          (Admissible.writerFirst l → Admissible.writerFirst (l ++ staleArrivals a b)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := NotFinal.exists_unwritten (ofTrace l) 0
  rw [NotFinal.unwritten_ofTrace_iff] at ha hb
  have hr : ∀ k, (⟨[.read 0 b, .read 0 a]⟩ : Txn ℕ ℕ).lastWrite k = none := fun _ => rfl
  have hdm : (ofTrace (l ++ staleArrivals a b)).Differentiated := by
    rw [differentiated_ofTrace_iff] at hd ⊢
    refine List.pairwise_append.mpr ⟨hd, ?_, fun x hx y hy k v hxv => ?_⟩
    · simp only [staleArrivals, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hr, ne_eq, lastWrite_writerOf, Prod.mk.injEq]
      refine ⟨⟨?_, by simp⟩, by simp, by simp⟩
      intro k v hav hbv
      exact hab (hav.2.trans hbv.2.symm)
    · simp only [staleArrivals, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · rw [Ne, lastWrite_writerOf, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact ha x hx hxv
      · rw [Ne, lastWrite_writerOf, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact hb x hx hxv
      · simp [hr]
  refine ⟨a, b, hdm, ?_, fun I => ?_, fun h => ?_⟩
  · rw [intConsistent_ofTrace_iff, List.forall_mem_append]
    refine ⟨intConsistent_ofTrace_iff.mp hc, fun x hx => ?_⟩
    simp only [staleArrivals, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  · refine not_sat_ofTrace_of_stale_read (a := ⟨0, writerOf (0, a)⟩) (b := ⟨0, writerOf (0, b)⟩)
      (r := ⟨0, ⟨[.read 0 b, .read 0 a]⟩⟩) (k := 0) (k' := 0) (v := a) (v' := b) hdm ?_ rfl
      (by simp [staleArrivals]) (List.Sublist.refl _) (lastWrite_writerOf.mpr rfl)
      (lastWrite_writerOf.mpr rfl)
      (Txn.writes_of_lastWrite (lastWrite_writerOf.mpr rfl)) I
    exact (List.prefix_append [_, _] [_]).sublist.trans (List.sublist_append_right l _)
  · -- No new arrival reads its own last write.
    refine Admissible.writerFirst_iff_prefixResolved_and.mpr
      ⟨prefixResolved_append_staleArrivals h.prefixResolved hdm, ?_⟩
    rw [List.forall_mem_append]
    refine ⟨(Admissible.writerFirst_iff_prefixResolved_and.mp h).2, fun x hx => ?_⟩
    simp only [staleArrivals, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [extReads_writerOf, hr]

/--
**A final verdict `satisfied` does not exist.** Each input with a clean extension has a clean
extension that violates all six levels.
-/
theorem exists_violating_extension (h : Extendable Clean l) :
    ∃ w, Clean (l ++ w) ∧ ∀ I : Level, ¬ ofTrace (l ++ w) ⊨ I := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, -, hc, hv⟩ := NotFinal.exists_violating_extension hw
  exact ⟨w ++ v, by rw [← List.append_assoc]; exact ⟨hc, hv⟩⟩

/--
**A final verdict `satisfied` does not exist for the `prefixResolved` inputs.** Each input that
satisfies `Admissible.prefixResolved` has an extension that also satisfies it and violates all six
levels. The input is possibly not writer-first.
-/
theorem exists_violating_extension_prefixResolved (h : Admissible.prefixResolved l) :
    ∃ w, Admissible.prefixResolved (l ++ w) ∧ ∀ I : Level, ¬ ofTrace (l ++ w) ⊨ I := by
  obtain ⟨w, -, hw, hv⟩ := NotFinal.exists_violating_extension_prefixResolved h
  exact ⟨w, hw, hv⟩

/--
**A final verdict `satisfied` does not exist for writer-first inputs.** Each writer-first input has
a writer-first extension that violates all six levels.
-/
theorem exists_violating_extension_writerFirst (h : Admissible.writerFirst l) :
    ∃ w, Admissible.writerFirst (l ++ w) ∧ ∀ I : Level, ¬ ofTrace (l ++ w) ⊨ I := by
  obtain ⟨w, -, hw, hv⟩ := NotFinal.exists_violating_extension_writerFirst h
  exact ⟨w, hw, hv⟩

/--
Let a checker be correct for the final inputs `A` and the inputs `B`. Let `A` and `B` contain each
input that satisfies `Admissible.prefixResolved`. Then each such input has an extension that also
satisfies `Admissible.prefixResolved` and for which the verdict is `violated`.
-/
theorem Checker.Monitors.exists_violated_prefixResolved {C : Checker ℕ ℕ}
    {A B : List (Arrival ℕ ℕ) → Prop} (hC : C.Monitors I A B)
    (hA : ∀ m, Admissible.prefixResolved m → A m) (hB : ∀ m, Admissible.prefixResolved m → B m)
    (h : Admissible.prefixResolved l) :
    ∃ w, Admissible.prefixResolved (l ++ w) ∧ C.verdictAfter (l ++ w) = .violated := by
  obtain ⟨w, hw, hv⟩ := exists_violating_extension_prefixResolved h
  exact ⟨w, hw, (hC.violated_iff_of_admissible hw.readsResolved (hA _ hw) (hB _ hw)).mpr (hv I)⟩

/--
Let a checker be correct for the final inputs `A` and the inputs `B`. Let `A` and `B` contain each
writer-first input. Then each writer-first input has a writer-first extension for which the verdict
is `violated`.
-/
theorem Checker.Monitors.exists_violated_writerFirst {C : Checker ℕ ℕ}
    {A B : List (Arrival ℕ ℕ) → Prop} (hC : C.Monitors I A B)
    (hA : ∀ m, Admissible.writerFirst m → A m) (hB : ∀ m, Admissible.writerFirst m → B m)
    (h : Admissible.writerFirst l) :
    ∃ w, Admissible.writerFirst (l ++ w) ∧ C.verdictAfter (l ++ w) = .violated := by
  obtain ⟨w, hw, hv⟩ := exists_violating_extension_writerFirst h
  exact ⟨w, hw, (hC.violated_iff_of_admissible hw.readsResolved (hA _ hw) (hB _ hw)).mpr (hv I)⟩

/-- For clean final inputs, an input is open if and only if it is not doomed. -/
theorem open_clean_iff_not_doomed : Open I Clean l ↔ ¬ Doomed I Clean l := by
  refine ⟨Open.not_doomed, fun hd => ⟨not_doomed_iff.mp hd, ?_⟩⟩
  obtain ⟨w, hw, hv⟩ := exists_violating_extension
    ((not_doomed_iff.mp hd).imp fun _ hw => hw.1)
  exact ⟨w, hw, hv I⟩

/-- **The exact rule for open inputs.** -/
theorem open_clean_iff : Open I Clean l ↔
    (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧ completion (ofTrace l) ⊨ I :=
  open_clean_iff_not_doomed.trans not_doomed_clean_iff

/-- Let a checker be exact for the final inputs `Clean` and the inputs `B`. If it gives `pending`
for an input in `B`, then the input is open. The checker must be exact: see `hiddenRc_pending` in
`Pending/Examples.lean`. -/
theorem open_of_pending {C : Checker ℕ ℕ} {B : List (Arrival ℕ ℕ) → Prop}
    (h : C.Exact I Clean B) (hB : B l) (hv : C.verdictAfter l = .pending) : Open I Clean l :=
  open_clean_iff_not_doomed.mpr fun hd => by simp [h.2 l hB hd] at hv

/-! ### Two checkers -/

/-- The simple checker: it examines the history of the input. The abstract history does not
contain the unresolved reads. -/
def simpleChecker (I : Level) : Checker ℕ ℕ :=
  .ofFun (Checker.verdictOf fun l => (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    ofTrace l ⊨ I)

/-- The exact checker: it examines the completion of the history. -/
def exactChecker (I : Level) : Checker ℕ ℕ :=
  .ofFun (Checker.verdictOf fun l => (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    completion (ofTrace l) ⊨ I)

/-- The simple checker is correct on each input. -/
theorem simpleChecker_monitors (I : Level) :
    (simpleChecker I).Monitors I Clean fun _ => True := by
  refine Checker.monitors_ofFun_verdictOf (fun l hl => ?_) (fun l hl hr => ?_)
  · by_cases he : Extendable Clean l
    · obtain ⟨hd, hc⟩ := extendable_clean_iff.mp he
      exact doomed_clean_of_not_sat fun hs => hl ⟨hd, hc, hs⟩
    · exact doomed_of_not_extendable he
  · exact ⟨clean_iff.mpr ⟨hl.1, hl.2.1, hr⟩, hl.2.2⟩

/-- **The exact checker is exact.** On each input, its verdict is `violated` if and only if the
input is doomed. -/
theorem exactChecker_exact (I : Level) : (exactChecker I).Exact I Clean fun _ => True := by
  refine Checker.exact_ofFun_verdictOf (fun l => doomed_clean_iff.symm) (fun l hl hr => ?_)
  refine ⟨clean_iff.mpr ⟨hl.1, hl.2.1, hr⟩, ?_⟩
  rw [← completion_eq_self hr]
  exact hl.2.2

/-! ### The two checkers on a smaller set of inputs -/

/-- The simple checker is correct for the inputs that satisfy `Admissible.prefixResolved`. Only the
set `B` is smaller. The set `A` stays `Clean`: each clean extension counts for `Doomed`. -/
theorem simpleChecker_monitors_prefixResolved (I : Level) :
    (simpleChecker I).Monitors I Clean Admissible.prefixResolved :=
  (simpleChecker_monitors I).mono fun _ _ => trivial

/-- The simple checker is correct for the writer-first inputs. Only the set `B` is smaller. The set
`A` stays `Clean`: each clean extension counts for `Doomed`. -/
theorem simpleChecker_monitors_writerFirst (I : Level) :
    (simpleChecker I).Monitors I Clean Admissible.writerFirst :=
  (simpleChecker_monitors_prefixResolved I).mono fun _ h => h.prefixResolved

/-- The exact checker is exact for the inputs that satisfy `Admissible.prefixResolved`. Only the set
`B` is smaller. The set `A` stays `Clean`: each clean extension counts for `Doomed`. -/
theorem exactChecker_exact_prefixResolved (I : Level) :
    (exactChecker I).Exact I Clean Admissible.prefixResolved :=
  (exactChecker_exact I).mono fun _ _ => trivial

/-- The exact checker is exact for the writer-first inputs. Only the set `B` is smaller. The set `A`
stays `Clean`: each clean extension counts for `Doomed`. -/
theorem exactChecker_exact_writerFirst (I : Level) :
    (exactChecker I).Exact I Clean Admissible.writerFirst :=
  (exactChecker_exact_prefixResolved I).mono fun _ h => h.prefixResolved

/-- The simple checker with two values is a correct online checker for the clean inputs. The
specification `OnlineChecker.Monitors` has one set of inputs and does not use extensions. -/
theorem simpleChecker_toOnline_monitors (I : Level) :
    (simpleChecker I).toOnline.Monitors I Clean :=
  (simpleChecker_monitors I).toOnline_monitors (fun _ => clean_readsResolved) fun _ _ => trivial

/-- The simple checker with two values is a correct online checker for the inputs that satisfy
`Admissible.prefixResolved`. The proof uses the checker with three values and the final inputs
`Clean`. -/
theorem simpleChecker_toOnline_monitors_prefixResolved (I : Level) :
    (simpleChecker I).toOnline.Monitors I Admissible.prefixResolved :=
  (simpleChecker_toOnline_monitors I).mono fun _ h => h.clean

/-- The simple checker with two values is a correct online checker for the writer-first inputs. The
proof uses the checker with three values and the final inputs `Clean`. -/
theorem simpleChecker_toOnline_monitors_writerFirst (I : Level) :
    (simpleChecker I).toOnline.Monitors I Admissible.writerFirst :=
  (simpleChecker_toOnline_monitors I).mono fun _ h => h.clean

/-- The exact checker with two values is a correct online checker for the clean inputs. The
specification `OnlineChecker.Monitors` has one set of inputs and does not use extensions. -/
theorem exactChecker_toOnline_monitors (I : Level) :
    (exactChecker I).toOnline.Monitors I Clean :=
  (exactChecker_exact I).1.toOnline_monitors (fun _ => clean_readsResolved) fun _ _ => trivial

/-- The exact checker with two values is a correct online checker for the inputs that satisfy
`Admissible.prefixResolved`. The proof uses the checker with three values and the final inputs
`Clean`. -/
theorem exactChecker_toOnline_monitors_prefixResolved (I : Level) :
    (exactChecker I).toOnline.Monitors I Admissible.prefixResolved :=
  (exactChecker_toOnline_monitors I).mono fun _ h => h.clean

/-- The exact checker with two values is a correct online checker for the writer-first inputs. The
proof uses the checker with three values and the final inputs `Clean`. -/
theorem exactChecker_toOnline_monitors_writerFirst (I : Level) :
    (exactChecker I).toOnline.Monitors I Admissible.writerFirst :=
  (exactChecker_toOnline_monitors I).mono fun _ h => h.clean

end IsolationMonitoring.Pending
