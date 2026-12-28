module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.SingleSession.FewKeys
public import IsolationMonitoring.Monitoring.SingleSession.ReadCommitted

/-!
# A correct checker with one state for two stores

The lower bounds for the levels from Read Atomic to Serializability count the states of a correct
checker. They do not say that a state contains the last value of each key. This file shows that
such a statement is false. It gives a correct checker for each level from RA to SER. The checker
has the same state after the inputs `writes [0]` and `writes [1]`. The serial execution of each of
these inputs is possible, and the two stores are different.

## The checker

If a nonempty input starts with `firstWrite 1`, the checker records `firstWrite 0` in its place.
In each other case the record is the input. Let the original input satisfy `OneSessionAnyKeys`.
Thus it is writer-first and has one session. For a level from RA to SER, there are two cases.

* If the record is writer-first, the checker examines the record. If the record is not the input,
  the two inputs `firstWrite 0 :: w` and `firstWrite 1 :: w` are writer-first. Then they have the
  same verdict (`sat_firstWrite_iff`).
* If the record is not writer-first, the first arrival of the input was `firstWrite 1`. The checker
  puts `firstWrite 1` back and examines the result.

## Main definitions

* `firstWrite v`: one transaction of session 0 that writes the value `v` to key 0.
* `recordFirst`: the first arrival in the record of a nonempty input.
* `examinedInput`: the input that the search checker examines.
* `sharedStateChecker I`: the checker for the level `I`.

## Main statements

* `run_sharedStateChecker`: the state after a nonempty input is its record.
* `sharedStateChecker_monitors`: the checker is correct for each level from RA to SER on
  writer-first inputs with one session.
* `exists_checker_same_state`: **a correct checker can have the same state for two different
  stores.**
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open History OnlineChecker

variable {I : Level}

/-- One transaction of session 0 that writes the value `v` to key 0. -/
def firstWrite (v : ℕ) : Arrival ℕ ℕ := ⟨0, ⟨[.write 0 v]⟩⟩

/--
Let an input start with a write of 0 or of 1 to key 0, and let the rest `w` be the same. If the two
inputs are writer-first and have one session, a level from RA to SER gives them the same verdict.
-/
theorem sat_firstWrite_iff (hI : .ra ≤ I) {w : List (Arrival ℕ ℕ)}
    (h₀ : OneSessionAnyKeys (firstWrite 0 :: w)) (h₁ : OneSessionAnyKeys (firstWrite 1 :: w)) :
    ofTrace (firstWrite 0 :: w) ⊨ I ↔ ofTrace (firstWrite 1 :: w) ⊨ I := by
  by_contra hne
  obtain ⟨K, hK₀⟩ := exists_keysBelow (firstWrite 0 :: w)
  have hK₁ : KeysBelow K (firstWrite 1 :: w) := by
    intro a ha o ho
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [List.mem_singleton.mp ho]
      exact hK₀ _ List.mem_cons_self (.write 0 0) List.mem_cons_self
    · exact hK₀ a (List.mem_cons_of_mem _ ha) o ho
  have hd : Distinguishable I (fun l => Targets.Clean l ∧ SingleSession l ∧ KeysBelow K l)
      [firstWrite 0] [firstWrite 1] :=
    ⟨w, ⟨h₀.1.clean, h₀.2, hK₀⟩, ⟨h₁.1.clean, h₁.2, hK₁⟩, hne⟩
  -- One of the two inputs must write the value of the other input. This is not possible.
  rcases exists_value_of_distinguishable hI hd rfl rfl with
    ⟨k, -, v, hv, -, hw⟩ | ⟨k, -, v, hv, -, hw⟩ <;>
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ v = _ := by simpa [inputOps, firstWrite] using hw
    exact absurd hv (by decide)

/--
At the start of a nonempty input, replace `firstWrite 1` with `firstWrite 0`.
Keep each other first arrival unchanged.
-/
def recordFirst (a : Arrival ℕ ℕ) : Arrival ℕ ℕ := if a = firstWrite 1 then firstWrite 0 else a

/-- The input that the checker examines for the record `l`. -/
def examinedInput (l : List (Arrival ℕ ℕ)) : List (Arrival ℕ ℕ) :=
  if Admissible.writerFirst l then l else firstWrite 1 :: l.tail

/--
The checker records the input, but it records `firstWrite 0` if the first arrival is
`firstWrite 1`. The verdict is the result of the search checker for `examinedInput`.
-/
def sharedStateChecker (I : Level) : OnlineChecker ℕ ℕ where
  State := List (Arrival ℕ ℕ)
  init := []
  step l a := if l.isEmpty then [recordFirst a] else l ++ [a]
  verdict l := Reference.search I (ofTrace (examinedInput l))

/--
For the input `a :: w`, the record is `firstWrite 0 :: w` if `a = firstWrite 1`.
In each other case the record is `a :: w`.
-/
theorem run_sharedStateChecker (I : Level) (a : Arrival ℕ ℕ) (w : List (Arrival ℕ ℕ)) :
    (sharedStateChecker I).run (a :: w) = (recordFirst a :: w : List (Arrival ℕ ℕ)) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [← List.cons_append, run_concat, ih]
    rfl

/-- The checker is correct for each level from RA to SER on writer-first inputs with one
session. -/
theorem sharedStateChecker_monitors (hI : .ra ≤ I) :
    (sharedStateChecker I).Monitors I OneSessionAnyKeys := by
  intro l hl
  refine (Reference.search_decides I (ofTrace (examinedInput ((sharedStateChecker I).run l)))
    trivial).trans ?_
  cases l with
  | nil =>
    change ofTrace (examinedInput []) ⊨ I ↔ _
    rw [examinedInput, ite_eq_left hl.1]
  | cons a w =>
    rw [run_sharedStateChecker, examinedInput, List.tail_cons]
    by_cases ha : a = firstWrite 1
    · subst ha
      rw [show recordFirst (firstWrite 1) = firstWrite 0 from rfl]
      split
      · rename_i h
        refine sat_firstWrite_iff hI ⟨h, 0, fun a ha => ?_⟩ hl
        obtain ⟨s, hs⟩ := hl.2
        obtain rfl : 0 = s := hs _ List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha
        · rfl
        · exact hs a (List.mem_cons_of_mem _ ha)
      · rfl
    · rw [show recordFirst a = a from ite_eq_right ha, ite_eq_left hl.1]

/--
**A correct checker can have the same state for two different stores.** For each level from RA to
SER, a checker exists that is correct on writer-first inputs with one session. Two of these inputs
have a possible serial execution and give different stores, but the checker has the same state
after them.
-/
theorem exists_checker_same_state (hI : .ra ≤ I) :
    ∃ C : OnlineChecker ℕ ℕ, C.Monitors I OneSessionAnyKeys ∧
      ∃ (l₁ l₂ : List (Arrival ℕ ℕ)) (σ₁ σ₂ : Store ℕ ℕ),
        (OneSessionAnyKeys l₁ ∧ execAll Store.empty (l₁.map Arrival.txn) = some σ₁) ∧
          (OneSessionAnyKeys l₂ ∧ execAll Store.empty (l₂.map Arrival.txn) = some σ₂) ∧
            σ₁ ≠ σ₂ ∧ C.run l₁ = C.run l₂ := by
  have h : ∀ v, OneSessionAnyKeys (writes [v]) := fun v =>
    have hv := oneSessionOneKey_writes (xs := [v]) (by simp)
    ⟨hv.1, hv.singleSession⟩
  exact ⟨sharedStateChecker I, sharedStateChecker_monitors hI, writes [0], writes [1], _, _,
    ⟨h 0, rfl⟩, ⟨h 1, rfl⟩, fun e => absurd (congrFun e 0) (by decide), rfl⟩

end IsolationMonitoring.SingleSession
