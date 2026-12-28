module

public import IsolationMonitoring.Monitoring.Staleness.Size
public import IsolationMonitoring.Monitoring.Staleness.Serial
public import IsolationMonitoring.Machine.Space
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Order

/-!
# What a staleness bound does not give

The file `Size.lean` gives a bound on the number of transactions and list entries that the checker
keeps. This file shows what the bound does not give. It contains two negative results.

* **This checker.** Let `1 ≤ d`, and let a key and a value exist. Then `staleChecker I d` does not
  keep its states in a fixed number of bits for the inputs with arrival staleness `d`. One session,
  one key, one value, and transactions with one operation are sufficient for this result. For the
  same inputs, the number of entries is at most a fixed number. The number of bits grows, because
  the position of a transaction in its session grows.
* **Each checker.** Let two different keys exist, let the values come from an infinite set, and let
  `2 ≤ d`. Then no correct checker for the inputs with arrival staleness `d` has a finite number of
  states. This is true for each level. One session, two keys, three transactions, and at most two
  operations in each transaction are sufficient for this result.

Thus, with the conditions of the second result, a staleness bound does not give a correct checker
with a finite number of states. For `staleChecker`, a staleness bound gives a bound on the number of
stored transactions. This is true for a fixed number of keys and a fixed number of sessions. It is
not a statement about other checkers.

## Main definitions

* `Staleness.repeatedReads k v n`: one transaction writes `v` to `k`, and `n` later transactions of
  the session read it.
* `Staleness.TwoKeyInput x y l`: the small inputs of the second result.
* `Staleness.firstWrite`, `Staleness.secondWrite`, `Staleness.probe`: the three arrivals of the
  second result.

## Main statements

* `Staleness.stale_repeatedReads`: each input `repeatedReads k v n` has arrival staleness 1.
* `Staleness.stale_probe`: let `x ≠ y` and `u ≠ v`. The first arrival writes `u` to `x`. The second
  arrival writes `v` to `x` and `c` to `y`. The probe reads `c` from `y`, then `b` from `x`. If
  `b = u` or `b = v`, the input has arrival staleness 2.
* `Staleness.sat_probe_last`, `Staleness.not_sat_probe_first`: let `x ≠ y` and `u ≠ v` in the same
  input. For `b = v` the history satisfies every level. For `b = u` it violates every level.
* `Staleness.staleChecker_not_usesBits`: let a set of inputs contain, for each `n`, an input with
  `Fresh d` and `n + 1` arrivals, all in one fixed session. Then no fixed number of bits is
  sufficient for the states of `staleChecker I d` on this set.
* `Staleness.staleChecker_not_usesBits_stale`: the first result, for the inputs of
  `Admissible.stale d` with one session.
* `Staleness.entries_repeatedReads_le`: a bound on the number of entries for the inputs
  `repeatedReads k v n`. It does not depend on `n`.
* `Staleness.not_finite_state_of_monitors_twoKeyInput`: the second result for the small inputs.
* `Staleness.not_finite_state_of_monitors`: the second result.
* `Staleness.exists_finite_monitors_stale_iff`: let two different keys exist, and let the values
  come from an infinite set. Then a correct checker with a finite number of states exists if and
  only if `d ≤ 1`.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level} {d : ℕ}

/-! ### The bits of the states of this checker -/

/-- Let an input satisfy `Fresh d`, and let it have one or more arrivals, all in session `s`. Then
the list `lasts` of the state contains only the identifier of the last arrival. -/
theorem lasts_run_of_sid_eq {l : List (Arrival κ ν)} {a : Arrival κ ν} {s : ℕ}
    (hf : Fresh d (l ++ [a])) (hs : ∀ b ∈ l ++ [a], b.sid = s) :
    ((staleChecker I d).run (l ++ [a])).lasts = [⟨s, l.length⟩] := by
  induction l using List.reverseRecOn generalizing a with
  | nil =>
    have hb := broken_run_eq_false_iff (I := I).mpr hf
    rw [OnlineChecker.run_concat] at hb ⊢
    refine (congrArg State.lasts (step_eq_update hb).2).trans ?_
    rw [hs a (by simp)]
    rfl
  | append_singleton l b ih =>
    have hl := ih (fresh_concat.mp hf).1 fun c hc => hs c (List.mem_append_left _ hc)
    have hb := broken_run_eq_false_iff (I := I).mpr hf
    rw [OnlineChecker.run_concat] at hb ⊢
    refine (congrArg State.lasts (step_eq_update hb).2).trans ?_
    rw [hs a (by simp)]
    change newId s (List.filter _ (State.lasts _)) :: List.filter _ (State.lasts _) = _
    rw [hl]
    simp [newId]

/--
**No fixed number of bits for this checker.** Let a set of inputs `P` contain, for each `n`, an
input with `Fresh d` and with `n + 1` arrivals, all in session `s`. Then no number of bits `b` is
sufficient for the states of `staleChecker I d` on `P`.

This result is about the representation of the state in this checker. It is not a lower bound for
other checkers.
-/
theorem staleChecker_not_usesBits (I : Level) (d s b : ℕ) {P : List (Arrival κ ν) → Prop}
    (h : ∀ n, ∃ l, l.length = n + 1 ∧ P l ∧ Fresh d l ∧ ∀ a ∈ l, a.sid = s) :
    ¬ (staleChecker I d).UsesBits P b := by
  rintro ⟨enc, henc⟩
  choose u hlen hP hf hs using h
  have hlast : ∀ n, ((staleChecker I d).run (u n)).lasts = [⟨s, n⟩] := by
    intro n
    have hne : u n ≠ [] := List.ne_nil_of_length_eq_add_one (hlen n)
    obtain ⟨l, a, hl⟩ := (List.eq_nil_or_concat' (u n)).resolve_left hne
    have hlen := hlen n
    have hf := hf n
    have hs := hs n
    rw [hl] at hlen hf hs ⊢
    obtain rfl : l.length = n := by simpa using hlen
    exact lasts_run_of_sid_eq hf hs
  refine not_injective_infinite_finite (fun n => enc ((staleChecker I d).run (u n))) ?_
  intro n m hnm
  have heq := congrArg State.lasts (henc _ _ (hP n) (hP m) hnm)
  rw [hlast, hlast] at heq
  simpa using heq

/-- The transaction `write k v` arrives first. Then `n` transactions of the same session read this
version. -/
def repeatedReads (k : κ) (v : ν) (n : ℕ) : List (Arrival κ ν) :=
  ⟨0, ⟨[.write k v]⟩⟩ :: List.replicate n ⟨0, ⟨[.read k v]⟩⟩

omit [DecidableEq κ] [DecidableEq ν] in
theorem repeatedReads_succ (k : κ) (v : ν) (n : ℕ) :
    repeatedReads k v (n + 1) = repeatedReads k v n ++ [⟨0, ⟨[.read k v]⟩⟩] := by
  rw [repeatedReads, List.replicate_succ', repeatedReads, List.cons_append]

omit [DecidableEq κ] [DecidableEq ν] in
/-- Each arrival of `repeatedReads k v n` is in session 0, and it writes no key other than `k`. -/
theorem repeatedReads_spec {k : κ} {v : ν} {n : ℕ} {a : Arrival κ ν}
    (ha : a ∈ repeatedReads k v n) : a.sid = 0 ∧ ∀ x ∈ a.txn.writeKeys, x = k := by
  rcases List.mem_cons.mp ha with rfl | ha
  · simp [Txn.writeKeys, Op.writeKey?]
  · rw [(List.mem_replicate.mp ha).2]
    simp [Txn.writeKeys, Op.writeKey?]

/-- Each input `repeatedReads k v n` has arrival staleness 1. -/
theorem stale_repeatedReads (k : κ) (v : ν) (n : ℕ) : Admissible.stale 1 (repeatedReads k v n) := by
  refine Admissible.stale_iff.mpr ⟨differentiated_ofTrace_iff.mpr ?_,
    intConsistent_ofTrace_iff.mpr ?_, ?_⟩
  · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, List.pairwise_replicate.mpr (Or.inr ?_)⟩
    · rw [(List.mem_replicate.mp ha).2]
      simp [Txn.lastWrite, Txn.bufAux]
    · simp [Txn.lastWrite, Txn.bufAux]
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · rw [(List.mem_replicate.mp ha).2]
      rfl
  · have hv : ∀ n, versions (repeatedReads k v n) k = [v] := by
      intro n
      induction n with
      | zero => simp [repeatedReads, versions, Txn.lastWrite, Txn.bufAux]
      | succ n ih => simp [repeatedReads_succ, versions_concat, ih, Txn.lastWrite, Txn.bufAux]
    induction n with
    | zero =>
      refine (fresh_concat (l := ([] : List (Arrival κ ν)))).mpr ⟨fresh_nil 1, ?_⟩
      simp [Txn.extReads, Txn.extReadsAux]
    | succ n ih =>
      rw [repeatedReads_succ]
      refine fresh_concat.mpr ⟨ih, ?_⟩
      simp [Txn.extReads, Txn.extReadsAux, hv]

/--
Let `1 ≤ d`, and let a key and a value exist. Then no number of bits is sufficient for the states of
`staleChecker I d` on the inputs with arrival staleness `d` and all arrivals in session 0. The sets
of keys and values can have only one member. For example, the theorem applies to `d = 2` and to keys
and values of type `Unit`.
-/
theorem staleChecker_not_usesBits_stale [Nonempty κ] [Nonempty ν] (I : Level) (hd : 1 ≤ d) (b : ℕ) :
    ¬ (staleChecker I d : OnlineChecker κ ν).UsesBits
      (fun l => Admissible.stale d l ∧ ∀ a ∈ l, a.sid = 0) b := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  obtain ⟨v⟩ := ‹Nonempty ν›
  refine staleChecker_not_usesBits I d 0 b fun n => ?_
  have h := (stale_repeatedReads k v n).mono hd
  have hs : ∀ a ∈ repeatedReads k v n, a.sid = 0 := fun a ha => (repeatedReads_spec ha).1
  exact ⟨repeatedReads k v n, by simp [repeatedReads], ⟨h, hs⟩, h.2, hs⟩

/-- The case `d = 2` with one session and with keys and values of type `Unit`. -/
example (I : Level) : ¬ ∃ b, (staleChecker I 2 : OnlineChecker Unit Unit).UsesBits
    (fun l => Admissible.stale 2 l ∧ ∀ a ∈ l, a.sid = 0) b :=
  fun ⟨b, hb⟩ => staleChecker_not_usesBits_stale I (by decide) b hb

/--
Let `M` be `keptBound d 1 1`. After the input `repeatedReads k v n`, the state contains at most
`M + M ^ 2` entries. This number does not depend on `n`. The theorem counts entries. It does not
give a bound on the number of bits of an entry.
-/
theorem entries_repeatedReads_le (I : Level) (d : ℕ) (k : κ) (v : ν) (n : ℕ) :
    ((staleChecker I d).run (repeatedReads k v n)).entries ≤
      keptBound d 1 1 + keptBound d 1 1 ^ 2 :=
  (sizeInv_run (Ks := {k}) (Ss := {0})
    (fun _ ha => Finset.mem_singleton.mpr (repeatedReads_spec ha).1)
    fun _ ha _ hx => Finset.mem_singleton.mpr ((repeatedReads_spec ha).2 _ hx)).entries_le

/-! ### The number of states of each checker -/

/--
The small inputs for the second result. An input has at most three arrivals, all in session 0. Each
transaction has at most two operations. Each operation uses the key `x` or the key `y`.
-/
def TwoKeyInput (x y : κ) (l : List (Arrival κ ν)) : Prop :=
  l.length ≤ 3 ∧ ∀ a ∈ l, a.sid = 0 ∧ a.txn.ops.length ≤ 2 ∧ ∀ o ∈ a.txn.ops, o.key = x ∨ o.key = y

/-- The first arrival: it writes `u` to `x`. -/
def firstWrite (x : κ) (u : ν) : Arrival κ ν := ⟨0, ⟨[.write x u]⟩⟩

/-- The second arrival: it writes `v` to `x` and `c` to `y`. -/
def secondWrite (x y : κ) (c v : ν) : Arrival κ ν := ⟨0, ⟨[.write x v, .write y c]⟩⟩

/-- The probe: it reads `c` from `y` and then `b` from `x`. -/
def probe (x y : κ) (c b : ν) : Arrival κ ν := ⟨0, ⟨[.read y c, .read x b]⟩⟩

variable {x y : κ} {c u v b : ν}

omit [DecidableEq ν] in
/-- Let the keys `x` and `y` be different. The input with a probe satisfies `Fresh d` if and only if
each read of the probe returns one of the last `d` versions. -/
theorem fresh_probe_iff (hxy : x ≠ y) :
    Fresh d [firstWrite x u, secondWrite x y c v, probe x y c b] ↔
      c ∈ [c].take d ∧ b ∈ [v, u].take d := by
  have h₁ : Fresh d [firstWrite x u, secondWrite x y c v] := by
    refine (fresh_concat (l := [firstWrite x u])).mpr ⟨(fresh_concat (l := [])).mpr
      ⟨fresh_nil d, ?_⟩, ?_⟩
    · simp [firstWrite, Txn.extReads, Txn.extReadsAux]
    · simp [secondWrite, Txn.extReads, Txn.extReadsAux]
  have hr : (probe x y c b).txn.extReads = [(y, c), (x, b)] := by
    simp [probe, Txn.extReads, Txn.extReadsAux]
  have hx : versions [firstWrite x u, secondWrite x y c v] x = [v, u] := by
    simp [versions, firstWrite, secondWrite, Txn.lastWrite, Txn.bufAux, hxy]
  have hy : versions [firstWrite x u, secondWrite x y c v] y = [c] := by
    simp [versions, firstWrite, secondWrite, Txn.lastWrite, Txn.bufAux, hxy.symm]
  refine (fresh_concat (l := [firstWrite x u, secondWrite x y c v])).trans ?_
  simp only [hr, List.forall_mem_cons, hx, hy, h₁, true_and, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]

/-- Let the keys `x` and `y` be different, and let the values `u` and `v` of `x` be different. Let
the probe read `u` or `v` from `x`. Then the input with the probe has arrival staleness 2. The value
`c` of `y` is arbitrary. -/
theorem stale_probe (hxy : x ≠ y) (huv : u ≠ v) (hb : b = u ∨ b = v) :
    Admissible.stale 2 [firstWrite x u, secondWrite x y c v, probe x y c b] := by
  refine Admissible.stale_iff.mpr ⟨differentiated_ofTrace_iff.mpr ?_,
    intConsistent_ofTrace_iff.mpr ?_, (fresh_probe_iff hxy).mpr ⟨by simp, by simp [hb.symm]⟩⟩
  · have hp : ∀ k, (probe x y c b).txn.lastWrite k = none := fun k => rfl
    have h : ∀ k w, (firstWrite x u).txn.lastWrite k = some w →
        (secondWrite x y c v).txn.lastWrite k ≠ some w := by
      intro k w h₁ h₂
      by_cases hk : k = x
      · subst hk
        simp only [firstWrite, secondWrite, Txn.lastWrite, Txn.bufAux, Function.update_self,
          Function.update_of_ne hxy, Option.some.injEq] at h₁ h₂
        exact huv (h₁.trans h₂.symm)
      · simp [firstWrite, Txn.lastWrite, Txn.bufAux, hk] at h₁
    simpa [hp] using h
  · simp [firstWrite, secondWrite, probe, Txn.IntConsistent, Txn.intConsAux]

/-- Let the keys `x` and `y` be different, and let the values `u` and `v` of `x` be different. Then
the history with the probe of the last value `v` satisfies each level. -/
theorem sat_probe_last (hxy : x ≠ y) (huv : u ≠ v) (I : Level) :
    ofTrace [firstWrite x u, secondWrite x y c v, probe x y c v] ⊨ I :=
  sat_of_fresh_one I (stale_probe hxy huv (Or.inr rfl)).differentiated
    ((fresh_probe_iff hxy).mpr ⟨by simp, by simp⟩)

/-- Let the keys `x` and `y` be different, and let the values `u` and `v` of `x` be different. Then
the history with the probe of the first value `u` violates each level. The probe reads `y` from the
second arrival and then the older version of `x`. -/
theorem not_sat_probe_first (hxy : x ≠ y) (huv : u ≠ v) (I : Level) :
    ¬ ofTrace [firstWrite x u, secondWrite x y c v, probe x y c u] ⊨ I := by
  refine not_sat_ofTrace_of_stale_read (a := firstWrite x u) (b := secondWrite x y c v)
    (r := probe x y c u) (k := x) (v := u) (k' := y) (v' := c)
    (stale_probe hxy huv (Or.inl rfl)).differentiated ?_ rfl (by simp) ?_ ?_ ?_ ?_ I
  · exact (List.Sublist.refl [_, _]).trans (List.prefix_append [_, _] [_]).sublist
  · simp [probe, Txn.extReads, Txn.extReadsAux]
  · simp [firstWrite, Txn.lastWrite, Txn.bufAux]
  · simp [secondWrite, Txn.lastWrite, Txn.bufAux]
  · simp [secondWrite, Txn.Writes, Txn.writeKeys, Op.writeKey?]

/--
**No finite number of states for a correct checker.** Let the values come from an infinite set, and
let the keys `x` and `y` be different. Let a checker be correct for a level `I` on the inputs of
`TwoKeyInput x y` with arrival staleness 2. Then the checker does not have a finite number of
states.

The proof uses two values of one key. After the first two arrivals, the checker must know which of
the two values is the older one. A finite number of states is not sufficient for this.
-/
theorem not_finite_state_of_monitors_twoKeyInput [Infinite ν] (hxy : x ≠ y) (C : OnlineChecker κ ν)
    (h : C.Monitors I fun l => Admissible.stale 2 l ∧ TwoKeyInput x y l) : ¬ Finite C.State := by
  intro hfin
  obtain ⟨c⟩ : Nonempty ν := inferInstance
  have hsmall : ∀ u v b : ν,
      TwoKeyInput x y [firstWrite x u, secondWrite x y c v, probe x y c b] := by
    intro u v b
    refine ⟨Nat.le_refl _, ?_⟩
    simp [firstWrite, secondWrite, probe]
  -- the verdicts of the checker after the probe of the last value and of the first value
  have hlast : ∀ {u v : ν}, u ≠ v →
      C.verdictAfter [firstWrite x u, secondWrite x y c v, probe x y c v] = true := fun huv =>
    (h _ ⟨stale_probe hxy huv (Or.inr rfl), hsmall _ _ _⟩).mpr (sat_probe_last hxy huv I)
  have hfirst : ∀ {u v : ν}, u ≠ v →
      C.verdictAfter [firstWrite x u, secondWrite x y c v, probe x y c u] ≠ true := fun huv ht =>
    not_sat_probe_first hxy huv I
      ((h _ ⟨stale_probe hxy huv (Or.inl rfl), hsmall _ _ _⟩).mp ht)
  -- an infinite set of first values gives the same state
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber fun u : ν => C.run [firstWrite x u]
  obtain ⟨a, ha⟩ : Nonempty ((fun u : ν => C.run [firstWrite x u]) ⁻¹' {q}) := inferInstance
  have hinf : Infinite {u : ν // C.run [firstWrite x u] = q ∧ u ≠ a} := by
    have := (Set.infinite_coe_iff.mp hq).sdiff (Set.finite_singleton a)
    exact Set.infinite_coe_iff.mpr this
  -- two of these values also give the same state as second values
  obtain ⟨⟨u, hu, hua⟩, ⟨v, hv, hva⟩, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    fun u : {u : ν // C.run [firstWrite x u] = q ∧ u ≠ a} =>
      C.run [firstWrite x a, secondWrite x y c u.val]
  have huv : u ≠ v := fun e => hne (Subtype.ext e)
  have hau : C.run [firstWrite x a] = C.run [firstWrite x u] := Eq.trans ha hu.symm
  have hrun : C.run [firstWrite x a, secondWrite x y c u] =
      C.run [firstWrite x u, secondWrite x y c v] :=
    Eq.trans heq (OnlineChecker.run_append_of_run_eq hau [secondWrite x y c v])
  have hverdict := OnlineChecker.verdictAfter_append_of_run_eq hrun [probe x y c u]
  exact hfirst huv (hverdict.symm.trans (hlast (Ne.symm hua)))

/--
Let the values come from an infinite set, let two different keys exist, and let `2 ≤ d`. Let a
checker be correct for some level on the inputs with arrival staleness `d`. Then the checker does
not have a finite number of states.

The theorem `kept_run_le` gives a bound on the number of transactions that `staleChecker` stores,
for a fixed number of keys and sessions. It is not a bound for each correct checker.
-/
theorem not_finite_state_of_monitors [Nontrivial κ] [Infinite ν] (hd : 2 ≤ d)
    (C : OnlineChecker κ ν) (h : C.Monitors I (Admissible.stale d)) : ¬ Finite C.State := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne κ
  exact not_finite_state_of_monitors_twoKeyInput hxy C (h.mono fun _ hl => hl.1.mono hd)

/-- The case `d = 2` with natural numbers as keys and values. -/
example (C : OnlineChecker ℕ ℕ) (h : C.Monitors I (Admissible.stale 2)) : ¬ Finite C.State :=
  not_finite_state_of_monitors (Nat.le_refl 2) C h

/--
**The exact limit.** Let the values come from an infinite set, and let two different keys exist. For
each level, a correct checker with a finite number of states exists if and only if `d ≤ 1`.
-/
theorem exists_finite_monitors_stale_iff [Nontrivial κ] [Infinite ν] (I : Level) (d : ℕ) :
    (∃ C : OnlineChecker κ ν, Finite C.State ∧ C.Monitors I (Admissible.stale d)) ↔ d ≤ 1 := by
  constructor
  · rintro ⟨C, hfin, h⟩
    by_contra hd
    exact not_finite_state_of_monitors (Nat.lt_of_not_le hd) C h hfin
  · exact fun hd => ⟨_, inferInstanceAs (Finite Unit),
      (trivial_monitors_stale_one I).mono fun _ hl => hl.mono hd⟩

end IsolationMonitoring.Staleness
