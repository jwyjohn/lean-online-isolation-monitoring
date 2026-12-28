module

public import IsolationMonitoring.Foundations.ListOrder
public import IsolationMonitoring.Monitoring.OneKey.Bound
public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.EmptyInput
public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Optimal.CC.Correct

/-!
# The checker for CC with one key is exact

This file proves that the online checker `Optimal.CC.OneKey.checker` is exact
(`OnlineChecker.Exact`) for causal consistency (CC) on the class of all inputs without a late
writer. The statement compares the checker with the checkers that are correct on the admissible
set `Admissible.noLateWriter`: after two inputs of the class, the checker is in different states
only if a common continuation gives two admissible inputs with different verdicts. Thus each
checker that is correct on `Admissible.noLateWriter` is in different states after these two
inputs too.

For the admissible set of the writer-first inputs, the general theorem
`OnlineChecker.Exact.exactRel_writerFirst` gives the property `OnlineChecker.ExactRel`: the
statement holds for each two writer-first inputs with the same writer-first continuations.

## Main definitions

* `Optimal.CC.OneKey.Graph.after σ w`: the state after the arrivals `w` from the state `σ`.
* `Optimal.CC.OneKey.writes vs`: session 0 writes the values of `vs`, one write for each
  transaction.

## Main statements

* `Optimal.CC.OneKey.exact_noLateWriter`: **the checker is exact for CC on the inputs without a
  late writer**, for an infinite type of values. The admissible set is
  `Admissible.noLateWriter`.
* `Optimal.CC.OneKey.run_eq_iff`: the checker is in the same state after two admissible inputs if
  and only if the inputs are not distinguishable.
* `Optimal.CC.OneKey.ncard_le`: on each set of admissible inputs, the checker reaches at most as
  many states as each checker that is correct on `Admissible.noLateWriter`.
* `Optimal.CC.OneKey.usesBits`: a bit bound of a checker that is correct on
  `Admissible.noLateWriter` is a bit bound of the checker.
* `Optimal.CC.OneKey.exactRel_writerFirst`, `Optimal.CC.OneKey.run_eq_iff_writerFirst`: the
  statements for writer-first inputs with the same writer-first continuations.
* `Optimal.CC.OneKey.factorial_le_ncard`: on the admissible inputs with `N` versions, the checker
  reaches `N !` states or more.
* `Optimal.CC.OneKey.not_exact_writerFirst`: no correct checker is exact on a class with three
  writer-first inputs, if each admissible input is prefix-resolved. This is the reason for the
  admissible set `Admissible.noLateWriter`.
* `Optimal.CC.OneKey.cc_ne_ra`, `Optimal.CC.OneKey.cc_ne_si`: the verdict of the checker is not
  the verdict of RA and not the verdict of SI on some writer-first input.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.OneKey

open History OnlineChecker
open scoped Nat

variable {ν : Type} [DecidableEq ν] {l l₁ l₂ : List (Arrival Unit ν)} {σ σ₁ σ₂ : Graph ν}

/-! ### The state after some arrivals -/

/-- The state after the arrivals `w` from the state `σ`. -/
def Graph.after (σ : Graph ν) (w : List (Arrival Unit ν)) : Option (Graph ν) :=
  w.foldl (checker ν).step (some σ)

theorem foldl_step_none (w : List (Arrival Unit ν)) : w.foldl (checker ν).step none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

@[simp] theorem Graph.after_nil (σ : Graph ν) : σ.after [] = some σ := rfl

theorem Graph.after_cons (σ : Graph ν) (a : Arrival Unit ν) (w : List (Arrival Unit ν)) :
    σ.after (a :: w) = (σ.step a).bind fun τ => τ.after w := by
  change w.foldl (checker ν).step (σ.step a) = _
  cases σ.step a with
  | none => exact foldl_step_none w
  | some τ => rfl

theorem run_append_of_some (h : (checker ν).run l = some σ) (w : List (Arrival Unit ν)) :
    (checker ν).run (l ++ w) = σ.after w := by
  rw [OnlineChecker.run_append, h]
  rfl

/-! ### The results of a read -/

/-- The state after a read by a session without a current version. -/
def Graph.setCur (σ : Graph ν) (s : ℕ) (t : ν) : Graph ν :=
  { σ with cur := Function.update σ.cur s (some t) }

/-- The state after a read of the version `t` by a session with the current version `m`, if `t`
is not `m` and is not below `m`. -/
def Graph.join (σ : Graph ν) (s : ℕ) (m t : ν) : Graph ν where
  ver := σ.ver
  below x y :=
    σ.below x y || ((decide (x = m) || σ.below x m) && (decide (y = t) || σ.below t y))
  cur := Function.update σ.cur s (some t)

theorem read_of_cur_none {s : ℕ} (h : σ.cur s = none) (t : ν) :
    σ.read s t = some (σ.setCur s t) := by
  simp [Graph.read, h, Graph.setCur]

theorem read_self {s : ℕ} {t : ν} (h : σ.cur s = some t) : σ.read s t = some σ := by
  simp [Graph.read, h]

theorem read_of_below {s : ℕ} {m t : ν} (h : σ.cur s = some m) (hne : t ≠ m)
    (hb : σ.below t m = true) : σ.read s t = none := by
  simp [Graph.read, h, hne, hb]

theorem read_of_not_below {s : ℕ} {m t : ν} (h : σ.cur s = some m) (hne : t ≠ m)
    (hb : σ.below t m = false) : σ.read s t = some (σ.join s m t) := by
  simp [Graph.read, h, hne, hb, Graph.join]

theorem read_isSome {s : ℕ} {t : ν} (h : ∀ m, σ.cur s = some m → σ.below t m = false) :
    (σ.read s t).isSome = true := by
  cases hc : σ.cur s with
  | none => simp [read_of_cur_none hc]
  | some m =>
    by_cases hne : t = m
    · subst hne
      simp [read_self hc]
    · simp [read_of_not_below hc hne (h m hc)]

/-! ### The states after the probes -/

/-- A session without a current version reads the version `b` and then the version `a`. This is
a violation if `a` is below `b`. -/
theorem after_test_eq_none {g : ℕ} {a b : ν} (hg : σ.cur g = none) (ha : σ.ver a = true)
    (hb : σ.ver b = true) (hne : a ≠ b) (hab : σ.below a b = true) :
    σ.after [⟨g, readTxn b⟩, ⟨g, readTxn a⟩] = none := by
  have h₁ : σ.step ⟨g, readTxn b⟩ = some (σ.setCur g b) := by
    rw [step_readTxn, ite_eq_left hb, read_of_cur_none hg]
  have h₂ : (σ.setCur g b).step ⟨g, readTxn a⟩ = none := by
    rw [step_readTxn, ite_eq_left (show (σ.setCur g b).ver a = true from ha)]
    exact read_of_below (m := b) (by simp [Graph.setCur]) hne hab
  simp [Graph.after_cons, h₁, h₂]

/-- The two reads are not a violation if `a` is not below `b`. -/
theorem after_test_isSome {g : ℕ} {a b : ν} (hg : σ.cur g = none) (hb : σ.ver b = true)
    (hab : σ.below a b = false) :
    (σ.after [⟨g, readTxn b⟩, ⟨g, readTxn a⟩]).isSome = true := by
  have h₁ : σ.step ⟨g, readTxn b⟩ = some (σ.setCur g b) := by
    rw [step_readTxn, ite_eq_left hb, read_of_cur_none hg]
  have h₂ : ((σ.setCur g b).step ⟨g, readTxn a⟩).isSome = true := by
    rw [step_readTxn]
    split
    · refine read_isSome fun m hm => ?_
      obtain rfl : b = m := by simpa [Graph.setCur] using hm
      exact hab
    · rfl
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h₂
  simp [Graph.after_cons, h₁, hτ]

/-- A new session writes the new version `c`, reads the version `x`, and reads `c` again. This
is a violation. -/
theorem after_ver_eq_none {g : ℕ} {x c : ν} (hg : σ.cur g = none) (hx : σ.ver x = true)
    (hc : σ.ver c = false) (hxc : σ.below x c = false) :
    σ.after [⟨g, writeTxn c⟩, ⟨g, readTxn x⟩, ⟨g, readTxn c⟩] = none := by
  have hne : x ≠ c := fun e => by
    rw [e, hc] at hx
    cases hx
  have hcur : (σ.write g c).cur g = some c := by simp [Graph.write]
  have hbel : (σ.write g c).below x c = false := by simp [Graph.write, hxc, hg]
  have h₂ : (σ.write g c).step ⟨g, readTxn x⟩ = some ((σ.write g c).join g c x) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.write, hx]), read_of_not_below hcur hne hbel]
  have h₃ : ((σ.write g c).join g c x).step ⟨g, readTxn c⟩ = none := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.join, Graph.write])]
    exact read_of_below (m := x) (by simp [Graph.join]) (Ne.symm hne) (by simp [Graph.join])
  simp [Graph.after_cons, step_writeTxn, h₂, h₃]

/-- If `x` is not a version, the read of `x` has no effect, and the three arrivals are not a
violation. -/
theorem after_ver_isSome {g : ℕ} {x c : ν} (hx : σ.ver x = false) (hne : x ≠ c) :
    (σ.after [⟨g, writeTxn c⟩, ⟨g, readTxn x⟩, ⟨g, readTxn c⟩]).isSome = true := by
  have h₂ : (σ.write g c).step ⟨g, readTxn x⟩ = some (σ.write g c) := by
    rw [step_readTxn, ite_eq_right (by simp [Graph.write, hx, hne])]
  have h₃ : (σ.write g c).step ⟨g, readTxn c⟩ = some (σ.write g c) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.write]), read_self (by simp [Graph.write])]
  simp [Graph.after_cons, step_writeTxn, h₂, h₃]

/-- Session `s` has the current version `m` and writes the new version `c`. A new session reads
`c` and then `m`. This is a violation. -/
theorem after_cur_eq_none {s g : ℕ} {m c : ν} (hs : σ.cur s = some m) (hg : σ.cur g = none)
    (hgs : g ≠ s) (hm : σ.ver m = true) (hc : σ.ver c = false) :
    σ.after [⟨s, writeTxn c⟩, ⟨g, readTxn c⟩, ⟨g, readTxn m⟩] = none := by
  have hne : m ≠ c := fun e => by
    rw [e, hc] at hm
    cases hm
  have hcur : (σ.write s c).cur g = none := by
    simp [Graph.write, Function.update_of_ne hgs, hg]
  have h₂ : (σ.write s c).step ⟨g, readTxn c⟩ = some ((σ.write s c).setCur g c) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.write]), read_of_cur_none hcur]
  have h₃ : ((σ.write s c).setCur g c).step ⟨g, readTxn m⟩ = none := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.setCur, Graph.write, hm])]
    exact read_of_below (m := c) (by simp [Graph.setCur]) hne
      (by simp [Graph.setCur, Graph.write, hs])
  simp [Graph.after_cons, step_writeTxn, h₂, h₃]

/-- If session `s` has no current version, the three arrivals are not a violation. -/
theorem after_cur_isSome {s g : ℕ} {m c : ν} (hs : σ.cur s = none) (hg : σ.cur g = none)
    (hgs : g ≠ s) (hmc : σ.below m c = false) :
    (σ.after [⟨s, writeTxn c⟩, ⟨g, readTxn c⟩, ⟨g, readTxn m⟩]).isSome = true := by
  have hcur : (σ.write s c).cur g = none := by
    simp [Graph.write, Function.update_of_ne hgs, hg]
  have h₂ : (σ.write s c).step ⟨g, readTxn c⟩ = some ((σ.write s c).setCur g c) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.write]), read_of_cur_none hcur]
  have h₃ : (((σ.write s c).setCur g c).step ⟨g, readTxn m⟩).isSome = true := by
    rw [step_readTxn]
    split
    · refine read_isSome fun m' hm' => ?_
      obtain rfl : c = m' := by simpa [Graph.setCur] using hm'
      simp [Graph.setCur, Graph.write, hmc, hs]
    · rfl
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h₃
  simp [Graph.after_cons, step_writeTxn, h₂, hτ]

/-- A session with the current version `q` reads a version `p` below `q`. This is a
violation. -/
theorem after_read_eq_none {s : ℕ} {p q : ν} (hs : σ.cur s = some q) (hp : σ.ver p = true)
    (hne : p ≠ q) (hpq : σ.below p q = true) : σ.after [⟨s, readTxn p⟩] = none := by
  simp [Graph.after_cons, step_readTxn, hp, read_of_below hs hne hpq]

/-- A session reads its current version. The state does not change. -/
theorem after_read_self {s : ℕ} {p : ν} (hs : σ.cur s = some p) :
    σ.after [⟨s, readTxn p⟩] = some σ := by
  by_cases hp : σ.ver p = true <;> simp [Graph.after_cons, step_readTxn, hp, read_self hs]

/-- Session `s` has the current version `p` and reads the version `q`. A new session reads `q`
and then `p`. This is a violation. -/
theorem after_fork_eq_none {s g : ℕ} {p q : ν} (hs : σ.cur s = some p) (hg : σ.cur g = none)
    (hgs : g ≠ s) (hp : σ.ver p = true) (hq : σ.ver q = true) (hne : q ≠ p) :
    σ.after [⟨s, readTxn q⟩, ⟨g, readTxn q⟩, ⟨g, readTxn p⟩] = none := by
  rw [Graph.after_cons, step_readTxn, ite_eq_left hq]
  by_cases hqp : σ.below q p = true
  · rw [read_of_below hs hne hqp]
    rfl
  · rw [read_of_not_below hs hne (by simpa using hqp), Option.bind_some]
    exact after_test_eq_none (by simp [Graph.join, Function.update_of_ne hgs, hg]) hp hq hne.symm
      (by simp [Graph.join])

/-- If session `s` has the current version `q` and `p` is not below `q`, the three arrivals are
not a violation. -/
theorem after_fork_isSome {s g : ℕ} {p q : ν} (hs : σ.cur s = some q) (hg : σ.cur g = none)
    (hq : σ.ver q = true) (hpq : σ.below p q = false) :
    (σ.after [⟨s, readTxn q⟩, ⟨g, readTxn q⟩, ⟨g, readTxn p⟩]).isSome = true := by
  rw [Graph.after_cons, step_readTxn, ite_eq_left hq, read_self hs, Option.bind_some]
  exact after_test_isSome hg hq hpq

/-! ### The probes are admissible -/

/-- Transactions with one read keep an input without a late writer. -/
theorem noLateWriter_append_reads (h : Admissible.noLateWriter l) (rs : List (ℕ × ν)) :
    Admissible.noLateWriter (l ++ rs.map fun p => ⟨p.1, readTxn p.2⟩) := by
  induction rs generalizing l with
  | nil => simpa using h
  | cons p rs ih =>
    rw [List.map_cons, List.append_cons]
    exact ih (h.concat_of_not_writes (intConsistent_readTxn p.2) (not_writes_readTxn p.2))

/-- A write of a value that the input does not use, and then transactions with one read, keep an
input without a late writer. -/
theorem noLateWriter_write_reads (h : Admissible.noLateWriter l) {c : ν}
    (hc : ∀ b ∈ l, ((), c) ∉ b.txn.extReads ∧ b.txn.lastWrite () ≠ some c) (s : ℕ)
    (rs : List (ℕ × ν)) :
    Admissible.noLateWriter (l ++ ⟨s, writeTxn c⟩ :: rs.map fun p => ⟨p.1, readTxn p.2⟩) := by
  rw [List.append_cons]
  refine noLateWriter_append_reads (h.concat (intConsistent_writeTxn c) fun k v hv => ?_) rs
  obtain rfl : c = v := by simpa using hv
  exact ⟨by simp, hc⟩

/-- A session without an arrival has no current version. -/
theorem cur_eq_none_of_unused (h : (checker ν).run l = some σ) {g : ℕ}
    (hg : ∀ b ∈ l, b.sid ≠ g) : σ.cur g = none := by
  cases hc : σ.cur g with
  | none => rfl
  | some m =>
    obtain ⟨b, hb, hbs⟩ := cur_run h hc
    exact absurd hbs (hg b hb)

/-- A value that no arrival writes is not a version. -/
theorem ver_eq_false_of_unused (h : (checker ν).run l = some σ) {c : ν}
    (hc : ∀ b ∈ l, b.txn.lastWrite () ≠ some c) : σ.ver c = false := by
  rw [Bool.eq_false_iff]
  intro hv
  obtain ⟨b, hb, hbc⟩ := (ver_run h c).mp hv
  exact hc b hb hbc

omit [DecidableEq ν] in
theorem Graph.WF.below_eq_false (wf : σ.WF) {c : ν} (hc : σ.ver c = false) (x : ν) :
    σ.below x c = false := by
  rw [Bool.eq_false_iff]
  intro hb
  rw [(wf.ver_of_below x c hb).2] at hc
  cases hc

/-! ### Different states are distinguishable -/

/-- A continuation that the checker rejects after `l₁` and accepts after `l₂` shows that the two
inputs are distinguishable. -/
theorem distinguishable_of_after {w : List (Arrival Unit ν)}
    (h₁ : Admissible.noLateWriter (l₁ ++ w)) (h₂ : Admissible.noLateWriter (l₂ ++ w))
    (hn : (checker ν).run (l₁ ++ w) = none)
    (hs : ((checker ν).run (l₂ ++ w)).isSome = true) :
    Distinguishable .cc Admissible.noLateWriter l₁ l₂ := by
  refine ⟨w, h₁, h₂, fun hiff => ?_⟩
  have hv₂ : ofTrace (l₂ ++ w) ⊨ .cc := (monitors _ h₂).mp hs
  have hv₁ : ((checker ν).run (l₁ ++ w)).isSome = true := (monitors _ h₁).mpr (hiff.mpr hv₂)
  simp [hn] at hv₁

/-- A version of the first state that is not a version of the second state. -/
theorem distinguishable_of_ver [Infinite ν] (h₁ : Admissible.noLateWriter l₁)
    (h₂ : Admissible.noLateWriter l₂) (hr₁ : (checker ν).run l₁ = some σ₁)
    (hr₂ : (checker ν).run l₂ = some σ₂) {x : ν} (hx₁ : σ₁.ver x = true)
    (hx₂ : σ₂.ver x = false) : Distinguishable .cc Admissible.noLateWriter l₁ l₂ := by
  obtain ⟨f, -, hf⟩ := Admissible.exists_unused_values (l₁ ++ l₂)
  obtain ⟨g, hg⟩ := exists_unused_session (l₁ ++ l₂)
  have hc₁ : ∀ b ∈ l₁, ((), f 0) ∉ b.txn.extReads ∧ b.txn.lastWrite () ≠ some (f 0) :=
    fun b hb => hf 0 b (List.mem_append_left _ hb) ()
  have hc₂ : ∀ b ∈ l₂, ((), f 0) ∉ b.txn.extReads ∧ b.txn.lastWrite () ≠ some (f 0) :=
    fun b hb => hf 0 b (List.mem_append_right _ hb) ()
  have hv₁ := ver_eq_false_of_unused hr₁ fun b hb => (hc₁ b hb).2
  refine distinguishable_of_after
    (w := [⟨g, writeTxn (f 0)⟩, ⟨g, readTxn x⟩, ⟨g, readTxn (f 0)⟩])
    (noLateWriter_write_reads h₁ hc₁ g [(g, x), (g, f 0)])
    (noLateWriter_write_reads h₂ hc₂ g [(g, x), (g, f 0)]) ?_ ?_
  · rw [run_append_of_some hr₁]
    exact after_ver_eq_none
      (cur_eq_none_of_unused hr₁ fun b hb => hg b (List.mem_append_left _ hb)) hx₁ hv₁
      ((wf_run h₁ hr₁).below_eq_false hv₁ x)
  · rw [run_append_of_some hr₂]
    refine after_ver_isSome hx₂ fun e => ?_
    rw [e, hv₁] at hx₁
    cases hx₁

/-- Two versions in the order of the first state and not in the order of the second state. -/
theorem distinguishable_of_below (h₁ : Admissible.noLateWriter l₁)
    (h₂ : Admissible.noLateWriter l₂) (hr₁ : (checker ν).run l₁ = some σ₁)
    (hr₂ : (checker ν).run l₂ = some σ₂) (hver : σ₁.ver = σ₂.ver) {a b : ν}
    (hab₁ : σ₁.below a b = true) (hab₂ : σ₂.below a b = false) :
    Distinguishable .cc Admissible.noLateWriter l₁ l₂ := by
  obtain ⟨g, hg⟩ := exists_unused_session (l₁ ++ l₂)
  have hwf₁ := wf_run h₁ hr₁
  obtain ⟨ha, hb⟩ := hwf₁.ver_of_below a b hab₁
  have hne : a ≠ b := by
    rintro rfl
    rw [hwf₁.below_irrefl a] at hab₁
    cases hab₁
  refine distinguishable_of_after (w := [⟨g, readTxn b⟩, ⟨g, readTxn a⟩])
    (noLateWriter_append_reads h₁ [(g, b), (g, a)])
    (noLateWriter_append_reads h₂ [(g, b), (g, a)]) ?_ ?_
  · rw [run_append_of_some hr₁]
    exact after_test_eq_none
      (cur_eq_none_of_unused hr₁ fun b hb => hg b (List.mem_append_left _ hb)) ha hb hne hab₁
  · rw [run_append_of_some hr₂]
    refine after_test_isSome
      (cur_eq_none_of_unused hr₂ fun b hb => hg b (List.mem_append_right _ hb)) ?_ hab₂
    rw [← hver]
    exact hb

/-- A session with a current version in the first state and without a current version in the
second state. -/
theorem distinguishable_of_cur_none [Infinite ν] (h₁ : Admissible.noLateWriter l₁)
    (h₂ : Admissible.noLateWriter l₂) (hr₁ : (checker ν).run l₁ = some σ₁)
    (hr₂ : (checker ν).run l₂ = some σ₂) {s : ℕ} {m : ν} (hs₁ : σ₁.cur s = some m)
    (hs₂ : σ₂.cur s = none) : Distinguishable .cc Admissible.noLateWriter l₁ l₂ := by
  obtain ⟨f, -, hf⟩ := Admissible.exists_unused_values (l₁ ++ l₂)
  obtain ⟨g, hg⟩ := exists_unused_session (l₁ ++ l₂)
  have hc₁ : ∀ b ∈ l₁, ((), f 0) ∉ b.txn.extReads ∧ b.txn.lastWrite () ≠ some (f 0) :=
    fun b hb => hf 0 b (List.mem_append_left _ hb) ()
  have hc₂ : ∀ b ∈ l₂, ((), f 0) ∉ b.txn.extReads ∧ b.txn.lastWrite () ≠ some (f 0) :=
    fun b hb => hf 0 b (List.mem_append_right _ hb) ()
  have hv₁ := ver_eq_false_of_unused hr₁ fun b hb => (hc₁ b hb).2
  have hv₂ := ver_eq_false_of_unused hr₂ fun b hb => (hc₂ b hb).2
  have hg₁ := cur_eq_none_of_unused hr₁ fun b hb => hg b (List.mem_append_left _ hb)
  have hg₂ := cur_eq_none_of_unused hr₂ fun b hb => hg b (List.mem_append_right _ hb)
  have hgs : g ≠ s := by
    rintro rfl
    rw [hg₁] at hs₁
    cases hs₁
  refine distinguishable_of_after
    (w := [⟨s, writeTxn (f 0)⟩, ⟨g, readTxn (f 0)⟩, ⟨g, readTxn m⟩])
    (noLateWriter_write_reads h₁ hc₁ s [(g, f 0), (g, m)])
    (noLateWriter_write_reads h₂ hc₂ s [(g, f 0), (g, m)]) ?_ ?_
  · rw [run_append_of_some hr₁]
    exact after_cur_eq_none hs₁ hg₁ hgs ((wf_run h₁ hr₁).ver_of_cur s m hs₁) hv₁
  · rw [run_append_of_some hr₂]
    exact after_cur_isSome hs₂ hg₂ hgs ((wf_run h₂ hr₂).below_eq_false hv₂ m)

/-- A session with different current versions in the two states. -/
theorem distinguishable_of_cur_some (h₁ : Admissible.noLateWriter l₁)
    (h₂ : Admissible.noLateWriter l₂) (hr₁ : (checker ν).run l₁ = some σ₁)
    (hr₂ : (checker ν).run l₂ = some σ₂) (hver : σ₁.ver = σ₂.ver) {s : ℕ} {p q : ν}
    (hs₁ : σ₁.cur s = some p) (hs₂ : σ₂.cur s = some q) (hne : p ≠ q) :
    Distinguishable .cc Admissible.noLateWriter l₁ l₂ := by
  have hp₁ := (wf_run h₁ hr₁).ver_of_cur s p hs₁
  have hq₂ := (wf_run h₂ hr₂).ver_of_cur s q hs₂
  have hp₂ : σ₂.ver p = true := by
    rw [← hver]
    exact hp₁
  have hq₁ : σ₁.ver q = true := by
    rw [hver]
    exact hq₂
  by_cases hpq : σ₂.below p q = true
  · refine distinguishable_symm (distinguishable_of_after (w := [⟨s, readTxn p⟩])
      (noLateWriter_append_reads h₂ [(s, p)]) (noLateWriter_append_reads h₁ [(s, p)]) ?_ ?_)
    · rw [run_append_of_some hr₂]
      exact after_read_eq_none hs₂ hp₂ hne hpq
    · rw [run_append_of_some hr₁, after_read_self hs₁]
      rfl
  · obtain ⟨g, hg⟩ := exists_unused_session (l₁ ++ l₂)
    have hg₁ := cur_eq_none_of_unused hr₁ fun b hb => hg b (List.mem_append_left _ hb)
    have hg₂ := cur_eq_none_of_unused hr₂ fun b hb => hg b (List.mem_append_right _ hb)
    have hgs : g ≠ s := by
      rintro rfl
      rw [hg₁] at hs₁
      cases hs₁
    refine distinguishable_of_after
      (w := [⟨s, readTxn q⟩, ⟨g, readTxn q⟩, ⟨g, readTxn p⟩])
      (noLateWriter_append_reads h₁ [(s, q), (g, q), (g, p)])
      (noLateWriter_append_reads h₂ [(s, q), (g, q), (g, p)]) ?_ ?_
    · rw [run_append_of_some hr₁]
      exact after_fork_eq_none hs₁ hg₁ hgs hp₁ hq₁ hne.symm
    · rw [run_append_of_some hr₂]
      exact after_fork_isSome hs₂ hg₂ hq₂ (by simpa using hpq)

/--
**The checker for CC with one key is exact.** Let the type of values be infinite. After two
inputs without a late writer, the checker is in different states only if the two inputs are
distinguishable: a common continuation gives two inputs without a late writer, and exactly one of
them satisfies CC.

The statement compares the checker with the checkers that are correct on the admissible set
`Admissible.noLateWriter`: each of these checkers is in different states after two
distinguishable inputs. For the admissible set of the writer-first inputs, see
`exactRel_writerFirst`, which follows with `OnlineChecker.Exact.exactRel_writerFirst`.
-/
theorem exact_noLateWriter [Infinite ν] :
    (checker ν).Exact .cc Admissible.noLateWriter Admissible.noLateWriter := by
  intro l₁ l₂ h₁ h₂ hne
  cases hr₁ : (checker ν).run l₁ with
  | none =>
    cases hr₂ : (checker ν).run l₂ with
    | none => exact absurd (hr₁.trans hr₂.symm) hne
    | some σ₂ =>
      exact distinguishable_of_after (w := []) (by simpa using h₁) (by simpa using h₂)
        (by simpa using hr₁) (by simp [hr₂])
  | some σ₁ =>
    cases hr₂ : (checker ν).run l₂ with
    | none =>
      exact distinguishable_symm (distinguishable_of_after (w := []) (by simpa using h₂)
        (by simpa using h₁) (by simpa using hr₂) (by simp [hr₁]))
    | some σ₂ =>
      have hσ : σ₁ ≠ σ₂ := fun e => hne (by rw [hr₁, hr₂, e])
      by_cases hver : σ₁.ver = σ₂.ver
      · by_cases hbel : σ₁.below = σ₂.below
        · have hcur : σ₁.cur ≠ σ₂.cur := fun e => hσ (Graph.ext hver hbel e)
          obtain ⟨s, hs⟩ := Function.ne_iff.mp hcur
          cases hs₁ : σ₁.cur s with
          | none =>
            cases hs₂ : σ₂.cur s with
            | none => exact absurd (hs₁.trans hs₂.symm) hs
            | some m =>
              exact distinguishable_symm (distinguishable_of_cur_none h₂ h₁ hr₂ hr₁ hs₂ hs₁)
          | some p =>
            cases hs₂ : σ₂.cur s with
            | none => exact distinguishable_of_cur_none h₁ h₂ hr₁ hr₂ hs₁ hs₂
            | some q =>
              exact distinguishable_of_cur_some h₁ h₂ hr₁ hr₂ hver hs₁ hs₂
                fun e => hs (by rw [hs₁, hs₂, e])
        · obtain ⟨a, ha⟩ := Function.ne_iff.mp hbel
          obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
          cases hb₁ : σ₁.below a b with
          | true =>
            exact distinguishable_of_below h₁ h₂ hr₁ hr₂ hver hb₁
              (Bool.eq_false_iff.mpr fun h => hb (hb₁.trans h.symm))
          | false =>
            exact distinguishable_symm (distinguishable_of_below h₂ h₁ hr₂ hr₁ hver.symm
              ((Bool.eq_false_or_eq_true _).resolve_right fun h => hb (hb₁.trans h.symm)) hb₁)
      · obtain ⟨x, hx⟩ := Function.ne_iff.mp hver
        cases hx₁ : σ₁.ver x with
        | true =>
          exact distinguishable_of_ver h₁ h₂ hr₁ hr₂ hx₁
            (Bool.eq_false_iff.mpr fun h => hx (hx₁.trans h.symm))
        | false =>
          exact distinguishable_symm (distinguishable_of_ver h₂ h₁ hr₂ hr₁
            ((Bool.eq_false_or_eq_true _).resolve_right fun h => hx (hx₁.trans h.symm)) hx₁)

/-! ### Consequences -/

/--
After two inputs without a late writer, the checker is in the same state if and only if the two
inputs are not distinguishable. The admissible set is `Admissible.noLateWriter`.
-/
theorem run_eq_iff [Infinite ν] (h₁ : Admissible.noLateWriter l₁)
    (h₂ : Admissible.noLateWriter l₂) :
    (checker ν).run l₁ = (checker ν).run l₂ ↔
      ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂ :=
  exact_noLateWriter.run_eq_iff monitors h₁ h₂

/--
**The smallest number of states.** Let `C'` be a checker that is correct for CC on
`Admissible.noLateWriter`. On each set of inputs without a late writer on which `C'` reaches a
finite number of states, the checker reaches at most as many states as `C'`.
-/
theorem ncard_le [Infinite ν] {C' : OnlineChecker Unit ν}
    (hm : C'.Monitors .cc Admissible.noLateWriter) {Q : Set (List (Arrival Unit ν))}
    (hQ : ∀ l ∈ Q, Admissible.noLateWriter l) (hfin : (C'.run '' Q).Finite) :
    ((checker ν).run '' Q).ncard ≤ (C'.run '' Q).ncard :=
  exact_noLateWriter.ncard_le hm hQ hfin

/--
**The smallest number of bits.** Let `C'` be a checker that is correct for CC on
`Admissible.noLateWriter`. A bit bound of `C'` on a set of inputs without a late writer is a bit
bound of the checker.
-/
theorem usesBits [Infinite ν] {C' : OnlineChecker Unit ν}
    (hm : C'.Monitors .cc Admissible.noLateWriter) {Q : List (Arrival Unit ν) → Prop}
    (hQ : ∀ l, Q l → Admissible.noLateWriter l) {b : ℕ} (hb : C'.UsesBits Q b) :
    (checker ν).UsesBits Q b :=
  exact_noLateWriter.usesBits hm hQ hb

/--
**Writer-first inputs.** After two writer-first inputs with the same writer-first continuations,
the checker is in different states only if the two inputs are distinguishable with writer-first
inputs. This is the property `OnlineChecker.ExactRel`. It compares the checker with the checkers
that are correct on `Admissible.writerFirst`, for inputs with the same admissible continuations.
The proof is `OnlineChecker.Exact.exactRel_writerFirst` with `exact_noLateWriter`.
-/
theorem exactRel_writerFirst [Infinite ν] :
    (checker ν).ExactRel .cc Admissible.writerFirst Admissible.writerFirst :=
  exact_noLateWriter.exactRel_writerFirst

/--
After two writer-first inputs with the same writer-first continuations, the checker is in the
same state if and only if the two inputs are not distinguishable with writer-first inputs. Two
writer-first inputs have the same writer-first continuations if and only if they have the same
last writes (`OnlineChecker.sameFutures_writerFirst_iff`).
-/
theorem run_eq_iff_writerFirst [Infinite ν] (h₁ : Admissible.writerFirst l₁)
    (h₂ : Admissible.writerFirst l₂) (hs : SameFutures Admissible.writerFirst l₁ l₂) :
    (checker ν).run l₁ = (checker ν).run l₂ ↔
      ¬ Distinguishable .cc Admissible.writerFirst l₁ l₂ :=
  exactRel_writerFirst.run_eq_iff monitors_writerFirst h₁ h₂ hs

/-! ### The number of states -/

/-- Session 0 writes the values of `vs`, one write for each transaction. -/
def writes (vs : List ν) : List (Arrival Unit ν) := vs.map fun v => ⟨0, writeTxn v⟩

omit [DecidableEq ν] in
theorem writes_concat (vs : List ν) (c : ν) :
    writes (vs ++ [c]) = writes vs ++ [⟨0, writeTxn c⟩] := by
  simp [writes]

theorem noLateWriter_writes {vs : List ν} (hnd : vs.Nodup) :
    Admissible.noLateWriter (writes vs) := by
  induction vs using List.reverseRecOn with
  | nil => exact Admissible.noLateWriter_nil
  | append_singleton vs c ih =>
    have hnd₁ : (c :: vs).Nodup := List.nodup_append_comm.mp hnd
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd₁
    rw [writes_concat]
    refine (ih hnd').concat (intConsistent_writeTxn c) fun k v hv => ?_
    obtain rfl : c = v := by simpa using hv
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have hvc : v ≠ c := fun e => hc (e ▸ hv)
    exact ⟨by simp, by simpa using hvc⟩

omit [DecidableEq ν] in
theorem numVersions_writes (vs : List ν) : numVersions (writes vs) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h : numVersions (writes (v :: vs)) = 1 + numVersions (writes vs) := rfl
    rw [h, ih, List.length_cons, Nat.add_comm]

/--
The state after the writes of different values by one session: the order of the state is the
order of the writes.
-/
theorem run_writes {vs : List ν} (hnd : vs.Nodup) :
    ∃ σ, (checker ν).run (writes vs) = some σ ∧ (∀ x y, σ.below x y = true ↔ ltOf vs x y) ∧
      (∀ m, σ.cur 0 = some m → ∀ x, (x = m ∨ σ.below x m = true) ↔ x ∈ vs) ∧
        (σ.cur 0 = none → vs = []) := by
  induction vs using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty, rfl, fun x y => ?_, fun m hm => (by cases hm), fun _ => rfl⟩
    simp [Graph.empty, ltOf]
  | append_singleton vs c ih =>
    have hnd₁ : (c :: vs).Nodup := List.nodup_append_comm.mp hnd
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd₁
    obtain ⟨σ, hσ, hbel, hcur, hnone⟩ := ih hnd'
    have hxc : ∀ x, σ.below x c = false := fun x =>
      Bool.eq_false_iff.mpr fun h => hc ((hbel x c).mp h).mem_right
    refine ⟨σ.write 0 c, ?_, fun x y => ?_, fun m hm x => ?_, fun h => ?_⟩
    · rw [writes_concat, run_concat_of_some hσ, step_writeTxn]
    · rw [ltOf_concat hc, ← hbel]
      cases hc0 : σ.cur 0 with
      | none =>
        have hvs := hnone hc0
        subst hvs
        simp [Graph.write, hc0]
      | some m =>
        have hx := hcur m hc0 x
        simp only [Graph.write, hc0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rw [hx]
        exact or_congr Iff.rfl and_comm
    · have hm' : c = m := by simpa [Graph.write] using hm
      subst hm'
      cases hc0 : σ.cur 0 with
      | none =>
        have hvs := hnone hc0
        subst hvs
        simp [Graph.write, hc0, hxc]
      | some m' =>
        have hx := hcur m' hc0 x
        simp only [Graph.write, hc0, hxc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.mem_append, List.mem_singleton, Bool.false_or, true_and]
        rw [hx]
        exact or_comm
    · simp [Graph.write] at h

/-- Two lists of different values give the same state only if they have the same order. -/
theorem ltOf_iff_of_run_writes_eq {vs ws : List ν} (hv : vs.Nodup) (hw : ws.Nodup)
    (h : (checker ν).run (writes vs) = (checker ν).run (writes ws)) (x y : ν) :
    ltOf vs x y ↔ ltOf ws x y := by
  obtain ⟨σ, hσ, hbel, -⟩ := run_writes hv
  obtain ⟨τ, hτ, hbel', -⟩ := run_writes hw
  obtain rfl : σ = τ := Option.some.inj (hσ.symm.trans (h.trans hτ))
  exact (hbel x y).symm.trans (hbel' x y)

/--
**The number of states.** For each `N`, a finite set of inputs without a late writer exists, each
with `N` versions, on which the checker reaches `N !` states or more. With `ncard_le`, each
checker that is correct for CC on `Admissible.noLateWriter` reaches `N !` states or more on this
set.
-/
theorem factorial_le_ncard (N : ℕ) :
    ∃ Q : Set (List (Arrival Unit ℕ)), Q.Finite ∧
      (∀ l ∈ Q, Admissible.noLateWriter l ∧ numVersions l = N) ∧
        N ! ≤ ((checker ℕ).run '' Q).ncard := by
  let F : Equiv.Perm (Fin N) → List (Arrival Unit ℕ) := fun π => writes (OneKey.order π)
  have hinj : Function.Injective ((checker ℕ).run ∘ F) := by
    intro π ρ h
    by_contra hne
    obtain ⟨v, v', h₁, h₂⟩ := OneKey.exists_ltOf_of_ne hne
    exact h₂ ((ltOf_iff_of_run_writes_eq (OneKey.nodup_order π) (OneKey.nodup_order ρ) h _ _).mp
      h₁)
  refine ⟨Set.range F, Set.finite_range F, ?_, ?_⟩
  · rintro l ⟨π, rfl⟩
    exact ⟨noLateWriter_writes (OneKey.nodup_order π), by simp [F, numVersions_writes,
      OneKey.order]⟩
  · rw [← Set.range_comp, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-! ### No exact checker on writer-first inputs -/

/-- One write, and two writes of one session, are distinguishable with writer-first inputs for
each level from RA. The continuation is one read of the first value in session 0. -/
theorem distinguishable_writes {I : Level} (hI : .ra ≤ I) :
    Distinguishable I Admissible.writerFirst (writes [1]) (writes [1, 2]) := by
  refine ⟨[⟨0, readTxn 1⟩], by decide +kernel, by decide +kernel, fun h => ?_⟩
  exact (by decide +kernel : ¬ ofTrace (writes [1, 2] ++ [⟨0, readTxn 1⟩]) ⊨ .ra)
    ((h.mp (Sat.mono (Level.le_ser I) (by decide +kernel))).mono hI)

/--
**No correct checker is exact on writer-first inputs.** Let the admissible set `A` contain the
writer-first inputs, and let each input in `A` be prefix-resolved. Let the class `P` contain the
empty input, one write, and two writes of one session. Then no checker that is correct on `A` is
exact on `P`, for each level from RA. This is the reason for the admissible set
`Admissible.noLateWriter` in `exact_noLateWriter`. The proof uses the general statement
`OnlineChecker.not_exact_of_distinguishable`.
-/
theorem not_exact_writerFirst {I : Level} (hI : .ra ≤ I) {A P : List (Arrival Unit ℕ) → Prop}
    (hA : ∀ l, Admissible.writerFirst l → A l) (hA' : ∀ l, A l → Admissible.prefixResolved l)
    (h₀ : P []) (h₁ : P (writes [1])) (h₂ : P (writes [1, 2])) {C : OnlineChecker Unit ℕ}
    (hm : C.Monitors I A) : ¬ C.Exact I A P := fun h =>
  not_exact_of_distinguishable (A := Admissible.writerFirst)
    (P := fun l => P l ∧ Admissible.writerFirst l) (fun _ h => h) (fun l hl => hm l (hA l hl))
    ⟨h₀, by decide +kernel⟩ ⟨h₁, by decide +kernel⟩ ⟨h₂, by decide +kernel⟩
    (Sat.mono (Level.le_ser I) (by decide +kernel))
    (Sat.mono (Level.le_ser I) (by decide +kernel)) (distinguishable_writes hI)
    (h.writerFirst_of_prefixResolved hA')

/-! ### The level -/

/-- A session reads the version 2 and then the older version 1. -/
def causal : List (Arrival Unit ℕ) :=
  [⟨0, ⟨[.write () 1]⟩⟩, ⟨1, ⟨[.read () 1, .write () 2]⟩⟩, ⟨2, ⟨[.read () 2]⟩⟩,
    ⟨2, ⟨[.read () 1]⟩⟩]

/-- Two transactions read the version 1 and write a new version. -/
def lostUpdate : List (Arrival Unit ℕ) :=
  [⟨0, ⟨[.write () 1]⟩⟩, ⟨1, ⟨[.read () 1, .write () 2]⟩⟩, ⟨2, ⟨[.read () 1, .write () 3]⟩⟩]

/-- The checker is not correct for RA: the writer-first input `causal` satisfies RA and does not
satisfy CC, and the checker rejects it. -/
theorem cc_ne_ra : Admissible.writerFirst causal ∧ ofTrace causal ⊨ .ra ∧
    ¬ ofTrace causal ⊨ .cc ∧ (checker ℕ).verdictAfter causal = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The checker is not correct for SI: the writer-first input `lostUpdate` satisfies CC and does
not satisfy SI, and the checker accepts it. -/
theorem cc_ne_si : Admissible.writerFirst lostUpdate ∧ ofTrace lostUpdate ⊨ .cc ∧
    ¬ ofTrace lostUpdate ⊨ .si ∧ (checker ℕ).verdictAfter lostUpdate = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end IsolationMonitoring.Optimal.CC.OneKey
