module

public import IsolationMonitoring.Foundations.ListOrder
public import IsolationMonitoring.Monitoring.OneKey.Bound
public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.EmptyInput
public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Optimal.CC.Correct

/-!
# The checker for CC with one key is exact

Assume decidable equality on values. For exactness and its consequences, assume infinitely
many values. The online checker `Optimal.CC.OneKey.checker` is exact for causal consistency
(CC) on all inputs without a late writer. If two such inputs give different states, a common
continuation gives two admissible inputs with different verdicts. Each checker correct on
`Admissible.noLateWriter` must also reach different states on these inputs.

A checker correct only on `Admissible.writerFirst` can reach fewer states on some sets.
The bridge `OnlineChecker.Exact.exactRel_writerFirst` compares inputs in one `SameFutures` class.
These inputs admit the same writer-first continuations.

The bit bounds limit the number of reached states by giving codes for them. They give no
bound on the memory or time of the executable checker.

## Main definitions

* `Optimal.CC.OneKey.Graph.after σ w`: the state after the arrivals `w` from the state `σ`.
* `Optimal.CC.OneKey.writes vs`: session 0 writes the values of `vs`, one write for each
  transaction.
* `Optimal.CC.OneKey.writeFamily N`: session 0 writes the natural numbers below `N` in each
  possible order, one write per transaction.

## Main statements

* `Optimal.CC.OneKey.exact_noLateWriter`: **the checker is exact for CC on the inputs without a
  late writer**, for an infinite type of values. The admissible set is
  `Admissible.noLateWriter`.
* `Optimal.CC.OneKey.run_eq_iff`: the checker is in the same state after two admissible inputs if
  and only if the inputs are not distinguishable.
* `Optimal.CC.OneKey.ncard_le`: let the other checker be correct on `Admissible.noLateWriter`.
  On any subset where it reaches finitely many states, our checker reaches at most that many.
* `Optimal.CC.OneKey.isLeast_ncard`: if our checker reaches finitely many states on such a
  subset, it attains the minimum among correct checkers with finite image there.
* `Optimal.CC.OneKey.usesBits` and `Optimal.CC.OneKey.usesBits_of_monitors`: on each subset of
  `Admissible.noLateWriter`, the checker meets each bit bound of a checker correct on the full set.
* `Optimal.CC.OneKey.exactRel_writerFirst`, `Optimal.CC.OneKey.run_eq_iff_writerFirst`: the
  statements for writer-first inputs with the same writer-first continuations.
* `Optimal.CC.OneKey.writeFamily_spec`, `Optimal.CC.OneKey.ncard_writeFamily`,
  `Optimal.CC.OneKey.ncard_run_writeFamily`: the family has `N!` writer-first inputs with
  exactly `N` versions each. The checker reaches exactly `N!` states on this family.
* `Optimal.CC.OneKey.factorial_le_ncard_of_monitors`: each checker correct for CC on
  `Admissible.noLateWriter` reaches at least `N!` states on this family.
* `Optimal.CC.OneKey.factorial_le_ncard_of_monitors_writerFirst`: the same bound holds for
  checkers correct on `Admissible.writerFirst`. All inputs in the family admit the same
  writer-first continuations.
* `Optimal.CC.OneKey.not_exact_writerFirst`: let `writerFirst ⊆ A ⊆ prefixResolved`.
  Let `P` contain `[]`, `writes [1]` and `writes [1, 2]`. From RA through SER, no checker
  correct on `A` is exact on `P`.
* `Optimal.CC.OneKey.causal_sat_ra_not_cc`: the checker rejects the writer-first input
  `causal`, which satisfies RA and violates CC.
* `Optimal.CC.OneKey.lostUpdate_sat_cc_not_si`: the checker accepts the writer-first input
  `lostUpdate`, which satisfies CC and violates SI.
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

theorem read_of_cur_none {s : ℕ} (h : σ.cur s = none) (t : ν) :
    σ.read s t = some (σ.setCur s t) := by
  simp [Graph.read, h]

theorem read_self {s : ℕ} {t : ν} (h : σ.cur s = some t) : σ.read s t = some σ := by
  simp [Graph.read, h]

theorem read_of_below {s : ℕ} {m t : ν} (h : σ.cur s = some m) (hne : t ≠ m)
    (hb : σ.below t m = true) : σ.read s t = none := by
  simp [Graph.read, h, hne, hb]

theorem read_of_not_below {s : ℕ} {m t : ν} (h : σ.cur s = some m) (hne : t ≠ m)
    (hb : σ.below t m = false) : σ.read s t = some (σ.join s m t) := by
  simp [Graph.read, h, hne, hb]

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

/-- A session without a current version reads version `b` and then a different version `a`.
The checker rejects the reads if `a` is below `b`. -/
theorem after_test_eq_none {g : ℕ} {a b : ν} (hg : σ.cur g = none) (ha : σ.ver a = true)
    (hb : σ.ver b = true) (hne : a ≠ b) (hab : σ.below a b = true) :
    σ.after [⟨g, readTxn b⟩, ⟨g, readTxn a⟩] = none := by
  have h₁ : σ.step ⟨g, readTxn b⟩ = some (σ.setCur g b) := by
    rw [step_readTxn, ite_eq_left hb, read_of_cur_none hg]
  have h₂ : (σ.setCur g b).step ⟨g, readTxn a⟩ = none := by
    rw [step_readTxn, ite_eq_left (show (σ.setCur g b).ver a = true from ha)]
    exact read_of_below (m := b) (by simp [Graph.cur_setCur]) hne hab
  simp [Graph.after_cons, h₁, h₂]

/-- A session without a current version reads version `b` and then value `a`.
The checker accepts the reads if `a` is not below `b`. -/
theorem after_test_isSome {g : ℕ} {a b : ν} (hg : σ.cur g = none) (hb : σ.ver b = true)
    (hab : σ.below a b = false) :
    (σ.after [⟨g, readTxn b⟩, ⟨g, readTxn a⟩]).isSome = true := by
  have h₁ : σ.step ⟨g, readTxn b⟩ = some (σ.setCur g b) := by
    rw [step_readTxn, ite_eq_left hb, read_of_cur_none hg]
  have h₂ : ((σ.setCur g b).step ⟨g, readTxn a⟩).isSome = true := by
    rw [step_readTxn]
    split
    · refine read_isSome fun m hm => ?_
      obtain rfl : b = m := by simpa [Graph.cur_setCur] using hm
      exact hab
    · rfl
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h₂
  simp [Graph.after_cons, h₁, hτ]

/-- Let `x` be a version, `c` a fresh value and `σ.below x c = false`. A session without
a current version writes `c`, reads `x` and reads `c`. The checker rejects these arrivals. -/
theorem after_ver_eq_none {g : ℕ} {x c : ν} (hg : σ.cur g = none) (hx : σ.ver x = true)
    (hc : σ.ver c = false) (hxc : σ.below x c = false) :
    σ.after [⟨g, writeTxn c⟩, ⟨g, readTxn x⟩, ⟨g, readTxn c⟩] = none := by
  have hne : x ≠ c := fun e => by
    rw [e, hc] at hx
    cases hx
  have hcur : (σ.write g c).cur g = some c := by simp [Graph.cur_write]
  have hbel : (σ.write g c).below x c = false := by simp [Graph.below_write, hxc, hg]
  have h₂ : (σ.write g c).step ⟨g, readTxn x⟩ = some ((σ.write g c).join g c x) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.ver_write, hx]), read_of_not_below hcur hne hbel]
  have h₃ : ((σ.write g c).join g c x).step ⟨g, readTxn c⟩ = none := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.ver_join, Graph.ver_write])]
    exact read_of_below (m := x) (by simp [Graph.cur_join]) (Ne.symm hne)
      (by simp [Graph.below_join])
  simp [Graph.after_cons, step_writeTxn, h₂, h₃]

/-- Let `x` differ from `c` and have no entry in the version set. The checker accepts a write
of `c` followed by reads of `x` and `c` in that session. -/
theorem after_ver_isSome {g : ℕ} {x c : ν} (hx : σ.ver x = false) (hne : x ≠ c) :
    (σ.after [⟨g, writeTxn c⟩, ⟨g, readTxn x⟩, ⟨g, readTxn c⟩]).isSome = true := by
  have h₂ : (σ.write g c).step ⟨g, readTxn x⟩ = some (σ.write g c) := by
    rw [step_readTxn, ite_eq_right (by simp [Graph.ver_write, hx, hne])]
  have h₃ : (σ.write g c).step ⟨g, readTxn c⟩ = some (σ.write g c) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.ver_write]),
      read_self (by simp [Graph.cur_write])]
  simp [Graph.after_cons, step_writeTxn, h₂, h₃]

/-- Session `s` has current version `m` and writes a fresh version `c`. A session without a
current version reads `c` and then `m`. The checker rejects these arrivals. -/
theorem after_cur_eq_none {s g : ℕ} {m c : ν} (hs : σ.cur s = some m) (hg : σ.cur g = none)
    (hm : σ.ver m = true) (hc : σ.ver c = false) :
    σ.after [⟨s, writeTxn c⟩, ⟨g, readTxn c⟩, ⟨g, readTxn m⟩] = none := by
  have hgs : g ≠ s := ne_of_apply_ne σ.cur (by simp [hg, hs])
  have hne : m ≠ c := fun e => by
    rw [e, hc] at hm
    cases hm
  have hcur : (σ.write s c).cur g = none := by
    simp [Graph.cur_write, Function.update_of_ne hgs, hg]
  have h₂ : (σ.write s c).step ⟨g, readTxn c⟩ = some ((σ.write s c).setCur g c) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.ver_write]), read_of_cur_none hcur]
  have h₃ : ((σ.write s c).setCur g c).step ⟨g, readTxn m⟩ = none := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.ver_setCur, Graph.ver_write, hm])]
    exact read_of_below (m := c) (by simp [Graph.cur_setCur]) hne
      (by simp [Graph.below_setCur, Graph.below_write, hs])
  simp [Graph.after_cons, step_writeTxn, h₂, h₃]

/-- Let distinct sessions `s` and `g` have no current version. If `m` is not below `c`, the
checker accepts a write of `c` by `s` followed by reads of `c` and `m` by `g`. -/
theorem after_cur_isSome {s g : ℕ} {m c : ν} (hs : σ.cur s = none) (hg : σ.cur g = none)
    (hgs : g ≠ s) (hmc : σ.below m c = false) :
    (σ.after [⟨s, writeTxn c⟩, ⟨g, readTxn c⟩, ⟨g, readTxn m⟩]).isSome = true := by
  have hcur : (σ.write s c).cur g = none := by
    simp [Graph.cur_write, Function.update_of_ne hgs, hg]
  have h₂ : (σ.write s c).step ⟨g, readTxn c⟩ = some ((σ.write s c).setCur g c) := by
    rw [step_readTxn, ite_eq_left (by simp [Graph.ver_write]), read_of_cur_none hcur]
  have h₃ : (((σ.write s c).setCur g c).step ⟨g, readTxn m⟩).isSome = true := by
    rw [step_readTxn]
    split
    · refine read_isSome fun m' hm' => ?_
      obtain rfl : c = m' := by simpa [Graph.cur_setCur] using hm'
      simp [Graph.below_setCur, Graph.below_write, hmc, hs]
    · rfl
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h₃
  simp [Graph.after_cons, step_writeTxn, h₂, hτ]

/-- A session with current version `q` reads a different version `p` below `q`.
The checker rejects this read. -/
theorem after_read_eq_none {s : ℕ} {p q : ν} (hs : σ.cur s = some q) (hp : σ.ver p = true)
    (hne : p ≠ q) (hpq : σ.below p q = true) : σ.after [⟨s, readTxn p⟩] = none := by
  simp [Graph.after_cons, step_readTxn, hp, read_of_below hs hne hpq]

/-- A session reads its current version. The state does not change. -/
theorem after_read_self {s : ℕ} {p : ν} (hs : σ.cur s = some p) :
    σ.after [⟨s, readTxn p⟩] = some σ := by
  by_cases hp : σ.ver p = true <;> simp [Graph.after_cons, step_readTxn, hp, read_self hs]

/-- Session `s` has current version `p` and reads a different version `q`. A session without
a current version reads `q` and then `p`. The checker rejects these arrivals. -/
theorem after_fork_eq_none {s g : ℕ} {p q : ν} (hs : σ.cur s = some p) (hg : σ.cur g = none)
    (hp : σ.ver p = true) (hq : σ.ver q = true) (hne : q ≠ p) :
    σ.after [⟨s, readTxn q⟩, ⟨g, readTxn q⟩, ⟨g, readTxn p⟩] = none := by
  have hgs : g ≠ s := ne_of_apply_ne σ.cur (by simp [hg, hs])
  rw [Graph.after_cons, step_readTxn, ite_eq_left hq]
  by_cases hqp : σ.below q p = true
  · rw [read_of_below hs hne hqp]
    rfl
  · rw [read_of_not_below hs hne (by simpa using hqp), Option.bind_some]
    exact after_test_eq_none (by simp [Graph.cur_join, Function.update_of_ne hgs, hg]) hp hq
      hne.symm (by simp [Graph.below_join])

/-- Session `s` reads its current version `q`. A session without a current version reads `q`
and then `p`. The checker accepts the reads if `p` is not below `q`. -/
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

/-- Let `c` occur in no external read or last write of an input without a late writer. A write
of `c` followed by transactions with one read preserves `Admissible.noLateWriter`. -/
theorem noLateWriter_write_reads (h : Admissible.noLateWriter l) {c : ν}
    (hc : ∀ b ∈ l, ((), c) ∉ b.txn.extReads ∧ b.txn.lastWrite () ≠ some c) (s : ℕ)
    (rs : List (ℕ × ν)) :
    Admissible.noLateWriter (l ++ ⟨s, writeTxn c⟩ :: rs.map fun p => ⟨p.1, readTxn p.2⟩) := by
  rw [List.append_cons]
  refine noLateWriter_append_reads (h.concat (intConsistent_writeTxn c) fun k v hv => ?_) rs
  obtain rfl : c = v := by simpa using hv
  exact ⟨by simp, hc⟩

/-- After a successful run, a session without an arrival has no current version. -/
theorem cur_eq_none_of_unused (h : (checker ν).run l = some σ) {g : ℕ}
    (hg : ∀ b ∈ l, b.sid ≠ g) : σ.cur g = none := by
  cases hc : σ.cur g with
  | none => rfl
  | some m =>
    obtain ⟨b, hb, hbs⟩ := cur_run h hc
    exact absurd hbs (hg b hb)

/-- After a successful run, a value that occurs in no last write is not a version. -/
theorem ver_eq_false_of_unused (h : (checker ν).run l = some σ) {c : ν}
    (hc : ∀ b ∈ l, b.txn.lastWrite () ≠ some c) : σ.ver c = false := by
  rw [Bool.eq_false_iff]
  intro hv
  obtain ⟨b, hb, hbc⟩ := (ver_run h c).mp hv
  exact hc b hb hbc

theorem Graph.WF.below_eq_false (wf : σ.WF) {c : ν} (hc : σ.ver c = false) (x : ν) :
    σ.below x c = false := by
  rw [Bool.eq_false_iff]
  intro hb
  rw [(wf.ver_of_below x c hb).2] at hc
  cases hc

/-! ### Different states are distinguishable -/

/-- A common continuation under `Admissible.noLateWriter` separates two inputs for CC if the
checker rejects the first extension and accepts the second. -/
theorem distinguishable_of_after {w : List (Arrival Unit ν)}
    (h₁ : Admissible.noLateWriter (l₁ ++ w)) (h₂ : Admissible.noLateWriter (l₂ ++ w))
    (hn : (checker ν).run (l₁ ++ w) = none)
    (hs : ((checker ν).run (l₂ ++ w)).isSome = true) :
    Distinguishable .cc Admissible.noLateWriter l₁ l₂ := by
  refine ⟨w, h₁, h₂, fun hiff => ?_⟩
  have hv₂ : ofTrace (l₂ ++ w) ⊨ .cc := (monitors _ h₂).mp hs
  have hv₁ : ((checker ν).run (l₁ ++ w)).isSome = true := (monitors _ h₁).mpr (hiff.mpr hv₂)
  simp [hn] at hv₁

/-- Assume infinitely many values. After successful runs on inputs without a late writer,
a version in only the first state makes the inputs distinguishable for CC. -/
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

/-- Let two successful runs on inputs without a late writer give the same versions.
If only the first order relates `a` to `b`, the inputs are distinguishable for CC. -/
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

/-- Assume infinitely many values. Let two runs on inputs without a late writer succeed.
A session with a current version only in the first state makes the inputs distinguishable. -/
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
  have hgs : g ≠ s := ne_of_apply_ne σ₁.cur (by simp [hg₁, hs₁])
  refine distinguishable_of_after
    (w := [⟨s, writeTxn (f 0)⟩, ⟨g, readTxn (f 0)⟩, ⟨g, readTxn m⟩])
    (noLateWriter_write_reads h₁ hc₁ s [(g, f 0), (g, m)])
    (noLateWriter_write_reads h₂ hc₂ s [(g, f 0), (g, m)]) ?_ ?_
  · rw [run_append_of_some hr₁]
    exact after_cur_eq_none hs₁ hg₁ ((wf_run h₁ hr₁).ver_of_cur s m hs₁) hv₁
  · rw [run_append_of_some hr₂]
    exact after_cur_isSome hs₂ hg₂ hgs ((wf_run h₂ hr₂).below_eq_false hv₂ m)

/-- Let two successful runs on inputs without a late writer give the same versions.
A session with different current versions makes the inputs distinguishable for CC. -/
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
    refine distinguishable_of_after
      (w := [⟨s, readTxn q⟩, ⟨g, readTxn q⟩, ⟨g, readTxn p⟩])
      (noLateWriter_append_reads h₁ [(s, q), (g, q), (g, p)])
      (noLateWriter_append_reads h₂ [(s, q), (g, q), (g, p)]) ?_ ?_
    · rw [run_append_of_some hr₁]
      exact after_fork_eq_none hs₁ hg₁ hp₁ hq₁ hne.symm
    · rw [run_append_of_some hr₂]
      exact after_fork_isSome hs₂ hg₂ hq₂ (by simpa using hpq)

/--
**The checker for CC with one key is exact.** Assume infinitely many values with decidable
equality. If two inputs without a late writer give different states, a common continuation
gives two inputs without a late writer. Exactly one of these extensions satisfies CC.

Each checker correct for CC on the larger set `Admissible.noLateWriter` must also separate
the two inputs. A checker correct only on `Admissible.writerFirst` can reach fewer states
on some sets. The bridge `exactRel_writerFirst` gives the comparison within each class of
writer-first inputs with the same writer-first continuations.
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
Assume infinitely many values with decidable equality. On `Admissible.noLateWriter`, this
checker reaches equal states exactly when no common admissible continuation gives different
CC verdicts. Each checker correct on this larger set must separate distinguishable inputs.
Another correct checker can also separate indistinguishable inputs. The writer-first result
is `run_eq_iff_writerFirst`.
-/
theorem run_eq_iff [Infinite ν] (h₁ : Admissible.noLateWriter l₁)
    (h₂ : Admissible.noLateWriter l₂) :
    (checker ν).run l₁ = (checker ν).run l₂ ↔
      ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂ :=
  exact_noLateWriter.run_eq_iff monitors h₁ h₂

/--
Assume infinitely many values with decidable equality. Let each member of `Q` be in
`Admissible.noLateWriter`. Let `C'` be correct for CC on all of `Admissible.noLateWriter`.
If `C'` reaches finitely many states on `Q`, this checker reaches at most that many states on `Q`.
A checker correct only on `Admissible.writerFirst` can reach fewer states on some sets.
The bridge `exactRel_writerFirst` gives the comparison on writer-first inputs within one
`SameFutures` class.
-/
theorem ncard_le [Infinite ν] {C' : OnlineChecker Unit ν}
    (hm : C'.Monitors .cc Admissible.noLateWriter) {Q : Set (List (Arrival Unit ν))}
    (hQ : ∀ l ∈ Q, Admissible.noLateWriter l) (hfin : (C'.run '' Q).Finite) :
    ((checker ν).run '' Q).ncard ≤ (C'.run '' Q).ncard :=
  exact_noLateWriter.ncard_le hm hQ hfin

/--
Assume infinitely many values with decidable equality. Let each member of `Q` be in
`Admissible.noLateWriter`. Suppose this checker reaches finitely many states on `Q`.
It reaches the fewest states on `Q` among checkers that meet both conditions below.

* The checker is correct for CC on all of `Admissible.noLateWriter`.
* The checker reaches finitely many states on `Q`.

For the smaller domain `Admissible.writerFirst`, `exactRel_writerFirst` compares inputs
within one `SameFutures` class.
-/
theorem isLeast_ncard [Infinite ν] {Q : Set (List (Arrival Unit ν))}
    (hQ : ∀ l ∈ Q, Admissible.noLateWriter l) (hfin : ((checker ν).run '' Q).Finite) :
    IsLeast {n | ∃ D : OnlineChecker Unit ν, D.Monitors .cc Admissible.noLateWriter ∧
      (D.run '' Q).Finite ∧ (D.run '' Q).ncard = n} ((checker ν).run '' Q).ncard :=
  exact_noLateWriter.isLeast_ncard monitors hQ hfin

/--
Assume infinitely many values with decidable equality. Let each member of `Q` be in
`Admissible.noLateWriter`. Let `C'` be correct for CC on all of `Admissible.noLateWriter`.
A code of `b` bits for the states of `C'` on `Q` gives the same bit bound for this checker on `Q`.
A checker correct only on `Admissible.writerFirst` can reach fewer states on some sets.
The bridge `exactRel_writerFirst` gives the comparison on writer-first inputs within one
`SameFutures` class.
-/
theorem usesBits [Infinite ν] {C' : OnlineChecker Unit ν}
    (hm : C'.Monitors .cc Admissible.noLateWriter) {Q : List (Arrival Unit ν) → Prop}
    (hQ : ∀ l, Q l → Admissible.noLateWriter l) {b : ℕ} (hb : C'.UsesBits Q b) :
    (checker ν).UsesBits Q b :=
  exact_noLateWriter.usesBits hm hQ hb

/--
Assume infinitely many values with decidable equality. Let each member of `Q` be in
`Admissible.noLateWriter`. Let `C'` be correct for CC on this full domain.
If `b` bits suffice for its states on `Q`, they also suffice for this checker on `Q`.
A checker correct only on `Admissible.writerFirst` can reach fewer states on some sets.
The bridge `exactRel_writerFirst` compares writer-first inputs within one `SameFutures` class.
-/
theorem usesBits_of_monitors [Infinite ν] {C' : OnlineChecker Unit ν}
    (hm : C'.Monitors .cc Admissible.noLateWriter) {Q : List (Arrival Unit ν) → Prop}
    (hQ : ∀ l, Q l → Admissible.noLateWriter l) {b : ℕ} (hb : C'.UsesBits Q b) :
    (checker ν).UsesBits Q b :=
  usesBits hm hQ hb

/--
Assume infinitely many values with decidable equality. Let two writer-first inputs have the
same writer-first continuations. Different states imply that a common writer-first continuation
separates them for CC. This compares the checker with checkers correct on
`Admissible.writerFirst`. The bridge `OnlineChecker.Exact.exactRel_writerFirst` uses exactness
on the larger set `Admissible.noLateWriter`.
-/
theorem exactRel_writerFirst [Infinite ν] :
    (checker ν).ExactRel .cc Admissible.writerFirst Admissible.writerFirst :=
  exact_noLateWriter.exactRel_writerFirst

/--
Assume infinitely many values with decidable equality. Let two writer-first inputs have the
same writer-first continuations. The checker reaches the same state exactly when no such
continuation separates the inputs for CC. The bridge `exactRel_writerFirst` gives this result
from the comparison with checkers correct on the larger set `Admissible.noLateWriter`.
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
    simp [Graph.below, Graph.empty, ltOf]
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
        simp [Graph.below_write, hc0]
      | some m =>
        have hx := hcur m hc0 x
        simp only [Graph.below_write, hc0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rw [hx]
        exact or_congr Iff.rfl and_comm
    · have hm' : c = m := by simpa [Graph.cur_write] using hm
      subst hm'
      cases hc0 : σ.cur 0 with
      | none =>
        have hvs := hnone hc0
        subst hvs
        simp [Graph.below_write, hc0, hxc]
      | some m' =>
        have hx := hcur m' hc0 x
        simp only [Graph.below_write, hc0, hxc, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, List.mem_append, List.mem_singleton, Bool.false_or, true_and]
        rw [hx]
        exact or_comm
    · simp [Graph.cur_write] at h

/-- Two lists of different values give the same state only if they have the same order. -/
theorem ltOf_iff_of_run_writes_eq {vs ws : List ν} (hv : vs.Nodup) (hw : ws.Nodup)
    (h : (checker ν).run (writes vs) = (checker ν).run (writes ws)) (x y : ν) :
    ltOf vs x y ↔ ltOf ws x y := by
  obtain ⟨σ, hσ, hbel, -⟩ := run_writes hv
  obtain ⟨τ, hτ, hbel', -⟩ := run_writes hw
  obtain rfl : σ = τ := Option.some.inj (hσ.symm.trans (h.trans hτ))
  exact (hbel x y).symm.trans (hbel' x y)

/-- All orders of the natural numbers below `N`. Session 0 writes each value once, with one
write per transaction. For `N = 0`, the family contains only the empty input. -/
def writeFamily (N : ℕ) : Set (List (Arrival Unit ℕ)) :=
  Set.range fun π : Equiv.Perm (Fin N) => writes (OneKey.order π)

/-- The family of write orders is finite for each `N`. -/
theorem writeFamily_finite (N : ℕ) : (writeFamily N).Finite :=
  Set.finite_range _

/-- Each input in the family is writer-first and has exactly `N` versions. -/
theorem writeFamily_spec {N : ℕ} {l : List (Arrival Unit ℕ)} (hl : l ∈ writeFamily N) :
    Admissible.writerFirst l ∧ numVersions l = N := by
  obtain ⟨π, rfl⟩ := hl
  refine ⟨Admissible.writerFirst_of_extReads_eq_nil
    (noLateWriter_writes (OneKey.nodup_order π)).differentiated ?_, ?_⟩
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨intConsistent_writeTxn v, rfl⟩
  · simp [numVersions_writes, OneKey.order]

/-- The order in the state distinguishes all permutations of the values below `N`. -/
theorem run_writes_order_injective (N : ℕ) :
    Function.Injective fun π : Equiv.Perm (Fin N) => (checker ℕ).run (writes (OneKey.order π)) := by
  intro π ρ h
  by_contra hne
  obtain ⟨v, v', h₁, h₂⟩ := OneKey.exists_ltOf_of_ne hne
  exact h₂ ((ltOf_iff_of_run_writes_eq (OneKey.nodup_order π) (OneKey.nodup_order ρ) h _ _).mp h₁)

/-- The family contains exactly `N!` different inputs. -/
theorem ncard_writeFamily (N : ℕ) : (writeFamily N).ncard = N ! := by
  unfold writeFamily
  rw [Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact fun _ _ h => run_writes_order_injective N (congrArg (checker ℕ).run h)

/-- The CC checker reaches exactly `N!` states on the family of write orders. -/
theorem ncard_run_writeFamily (N : ℕ) : ((checker ℕ).run '' writeFamily N).ncard = N ! := by
  rw [writeFamily, ← Set.range_comp', Set.ncard_range_of_injective (run_writes_order_injective N),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Each checker correct for CC on the full set `Admissible.noLateWriter` reaches at least
`N!` states on the family. The family is finite, so each checker has finite image there. -/
theorem factorial_le_ncard_of_monitors (N : ℕ) {C' : OnlineChecker Unit ℕ}
    (hm : C'.Monitors .cc Admissible.noLateWriter) :
    N ! ≤ (C'.run '' writeFamily N).ncard := by
  rw [← ncard_run_writeFamily N]
  exact ncard_le hm (fun _ hl => (writeFamily_spec hl).1.noLateWriter)
    ((writeFamily_finite N).image _)

/-- All orders of the same values in the family admit the same writer-first continuations. -/
theorem sameFutures_writeFamily {N : ℕ} {l₁ l₂ : List (Arrival Unit ℕ)}
    (h₁ : l₁ ∈ writeFamily N) (h₂ : l₂ ∈ writeFamily N) :
    SameFutures Admissible.writerFirst l₁ l₂ := by
  apply sameFutures_writerFirst_of_lastWrite (writeFamily_spec h₁).1 (writeFamily_spec h₂).1
  obtain ⟨π, rfl⟩ := h₁
  obtain ⟨ρ, rfl⟩ := h₂
  intro k v
  simp [writes, OneKey.mem_order]

/-- Each checker correct for CC on `Admissible.writerFirst` reaches at least `N!` states on
this finite family. The bridge `exactRel_writerFirst` applies because the family lies in one
`SameFutures` class. It uses exactness on the larger set `Admissible.noLateWriter`. -/
theorem factorial_le_ncard_of_monitors_writerFirst (N : ℕ) {C' : OnlineChecker Unit ℕ}
    (hm : C'.Monitors .cc Admissible.writerFirst) :
    N ! ≤ (C'.run '' writeFamily N).ncard := by
  let π := Equiv.refl (Fin N)
  have h₀ : writes (OneKey.order π) ∈ writeFamily N := ⟨π, rfl⟩
  rw [← ncard_run_writeFamily N]
  exact exactRel_writerFirst.ncard_le hm
    (fun _ hl => ⟨(writeFamily_spec hl).1, sameFutures_writeFamily h₀ hl⟩)
    ((writeFamily_finite N).image _)

/-- For each `N`, some finite set of inputs without a late writer gives at least `N!` states
of the CC checker. Each input has exactly `N` versions. The witness is `writeFamily N`. -/
theorem factorial_le_ncard (N : ℕ) :
    ∃ Q : Set (List (Arrival Unit ℕ)), Q.Finite ∧
      (∀ l ∈ Q, Admissible.noLateWriter l ∧ numVersions l = N) ∧
        N ! ≤ ((checker ℕ).run '' Q).ncard :=
  ⟨writeFamily N, writeFamily_finite N,
    fun _ hl => ⟨(writeFamily_spec hl).1.noLateWriter, (writeFamily_spec hl).2⟩,
    (ncard_run_writeFamily N).ge⟩

/-! ### No exact checker on writer-first inputs -/

/-- For each level from RA through SER, a common writer-first continuation separates
`writes [1]` and `writes [1, 2]`. Session 0 reads value 1. -/
theorem distinguishable_writes {I : Level} (hI : .ra ≤ I) :
    Distinguishable I Admissible.writerFirst (writes [1]) (writes [1, 2]) := by
  refine ⟨[⟨0, readTxn 1⟩], by decide +kernel, by decide +kernel, fun h => ?_⟩
  exact (by decide +kernel : ¬ ofTrace (writes [1, 2] ++ [⟨0, readTxn 1⟩]) ⊨ .ra)
    ((h.mp (Sat.mono (Level.le_ser I) (by decide +kernel))).mono hI)

/--
Let `I` be any level from RA through SER. Let `A` contain all writer-first inputs and consist
only of prefix-resolved inputs. Let `P` contain `[]`, `writes [1]` and `writes [1, 2]`.
No checker that monitors `I` on `A` is exact on `P` for this admissible set.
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

/-- The writer-first input `causal` satisfies RA and violates CC. The checker rejects it. -/
theorem causal_sat_ra_not_cc : Admissible.writerFirst causal ∧ ofTrace causal ⊨ .ra ∧
    ¬ ofTrace causal ⊨ .cc ∧ (checker ℕ).verdictAfter causal = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The writer-first input `lostUpdate` satisfies CC and violates SI. The checker accepts it. -/
theorem lostUpdate_sat_cc_not_si : Admissible.writerFirst lostUpdate ∧ ofTrace lostUpdate ⊨ .cc ∧
    ¬ ofTrace lostUpdate ⊨ .si ∧ (checker ℕ).verdictAfter lostUpdate = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end IsolationMonitoring.Optimal.CC.OneKey
