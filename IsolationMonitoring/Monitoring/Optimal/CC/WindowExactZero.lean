module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSingle

/-!
# The extra bit for one key, one value and one session

The checker `omitChecker` skips the initial arrivals with all names zero.
It then runs the full CC graph checker twice on the remaining suffix.
One run starts empty. The other assumes an initial write of value 0 to key 0
in session 0. A write of this version in the suffix excludes the initial write.
Until then the checker can give the verdict of the second run.

On `All.Within d 1 1 1`, the checker stays in its initial state. At depth at least
two the query checker reaches different states on the empty input and the write.
Thus the extra bit of `usesBits_query_all` is necessary in this case.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys OnlineChecker Staleness

namespace Omit

/-- Session 0 writes `(0,0)` once. -/
def seed := [writeAt 0 (0, 0)]

private def full := Graph.empty.push 0 ∅ {(0, 0)} Graph.empty.le

private theorem seed_run : checker.run seed = some full := by
  change Graph.empty.step (writeAt 0 (0, 0)) = some full
  decide +kernel

private theorem empty_step {a : Arrival ℕ ℕ} (hs : a.sid = 0)
    (hw : a.txn.writes ⊆ {(0, 0)}) :
    Graph.empty.step a = some Graph.empty ∨ Graph.empty.step a = some full := by
  have he : a.txn.extReads.filter (fun x => decide (x ∈ Graph.empty.vers)) = [] := by
    simp [Graph.empty]
  rw [Graph.step, he, hs]
  by_cases h : (0, 0) ∈ a.txn.writes
  · have eq := Finset.Subset.antisymm hw (Finset.singleton_subset_iff.mpr h)
    rw [eq]
    exact .inr (by decide +kernel)
  have eq : a.txn.writes = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x m =>
    h ((Finset.mem_singleton.mp (hw m)) ▸ m)
  rw [eq]
  exact .inl (by decide +kernel)

private theorem full_step {a : Arrival ℕ ℕ} (hs : a.sid = 0) (hw : a.txn.writes = ∅) :
    full.step a = some full := by
  let rs := a.txn.extReads.filter fun x => decide (x ∈ full.vers)
  have hr (x) (hx : x ∈ rs) : x = (0, 0) := by
    have hm := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [show full.vers = {(0, 0)} by decide +kernel] at hm
    exact Finset.mem_singleton.mp hm
  have hp : full.parents 0 rs = {(0, 0)} := by
    rw [Graph.parents, show full.sess 0 = {(0, 0)} by decide +kernel]
    refine Finset.union_eq_left.mpr ?_
    intro y hy
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
    rwa [hr x (List.mem_toFinset.mp hx), show full.past (0, 0) = {(0, 0)} by decide +kernel] at hy
  have hi (xs : List Version) (hx : ∀ x ∈ xs, x = (0, 0)) :
      infer {(0, 0)} full.le xs = some full.le := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain rfl := hx x List.mem_cons_self
      rw [infer, show conflict full.le {(0, 0)} (0, 0) = false by decide +kernel,
        show extend full.le {(0, 0)} (0, 0) = full.le by decide +kernel]
      exact ih fun _ h => hx _ (List.mem_cons_of_mem _ h)
  change (infer (full.parents a.sid rs) full.le rs).map
    (full.push a.sid (full.parents a.sid rs) a.txn.writes) = _
  rw [hs, hw, hp, hi rs hr]
  decide +kernel

private theorem small {p : List (Arrival ℕ ℕ)} (hw : Admissible.writerFirst p)
    (hn : NamesBelow 1 1 1 p) :
    checker.run p = some Graph.empty ∨ checker.run p = some full := by
  induction p using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton p a ih =>
    have ha : a ∈ p ++ [a] := List.mem_append_right _ List.mem_cons_self
    have hs : a.sid = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hn a ha).1)
    have hm : a.txn.writes ⊆ {(0, 0)} := by
      rintro ⟨k, v⟩ h
      obtain ⟨hk, hv⟩ := hn.of_lastWrite ha (Txn.mem_writes.mp h)
      exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
    rcases ih (hw.of_prefix (List.prefix_append _ _)) (namesBelow_concat.mp hn).1 with h | h
    · rw [run_concat_of_some h]
      exact empty_step hs hm
    rw [run_concat_of_some h]
    right
    apply full_step hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he := Finset.mem_singleton.mp (hm hx)
    have hmem : x ∈ full.vers := he.symm ▸ (by decide +kernel : (0, 0) ∈ full.vers)
    obtain ⟨b, hb, hv⟩ := (vers_run h x).mp hmem
    exact (differentiated_ofTrace_concat_iff.mp hw.1).2 b hb _ _ hv (Txn.mem_writes.mp hx)

/-- Run the full checker on the suffix. Also run it with the initial write if the
suffix does not write `(0,0)`. Otherwise both entries give the ordinary run. -/
def states (w : List (Arrival ℕ ℕ)) : checker.State × checker.State :=
  (checker.run w, if 0 ∈ versions w 0 then checker.run w else checker.run (seed ++ w))

/-- Advance both runs. A last write of `(0,0)` makes the second run take
the state of the first. -/
def advance (s : checker.State × checker.State) (a : Arrival ℕ ℕ) :
    checker.State × checker.State :=
  let t := checker.step s.1 a
  (t, if (0, 0) ∈ a.txn.writes then t else checker.step s.2 a)

private theorem advance_eq (w : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) :
    advance (states w) a = states (w ++ [a]) := by
  have he : 0 ∈ versions (w ++ [a]) 0 ↔ (0, 0) ∈ a.txn.writes ∨ 0 ∈ versions w 0 := by
    simp [versions_concat, Txn.mem_writes]
  simp only [states, advance, he, ← List.append_assoc, run_concat]
  by_cases h : 0 ∈ versions w 0 <;> by_cases t : (0, 0) ∈ a.txn.writes <;> simp [h, t]

private theorem prepend {w : List (Arrival ℕ ℕ)} (hw : Admissible.writerFirst w)
    (hn : 0 ∉ versions w 0) : Admissible.writerFirst (seed ++ w) := by
  obtain ⟨ha, hb, hc⟩ := Admissible.writerFirst_iff.mp hw
  rw [Admissible.writerFirst_iff, seed, List.singleton_append, List.pairwise_cons]
  refine ⟨⟨?_, ha⟩, ?_, ?_⟩
  · intro a m k v hh he
    have h : (k, v) ∈ (writeAt 0 (0, 0)).txn.writes := Txn.mem_writes.mpr hh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp (writes_writeAt _ _ ▸ h))
    exact hn (mem_versions.mpr ⟨a, m, he⟩)
  · intro a m
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    exact hb a m
  intro p a q e x hx
  cases p with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj e
    exact absurd hx List.not_mem_nil
  | cons b p =>
    obtain ⟨c, hm, he⟩ := hc p a q (List.cons.inj e).2 x hx
    exact ⟨c, List.mem_cons_of_mem _ hm, he⟩

private theorem plain {w : List (Arrival ℕ ℕ)} (hw : Admissible.writerFirst w) :
    checker.verdict (states w).2 = checker.verdictAfter w := by
  unfold states
  by_cases hn : 0 ∈ versions w 0
  · rw [ite_eq_left hn]
    rfl
  rw [ite_eq_right hn]
  change checker.verdictAfter (seed ++ w) = _
  have hs : Admissible.writerFirst seed := by decide +kernel
  have ha := prepend hw hn
  have hp := (monitors_writerFirst _ hs).mp (verdictAfter_eq_true_iff.mpr ⟨_, seed_run⟩)
  rw [Bool.eq_iff_iff, monitors_writerFirst _ ha, monitors_writerFirst _ hw,
    sat_append_iff ha.1 hs.readsResolved hw.readsResolved, and_iff_right hp]

private theorem correct {p w : List (Arrival ℕ ℕ)}
    (ha : Admissible.writerFirst (p ++ w)) (hn : NamesBelow 1 1 1 p) :
    checker.verdict (states w).2 = checker.verdictAfter (p ++ w) := by
  have hp := ha.of_prefix (List.prefix_append _ _)
  rcases small hp hn with he | he
  · have eq : checker.run p = checker.run [] := he
    have hf := sameFutures_writerFirst_of_lastWrite hp Admissible.writerFirst_nil
      fun k v => (vers_run he (k, v)).symm.trans
        (vers_run (l := []) (g := Graph.empty) rfl (k, v))
    rw [verdictAfter_append_of_run_eq eq, List.nil_append]
    exact plain ((hf w).mp ha)
  have hx : 0 ∉ versions w 0 := by
    intro h
    obtain ⟨a, ma, ea⟩ := (vers_run he (0, 0)).mp (by decide +kernel)
    obtain ⟨b, mb, eb⟩ := mem_versions.mp h
    exact (List.pairwise_append.mp (differentiated_ofTrace_iff.mp ha.1)).2.2
      a ma b mb 0 0 ea eb
  rw [verdictAfter_append_of_run_eq (he.trans seed_run.symm), states, ite_eq_right hx]
  rfl

end Omit

open Omit

/-- Skip the initial arrivals with all names zero. Then run the full CC graph checker
on the suffix, both with and without an initial write of `(0,0)` by session 0.
Use the run with that write until the suffix writes `(0,0)`. -/
def omitChecker : OnlineChecker ℕ ℕ where
  State := Option (checker.State × checker.State)
  init := none
  step
    | none, a => if NamesBelow 1 1 1 [a] then none else some (advance (states []) a)
    | some s, a => some (advance s a)
  verdict s := checker.verdict (s.getD (states [])).2

/-- Compare the two graph states separately after the initial prefix. -/
instance : DecidableEq omitChecker.State :=
  letI eq : DecidableEq (checker.State × checker.State)
    | (x, y), (u, v) => decidable_of_iff (x = u ∧ y = v) (by simp only [Prod.mk.injEq])
  inferInstanceAs (DecidableEq (Option (checker.State × checker.State)))

private theorem split_run (l : List (Arrival ℕ ℕ)) :
    ∃ p w, l = p ++ w ∧ NamesBelow 1 1 1 p ∧
      (omitChecker.run l = none ∧ w = [] ∨ omitChecker.run l = some (states w)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, namesBelow_nil, .inl ⟨rfl, rfl⟩⟩
  | append_singleton l a ih =>
    obtain ⟨p, w, rfl, hn, ⟨hr, rfl⟩ | hr⟩ := ih
    · rw [run_concat, hr]
      by_cases h : NamesBelow 1 1 1 [a]
      · refine ⟨p ++ [a], [], by simp, namesBelow_append.mpr ⟨hn, h⟩, .inl ⟨?_, rfl⟩⟩
        simp [omitChecker, h]
      · exact ⟨p, [a], by simp, hn, .inr (by simp [omitChecker, h, advance_eq])⟩
    exact ⟨p, w ++ [a], List.append_assoc _ _ _, hn, .inr (by
      rw [run_concat, hr]
      simp [omitChecker, advance_eq])⟩

/-- The checker that skips the initial arrivals with all names zero monitors CC on
all writer-first inputs. -/
theorem monitors_omit : omitChecker.Monitors .cc Admissible.writerFirst := by
  intro l hl
  obtain ⟨p, w, rfl, hn, hr⟩ := split_run l
  rw [← monitors_writerFirst _ hl, ← Omit.correct hl hn, verdictAfter]
  rcases hr with ⟨hr, rfl⟩ | hr <;> rw [hr] <;> rfl

/-- At every depth, the checker that skips the initial arrivals with all names
zero uses zero bits on `All.Within d 1 1 1`. -/
theorem usesBits_omit (d : ℕ) : omitChecker.UsesBits (All.Within d 1 1 1) 0 := by
  have h (l) (hn : NamesBelow 1 1 1 l) : omitChecker.run l = none := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      obtain ⟨hp, ha⟩ := namesBelow_append.mp hn
      rw [run_concat, ih hp]
      simp [omitChecker, ha]
  exact ⟨fun _ => 0, fun l r hl hr _ => (h l hl.2).trans (h r hr.2).symm⟩

variable {d : ℕ} {l r : List (Arrival ℕ ℕ)}

/-- At depth at least two, equal query states on two inputs in `Admissible.stale d`
that satisfy CC imply equal ordered windows. -/
theorem sameWindow_of_run_query_eq (hd : 2 ≤ d) (hl : Admissible.stale d l)
    (hr : Admissible.stale d r) (sl : ofTrace l ⊨ .cc) (sr : ofTrace r ⊨ .cc)
    (he : (queryChecker d).run l = (queryChecker d).run r) : SameWindow d l r := by
  obtain ⟨σ, hs⟩ : ∃ σ, (windowChecker d).run l = some σ :=
    Option.isSome_iff_exists.mp ((monitors d l hl).mpr sl)
  obtain ⟨τ, ht⟩ : ∃ τ, (windowChecker d).run r = some τ :=
    Option.isSome_iff_exists.mp ((monitors d r hr).mpr sr)
  rw [run_query hl, run_query hr, hs, ht] at he
  obtain ⟨_, _, hc, _⟩ := Observe.graph hd hl hs
  obtain ⟨_, _, he', _⟩ := Observe.graph hd hr ht
  exact (sameWindow_iff_cells hc he').mpr (congrArg Query.Ledger.cells (Option.some.inj he))

/-- At depth at least two the query checker needs exactly one bit on
`All.Within d 1 1 1`. A correct checker can use zero bits there by `usesBits_omit`. -/
theorem query_single_bit (hd : 2 ≤ d) :
    (queryChecker d).UsesBits (All.Within d 1 1 1) 1 ∧
    ¬ (queryChecker d).UsesBits (All.Within d 1 1 1) 0 := by
  constructor
  · simpa [hd] using usesBits_query_all (monitors_omit.mono (fun _ h => h.1)) (usesBits_omit d)
  rintro ⟨enc, inj⟩
  have hl : All.Within d 1 1 1 [] :=
    ⟨⟨Admissible.writerFirst_nil, fresh_nil d⟩, namesBelow_nil⟩
  have hr : All.Within d 1 1 1 seed :=
    ⟨⟨by decide +kernel, fresh_of_extReads_eq_nil (by decide)⟩, by decide⟩
  have he := inj _ _ hl hr (Fin.ext (by omega))
  have hw := sameWindow_of_run_query_eq hd hl.1 hr.1
    (sat_of_fresh_one _ hl.1.1.1 (fresh_nil _))
    (sat_of_fresh_one _ hr.1.1.1 (fresh_of_extReads_eq_nil (by decide))) he 0
  cases d with
  | zero => omega
  | succ d => simp [versions, seed, writeAt, Txn.lastWrite, Txn.bufAux] at hw

end IsolationMonitoring.Optimal.CC.Window
