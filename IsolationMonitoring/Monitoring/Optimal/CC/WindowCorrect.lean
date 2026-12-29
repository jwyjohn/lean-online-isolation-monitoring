module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowPush
public import IsolationMonitoring.Monitoring.Staleness.Serial

/-!
# Correctness of the CC window checker

`Recent` specifies the contents of the window by lag in arrival order.
`Sim` relates a full graph to a window state and pairs the two violation states.
For a successful prefix and an extension in `Admissible.stale d`, `sim_step` relates
`Graph.step` and `State.step`. For `2 ≤ d`, `sim_run` relates the two checker runs on
each admissible input. For smaller bounds, arrival order gives a serial schedule.
`monitors` proves correctness for every bound.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Staleness
open Txn (writes mem_writes)

/-- The window contains precisely the versions with lag less than `d`. -/
def Recent (d : ℕ) (l : List (Arrival ℕ ℕ)) (C : Finset Cell) : Prop :=
  ∀ x i, (x, i) ∈ C ↔ i < d ∧ (versions l x.1)[i]? = some x.2

/-- The checkers have both found a violation or the window and the path marks agree with
the input and the full graph. -/
def Sim (d : ℕ) (l : List (Arrival ℕ ℕ)) : Option Graph → Option State → Prop
  | none, none => True
  | some g, some σ => Recent d l σ.cells ∧ Tracks g (σ.cells.image Prod.fst) g.le σ.paths
  | _, _ => False

variable {d i : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {C : Finset Cell}
  {T : Txn ℕ ℕ} {x : Version} {σ : State} {g : Graph}

theorem mem_slide : (x, i) ∈ slide d C T ↔ i < d ∧
    ((∃ j, (x, j) ∈ C ∧ (if T.Writes x.1 then j + 1 else j) = i) ∨
      x ∈ writes T ∧ 0 = i) := by
  rw [slide, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image, and_comm]
  refine and_congr_right fun _ => or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨⟨y, j⟩, hy, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨j, hy, rfl⟩
  · rintro ⟨j, hy, rfl⟩
    exact ⟨(x, j), hy, rfl⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem slide_subset :
    (slide d C T).image Prod.fst ⊆ C.image Prod.fst ∪ writes T := by
  intro x hx
  obtain ⟨⟨x, i⟩, hi, rfl⟩ := Finset.mem_image.mp hx
  rcases (mem_slide.mp hi).2 with ⟨j, hj, _⟩ | ⟨hw, _⟩
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(x, j), hj, rfl⟩))
  · exact Finset.mem_union.mpr (Or.inr hw)

/-- Increasing the lag on written keys gives the exact window of the longer input. -/
theorem Recent.slide (h : Recent d l C) (a : Arrival ℕ ℕ) :
    Recent d (l ++ [a]) (slide d C a.txn) := by
  intro x i
  rw [mem_slide, mem_writes, versions_concat]
  refine and_congr_right fun hi => ?_
  cases he : a.txn.lastWrite x.1 with
  | none =>
    simp [h x, Txn.lastWrite_eq_none.mp he, hi]
  | some v =>
    have hw := Txn.writes_of_lastWrite he
    cases i with
    | zero => simp [hw]
    | succ i =>
      have hj : i < d := Nat.lt_trans (Nat.lt_succ_self i) hi
      simp [h x, hw, hj]

theorem Recent.mem (h : Recent d l C) :
    x ∈ C.image Prod.fst ↔ x.2 ∈ (versions l x.1).take d := by
  rw [Finset.mem_image, List.mem_iff_getElem?]
  constructor
  · rintro ⟨⟨y, i⟩, hy, rfl⟩
    obtain ⟨hi, he⟩ := (h y i).mp hy
    exact ⟨i, (List.getElem?_take_of_lt hi).trans he⟩
  · rintro ⟨i, hi⟩
    rw [List.getElem?_take] at hi
    split at hi
    next hd => exact ⟨(x, i), (h x i).mpr ⟨hd, hi⟩, rfl⟩
    · cases hi

theorem Recent.subset (h : Recent d l C) (he : checker.run l = some g) :
    C.image Prod.fst ⊆ g.vers :=
  fun x hx => (vers_run he x).mpr (mem_versions.mp (List.mem_of_mem_take (h.mem.mp hx)))

/-- Let the full run on the prefix succeed, and let the window satisfy `Recent` and `Tracks`.
If the extended input is in `Admissible.stale d`, the results of `Graph.step` and
`State.step` satisfy `Sim`. -/
theorem sim_step (hw : Admissible.stale d (l ++ [a])) (he : checker.run l = some g)
    (hc : Recent d l σ.cells) (h : Tracks g (σ.cells.image Prod.fst) g.le σ.paths) :
    Sim d (l ++ [a]) (g.step a) (σ.step d a) := by
  have hl := hc.subset he
  have hrs : ∀ x ∈ a.txn.extReads, x ∈ σ.cells.image Prod.fst :=
    fun x hx => hc.mem.mpr ((fresh_concat.mp hw.2).2 x hx)
  have hread : (a.txn.extReads.filter fun x => decide (x ∈ g.vers)) = a.txn.extReads :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hl (hrs x hx))
  have hg := inv_run (hw.1.of_prefix (List.prefix_append l [a])).noLateWriter he
  have hnew : ∀ y ∈ g.vers, y ∉ writes a.txn := by
    intro y hy hm
    obtain ⟨b, hb, hb'⟩ := (vers_run he y).mp hy
    exact (differentiated_ofTrace_concat_iff.mp hw.1.1).2 b hb _ _ hb' (mem_writes.mp hm)
  obtain ⟨hn, hy⟩ := scan_spec hg hl hrs a.sid a.txn.extReads hrs (extends_old hg) h
  simp only [Graph.step, hread, State.step]
  cases hq : infer (g.parents a.sid a.txn.extReads) g.le a.txn.extReads with
  | none =>
    rw [hn hq]
    exact True.intro
  | some q =>
    obtain ⟨D, hd, hd', hr⟩ := hy q hq
    rw [hd]
    have hg' : Live (l ++ [a])
        (g.push a.sid (g.parents a.sid a.txn.extReads) (writes a.txn) q) := by
      refine ⟨hw.1.noLateWriter, ?_⟩
      rw [run_concat_of_some he, Graph.step]
      simp only [hread, hq, Option.map_some]
      rfl
    exact ⟨hc.slide a, hd'.push hg hr hrs hnew slide_subset hg'.inv hg'.acyclic⟩

/-- For a bound of at least two, the window state simulates the full CC graph on all
admissible inputs. -/
theorem sim_run (hd : 2 ≤ d) (hw : Admissible.stale d l) :
    Sim d l (checker.run l) ((windowChecker d).run l) := by
  induction l using List.reverseRecOn with
  | nil =>
    change Recent d [] ∅ ∧ Tracks Graph.empty (Finset.image Prod.fst (∅ : Finset Cell))
      Graph.empty.le ∅
    exact ⟨by simp [Recent], by simp [Tracks]⟩
  | append_singleton l a ih =>
    have h := ih (hw.of_prefix (List.prefix_append _ _))
    rw [OnlineChecker.run_concat, OnlineChecker.run_concat]
    cases he : checker.run l <;> cases hs : (windowChecker d).run l <;>
      rw [he, hs] at h
    · simp [windowChecker, checker, Sim]
    · exact False.elim h
    · exact False.elim h
    · have hn : ¬ d ≤ 1 := by omega
      simpa only [windowChecker, checker, ite_eq_right hn, Option.bind_some] using
        sim_step hw he h.1 h.2

/-- At staleness at most one all runs have the initial state. -/
theorem run_small (hd : d ≤ 1) (l : List (Arrival ℕ ℕ)) :
    (windowChecker d).run l = some State.empty := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat, ih]
    simp [windowChecker, hd]

/-- The window checker monitors CC on `Admissible.stale d`.
These writer-first inputs satisfy `Fresh d` and can have blind overwrites and any number of keys. -/
theorem monitors (d : ℕ) : (windowChecker d).Monitors .cc (Admissible.stale d) := by
  intro l hw
  by_cases hd : d ≤ 1
  · rw [OnlineChecker.verdictAfter, run_small hd]
    exact ⟨fun _ => sat_of_fresh_one .cc hw.1.1 (hw.2.mono hd), fun _ => rfl⟩
  have h := sim_run (by omega) hw
  rw [← monitors_writerFirst l hw.1, OnlineChecker.verdictAfter, OnlineChecker.verdictAfter]
  cases he : checker.run l <;> cases hs : (windowChecker d).run l <;>
    rw [he, hs] at h
  · exact Iff.rfl
  · exact False.elim h
  · exact False.elim h
  · exact Iff.rfl

end IsolationMonitoring.Optimal.CC.Window
