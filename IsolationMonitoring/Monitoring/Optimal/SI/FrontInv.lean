module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontChecker

/-!
# The tests of the front checker for Snapshot Isolation

`Inv` relates the windows and the minimum lags to the SI graph.
Assume `Inv d l σ` and an extension without a blind overwrite that satisfies `Fresh d`.
Each target is a child in the window. The test for a fork uses the written keys.
The test for a cycle uses paths from these children.

* `Inv.accept` proves the two tests.
* With `Latest l a`, `Inv.incoming` and `Inv.inherited` test paths to the new node
  and to old groups.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Relation
open Incremental (newId)

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l : List (Arrival κ ν)} {a : Arrival κ ν} {σ : Core κ ν}
  {k : κ} {d i : ℕ} {w : TxnId} {r : Role κ}

/-- The writers form chains. The graph is acyclic. Each window contains the last `d` versions.
The minimum lag answers path queries from writers with a parent in the window to valid roles. -/
structure Inv (d : ℕ) (l : List (Arrival κ ν)) (σ : Core κ ν) : Prop where
  /-- Each child is the next writer. -/
  chains : Chains l
  /-- The SI graph has no cycle. -/
  acyclic : Acyclic (graph l)
  /-- The window contains the newest versions in order. -/
  window : ∀ k, σ.window k = (versions l k).take d
  /-- For a writer with a parent in the window, the comparison tests for a path. -/
  covers : ∀ {k i w r}, Writer l k i w → i + 1 < ((versions l k).take d).length →
    r.valid d = true →
      (σ.covers r k i = true ↔
        _root_.IsolationMonitoring.Reach (graph l) w (Group l r))

/-- With `Fresh d` on the extension, the writer of each external read has lag below `d`. -/
theorem Reads.lag (h : Reads l a k w) (hf : Fresh d (l ++ [a])) :
    ∃ i, i < d ∧ Writer l k i w := by
  obtain ⟨v, he, hw⟩ := h
  have hm : v ∈ (versions l k).take d := (fresh_concat.mp hf).2 (k, v) he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  obtain ⟨hd, hv⟩ := get_version hi
  exact ⟨i, hd, v, hv, hw⟩

/-- The child list contains lag `i` exactly when the read list contains lag `i + 1`
on the same key. -/
theorem mem_children : (k, i) ∈ σ.children d a ↔ (k, i + 1) ∈ σ.reads d a := by
  rw [Core.children, List.mem_filterMap]
  constructor
  · rintro ⟨⟨u, _ | j⟩, he, hg⟩
    · contradiction
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
      exact he
  · exact fun he => ⟨(k, i + 1), he, rfl⟩

namespace Inv

variable (h : Inv d l σ)
include h

/-- Under `Inv`, the read list gives exactly the reads from writers at lags below `d`. -/
theorem mem_reads : (k, i) ∈ σ.reads d a ↔ i < d ∧ ∃ w, Writer l k i w ∧ Reads l a k w := by
  simp only [Core.reads, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨u, v⟩, j⟩, ⟨hp, hv⟩, rfl, rfl⟩
    rw [List.mem_product, List.mem_range] at hp
    obtain ⟨he, hj⟩ := hp
    change (σ.window u)[j]? = some v at hv
    rw [h.window, List.getElem?_take_of_lt hj] at hv
    have hm := mem_versions.mp (List.mem_of_getElem? hv)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (writer?_ofTrace_isSome_iff.mpr hm)
    exact ⟨hj, w, ⟨v, hv, hw⟩, v, he, hw⟩
  · rintro ⟨hi, w, ⟨v, hv, hw⟩, b, hb, ht⟩
    obtain rfl := Option.some.inj ((lastWrite_of_writer? hw).symm.trans (lastWrite_of_writer? ht))
    refine ⟨((k, v), i), ⟨List.mem_product.mpr ⟨hb, List.mem_range.mpr hi⟩, ?_⟩, rfl, rfl⟩
    change (σ.window k)[i]? = some v
    rwa [h.window, List.getElem?_take_of_lt hi]

/-- Under `Inv d l σ`, each entry in `children` gives a target writer
whose parent is in the window. -/
theorem child (hc : (k, i) ∈ σ.children d a) :
    i + 1 < ((versions l k).take d).length ∧ ∃ t, Writer l k i t ∧ Target l a t := by
  obtain ⟨hi, w, hw, hr⟩ := h.mem_reads.mp (mem_children.mp hc)
  obtain ⟨t, ht⟩ := hw.newer (Nat.le_succ i)
  refine ⟨?_, t, ht, k, w, hr, (h.chains hw).mpr ⟨i, rfl, ht⟩⟩
  obtain ⟨_, hv, _⟩ := hw
  rw [List.length_take]
  exact lt_min hi (List.getElem?_eq_some_iff.mp hv).1

variable (hf : Fresh d (l ++ [a]))
include hf

/-- Assume `Inv d l σ` and `Fresh d (l ++ [a])`. Let the test agree with `Q` on writers
with a parent in the window. The search succeeds exactly when some target satisfies `Q`. -/
theorem child_any {f : κ → ℕ → Bool} {Q : TxnId → Prop}
    (he : ∀ {u j t}, Writer l u j t → j + 1 < ((versions l u).take d).length →
      (f u j = true ↔ Q t)) :
    (σ.children d a).any (fun p => f p.1 p.2) = true ↔ ∃ t, Target l a t ∧ Q t := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨u, j⟩, hc, hj⟩
    obtain ⟨hd, t, ht, hq⟩ := h.child hc
    exact ⟨t, hq, (he ht hd).mp hj⟩
  · rintro ⟨t, ⟨u, w, hr, hc⟩, hq⟩
    obtain ⟨i, hi, hw⟩ := hr.lag hf
    obtain ⟨j, rfl, ht⟩ := (h.chains hw).mp hc
    have hm := mem_children.mpr (h.mem_reads.mpr ⟨hi, w, hw, hr⟩)
    exact ⟨(u, j), hm, (he ht (h.child hm).1).mpr hq⟩

/-- Under `Inv`, with no blind overwrite and freshness on the extension, the fork test
returns false exactly when the arrival satisfies `Latest`. -/
theorem fork (ha : Admissible.noBlindOverwrite (l ++ [a])) :
    ¬ σ.fork d a = true ↔ Latest l a := by
  rw [Core.fork, List.any_eq_true]
  constructor
  · intro hn
    apply latest_of_reads ha
    intro u t hu hr
    obtain ⟨i, hi, hw⟩ := hr.lag hf
    cases i with
    | zero => exact hw
    | succ j =>
      exact False.elim (hn ⟨(u, j), mem_children.mpr (h.mem_reads.mpr ⟨hi, t, hw, hr⟩),
        decide_eq_true hu⟩)
  · rintro hl ⟨⟨u, j⟩, hc, hu⟩
    obtain ⟨_, t, ht, hr⟩ := h.mem_reads.mp (mem_children.mp hc)
    obtain ⟨x, hx⟩ := ht.newer (Nat.le_succ j)
    have hc' := (h.chains (t := x) ht).mpr ⟨j, rfl, hx⟩
    obtain ⟨i, he, _⟩ := (h.chains ((hl (of_decide_eq_true hu)).mp hr)).mp hc'
    omega

/-- Assume `Inv` and freshness on the extension. For a writer with a parent in the
window, the direct test detects a path to a predecessor of the arrival. -/
theorem direct (hw : Writer l k i w) (hi : i + 1 < ((versions l k).take d).length) :
    σ.direct d a k i = true ↔
      _root_.IsolationMonitoring.Reach (graph l) w (Pred l a) := by
  unfold Pred
  rw [Core.direct, Bool.or_eq_true, h.covers hw hi (r := .last _) rfl, List.any_eq_true,
    _root_.IsolationMonitoring.Reach.or]
  apply or_congr_right
  constructor
  · rintro ⟨⟨u, j⟩, hj, he⟩
    obtain ⟨hd, t, ht, hr⟩ := h.mem_reads.mp hj
    obtain ⟨x, p, hx⟩ := (h.covers hw hi (r := .version u j) (decide_eq_true hd)).mp he
    obtain rfl := ht.unique hx
    exact ⟨t, p, u, hr⟩
  · rintro ⟨t, p, u, hr⟩
    obtain ⟨j, hd, ht⟩ := hr.lag hf
    exact ⟨(u, j), h.mem_reads.mpr ⟨hd, t, ht, hr⟩,
      (h.covers hw hi (r := .version u j) (decide_eq_true hd)).mpr ⟨t, p, ht⟩⟩

/-- Assume `Inv` and an extension with no blind overwrite and staleness at most `d`.
The checker accepts exactly when the new history satisfies SI. -/
theorem accept (ha : Admissible.noBlindOverwrite (l ++ [a])) :
    ¬ (σ.fork d a || σ.cycle d a) = true ↔ ofTrace (l ++ [a]) ⊨ .si := by
  have hc : σ.cycle d a = true ↔
      ∃ t, Target l a t ∧ _root_.IsolationMonitoring.Reach (graph l) t (Pred l a) :=
    h.child_any hf (f := σ.direct d a) (fun hw hi => h.direct hf hw hi)
  rw [sat_concat ha h.chains h.acyclic, Bool.or_eq_true, not_or, h.fork hf ha, hc]

variable (ha : Admissible.noBlindOverwrite (l ++ [a])) (hl : Latest l a)
include ha hl

/-- Assume `Inv d l σ` and `Latest l a`. The extension has no blind overwrite and
satisfies `Fresh d`. Let the writer have its parent in the window.
The incoming test returns true exactly when this writer reaches the arrival. -/
theorem incoming (hw : Writer l k i w) (hi : i + 1 < ((versions l k).take d).length) :
    σ.incoming d a k i = true ↔ ReflTransGen (graph (l ++ [a])) w (newId l a) := by
  have hn : w ≠ newId l a := ne_nextId_of_mem hw.mem
  rw [Core.incoming, Bool.or_eq_true, List.any_eq_true, h.direct hf hw hi,
    graph_concat ha hl, (new_node l a).reach_new, or_iff_right hn]
  apply or_congr_right
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨x, p, hx⟩ := (h.covers hw hi (r := .readers u) rfl).mp he
    exact ⟨x, p, u, hu, hx⟩
  · rintro ⟨x, p, u, hu, hx⟩
    exact ⟨u, hu, (h.covers hw hi (r := .readers u) rfl).mpr ⟨x, p, hx⟩⟩

/-- Assume `Inv d l σ` and `Latest l a`. The extension has no blind overwrite and
satisfies `Fresh d`. Let the writer have its parent in the window.
For a valid role, the inherited test detects paths to the old group in the extended graph. -/
theorem inherited (hw : Writer l k i w) (hi : i + 1 < ((versions l k).take d).length)
    (hr : r.valid d = true) :
    σ.inherited d a k i r = true ↔
      _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w (Group l r) := by
  have hreach :
      _root_.IsolationMonitoring.Reach (extend (graph l) (Pred l a) (Target l a)
          (Other l a) (newId l a)) w (Group l r) ↔
        _root_.IsolationMonitoring.Reach (graph l) w (Group l r) ∨
          (_root_.IsolationMonitoring.Reach (graph l) w (Pred l a) ∧
            ∃ t, Target l a t ∧
              _root_.IsolationMonitoring.Reach (graph l) t (Group l r)) := by
    exact (new_node l a).reach_old (Q := Group l r) (fun hg => nextId_notMem _ _ hg.mem)
  rw [Core.inherited, Bool.or_eq_true, Bool.and_eq_true, h.covers hw hi hr, h.direct hf hw hi,
    graph_concat ha hl, hreach]
  exact or_congr Iff.rfl (and_congr Iff.rfl (h.child_any hf (f := σ.covers r)
    (fun ht hj => h.covers ht hj hr)))

end Inv

end IsolationMonitoring.SI.Front
