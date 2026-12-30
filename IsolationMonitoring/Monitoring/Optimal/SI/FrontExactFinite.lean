module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactWindow

/-!
# Two values can prevent a test of the reader groups

On each key, `finiteReadOrder` uses both values of `Fin 2`. Differentiation excludes
all further writes. The order of the last two reads affects the reader groups.
Without writes, the windows and the session and version lags determine all later verdicts.

The theorem `finite_pair` gives two inputs with the same admissible continuations.
They reach different states, and no such continuation gives different SI verdicts.
Thus `not_exactRel_fin_two` excludes relative exactness for this checker at `d = 2`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Admissible OnlineChecker

section

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l r w : List (Arrival κ ν)} {a : Arrival κ ν} {d : ℕ}

/-- When every window contains every value, an admissible continuation consists of
internally consistent transactions without writes. -/
private theorem full_windows (hl : updateStale d l)
    (hall : ∀ k v, v ∈ (versions l k).take d) (w : List (Arrival κ ν)) :
    updateStale d (l ++ w) ↔ ∀ a ∈ w, a.txn.writeKeys = [] ∧ a.txn.IntConsistent := by
  induction w generalizing l with
  | nil => simp [hl]
  | cons a w ih =>
    rw [List.append_cons, List.forall_mem_cons]
    have keep (hn : a.txn.writeKeys = []) (k : κ) (v : ν) :
        v ∈ (versions (l ++ [a]) k).take d := by
      have hk := List.eq_nil_iff_forall_not_mem.mp hn k
      simpa only [versions_concat, Txn.lastWrite_eq_none.mpr hk, Option.toList_none,
        List.nil_append] using hall k v
    constructor
    · intro h
      have ha := h.of_prefix (List.prefix_append (l ++ [a]) w)
      have hn : a.txn.writeKeys = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
        obtain ⟨b, hb, he⟩ := mem_versions.mp (List.mem_of_mem_take (hall k v))
        exact (differentiated_ofTrace_concat_iff.mp ha.1.writerFirst.1).2 b hb k v he hv
      exact ⟨⟨hn, (intConsistent_ofTrace_concat_iff.mp ha.1.writerFirst.2.1).2⟩,
        (ih ha (keep hn)).mp h⟩
    · rintro ⟨⟨hn, hc⟩, hw⟩
      have hf : Fresh d (l ++ [a]) := fresh_concat.mpr ⟨hl.2, fun p _ => hall p.1 p.2⟩
      have hd := differentiated_concat_of_not_writes (a := a) hl.1.writerFirst.1
        (List.eq_nil_iff_forall_not_mem.mp hn)
      have ht := hf.writerFirst hd (intConsistent_ofTrace_concat_iff.mpr
        ⟨hl.1.writerFirst.2.1, hc⟩)
      have ha : updateStale d (l ++ [a]) :=
        ⟨noBlindOverwrite_concat_iff.mpr ⟨hl.1, ht, by simp [hn]⟩, hf⟩
      exact (ih ha (keep hn)).mpr hw

/-- Keep the windows and the lags for sessions and versions. -/
private def project (σ : Core κ ν) : Core κ ν :=
  { σ with lags := Core.table σ.lags.keys fun (r, k) =>
      match r with
      | .readers _ => none
      | _ => σ.front r k }

omit [DecidableEq ν] in
private theorem project_front (σ : Core κ ν) (r : Role κ) (k : κ) :
    (project σ).front r k = match r with
      | .readers _ => none
      | _ => σ.front r k := by
  simp only [project, Core.front, Core.lookup_table]
  split
  · rfl
  · rename_i h
    rw [Finmap.mem_keys] at h
    cases r <;> simp [Finmap.lookup_eq_none.mpr h]

private theorem project_direct (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) :
    (project σ).direct d a = σ.direct d a := by
  have hr : (project σ).reads d a = σ.reads d a := rfl
  funext k i
  simp only [Core.direct, hr, Core.covers, project_front]

private theorem project_update (σ : Core κ ν) (hn : a.txn.writeKeys = []) :
    project (σ.update d a) = project ((project σ).update d a) := by
  have hk (k : κ) : ¬ a.txn.Writes k := List.eq_nil_iff_forall_not_mem.mp hn k
  have hc : (project σ).children d a = σ.children d a := rfl
  have incoming (τ : Core κ ν) : τ.incoming d a = τ.direct d a := by
    funext k i
    simp [Core.incoming, hn]
  have hw : (project σ).nextWindow d a = σ.nextWindow d a := rfl
  apply Core.ext
  · change (σ.update d a).window = ((project σ).update d a).window
    funext k
    rw [Core.window_update, Core.window_update, hw]
  funext r k
  rw [project_front, project_front]
  cases r with
  | readers => rfl
  | last | version =>
    simp only [Core.front_update, Core.nextFront, hw, Core.path, hk, ite_false,
      Core.fromOld, incoming, Core.inherited, project_direct, hc, Core.covers, project_front]

/-- If the arrival writes no key, the session and version lags and the windows
determine both the verdict and the next values of these entries. -/
private theorem project_step (o : Option (Core κ ν)) (hn : a.txn.writeKeys = []) :
    ((checker κ ν d).step o a : Option (Core κ ν)).map project =
    ((checker κ ν d).step (o.map project) a : Option (Core κ ν)).map project := by
  cases o with
  | none => rfl
  | some σ =>
    have hf : (project σ).fork d a = σ.fork d a := rfl
    have hc : (project σ).children d a = σ.children d a := rfl
    have he : (project σ).cycle d a = σ.cycle d a := by
      rw [Core.cycle, Core.cycle, hc, project_direct]
    change (σ.step d a).map project = ((project σ).step d a).map project
    rw [Core.step, Core.step, hf, he]
    split
    · rfl
    · exact congrArg some (project_update σ hn)

private theorem project_run
    (h : ((checker κ ν d).run l : Option (Core κ ν)).map project =
      ((checker κ ν d).run r : Option (Core κ ν)).map project)
    (hw : ∀ a ∈ w, a.txn.writeKeys = []) :
    ((checker κ ν d).run (l ++ w) : Option (Core κ ν)).map project =
      ((checker κ ν d).run (r ++ w) : Option (Core κ ν)).map project := by
  induction w generalizing l r with
  | nil => simpa using h
  | cons a w ih =>
    rw [List.forall_mem_cons] at hw
    conv_lhs => rw [List.append_cons]
    conv_rhs => rw [List.append_cons]
    refine ih ?_ hw.2
    rw [run_concat, run_concat]
    refine (project_step (d := d) ((checker κ ν d).run l) hw.1).trans ?_
    refine Eq.trans ?_ (project_step (d := d) ((checker κ ν d).run r) hw.1).symm
    exact congrArg (fun o => ((checker κ ν d).step o a : Option (Core κ ν)).map project) h

end

/-- Each key has versions 0 and 1. Session 2 reads version 1 of key `i`, then of key `j`. -/
def finiteReadOrder (i j : Fin 2) : List (Arrival (Fin 2) (Fin 2)) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩,
    ⟨0, ⟨[.read 0 0, .write 0 1]⟩⟩, ⟨1, ⟨[.read 1 0, .write 1 1]⟩⟩,
    OnlineChecker.Probe.readProbe 2 i 1, OnlineChecker.Probe.readProbe 2 j 1]

/-- The two orders give admissible inputs with the same admissible continuations.
Their states differ. No admissible continuation separates them at SI. -/
theorem finite_pair :
    let l := finiteReadOrder 0 1
    let r := finiteReadOrder 1 0
    let C := checker (Fin 2) (Fin 2) 2
    updateStale 2 l ∧ updateStale 2 r ∧ SameFutures (updateStale 2) l r ∧
      C.run l ≠ C.run r ∧ ¬ Distinguishable .si (updateStale 2) l r := by
  let l := finiteReadOrder 0 1
  let r := finiteReadOrder 1 0
  let C := checker (Fin 2) (Fin 2) 2
  have hl : updateStale 2 l := by decide +kernel
  have hr : updateStale 2 r := by decide +kernel
  have allL : ∀ k v, v ∈ (versions l k).take 2 := by decide +kernel
  have allR : ∀ k v, v ∈ (versions r k).take 2 := by decide +kernel
  have same : SameFutures (updateStale 2) l r :=
    fun w => (full_windows hl allL w).trans (full_windows hr allR w).symm
  refine ⟨hl, hr, same, by decide +kernel, ?_⟩
  have he : (C.run l : Option (Core (Fin 2) (Fin 2))).map project =
      (C.run r : Option (Core (Fin 2) (Fin 2))).map project := by decide +kernel
  rintro ⟨w, hw, hw', hne⟩
  have eq := project_run he (w := w) fun a ha => ((full_windows hl allL w).mp hw a ha).1
  have hv : C.verdictAfter (l ++ w) = C.verdictAfter (r ++ w) := by
    have keep (o : Option (Core (Fin 2) (Fin 2))) : (o.map project).isSome = o.isSome :=
      Option.isSome_map
    exact (keep (C.run (l ++ w))).symm.trans
      ((congrArg Option.isSome eq).trans (keep (C.run (r ++ w))))
  apply hne
  rw [← monitors_updateStale 2 _ hw, ← monitors_updateStale 2 _ hw']
  exact iff_of_eq (congrArg (· = true) hv)

/-- For two keys, two values and `d = 2`, the front checker fails relative exactness. -/
theorem not_exactRel_fin_two :
    ¬ (checker (Fin 2) (Fin 2) 2).ExactRel .si (updateStale 2) (updateStale 2) := by
  obtain ⟨hl, hr, hs, he, hn⟩ := finite_pair
  exact fun h => hn (h _ _ hl hr hs he)

end IsolationMonitoring.SI.Front
