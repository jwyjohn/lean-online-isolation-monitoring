module

public import IsolationMonitoring.Monitoring.Staleness.Step
public import IsolationMonitoring.Isolation.Restrict

/-!
# The checker for inputs with a staleness bound is correct

## Main statements

* `Staleness.broken_run_eq_false_iff`: for each input `l`, the flag `broken` is `false` if and only
  if `Fresh d l` holds. The flag does not show if the input is differentiated or internally
  consistent.
* `Staleness.versions_run`: if the flag `broken` is `false`, the versions in the state have exactly
  the values of the last `d` versions of each key.
* `Staleness.inv_run`: let the level be RC, RA, or CC, and let the flag `broken` be `false`. Then
  the state after a differentiated input satisfies the invariant.
* `Staleness.Inv.lastWriter_mem_kept`: if the invariant holds, the state keeps the last writer of
  each key in each session.
* `Staleness.staleChecker_monitors_fresh`: **the main theorem.** For RC, RA, and CC, the checker
  gives the exact verdict after each differentiated input with `Fresh d`.
* `Staleness.staleChecker_monitors`: the same statement for the inputs of `Admissible.stale d`.
  These inputs are also internally consistent.
* `Staleness.staleChecker_sound`: for RC, RA, and CC, and for each differentiated input, a reported
  violation is a violation. This statement does not need `Fresh d`.
* `Staleness.stale_iff_broken_eq_false`: let an input be differentiated and internally consistent.
  Then it has arrival staleness `d` if and only if the flag `broken` is `false`.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

open History Relation

variable {κ ν : Type} [DecidableEq κ]

/-! ### The versions of the state -/

section Trim

variable {d : ℕ} {seen : List κ} {L : List (Version κ ν)} {k : κ}

theorem filter_trimAux : (trimAux d seen L).filter (fun e => e.key = k) =
    (L.filter fun e => e.key = k).take (d - seen.count k) := by
  induction L generalizing seen with
  | nil => simp [trimAux]
  | cons e L ih =>
    unfold trimAux
    by_cases hk : e.key = k
    · subst hk
      split
      · rename_i hlt
        obtain ⟨n, hn⟩ : ∃ n, d - seen.count e.key = n + 1 :=
          ⟨d - seen.count e.key - 1, by omega⟩
        have hn' : d - (e.key :: seen).count e.key = n := by
          rw [List.count_cons_self]
          omega
        rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp), ih, hn, hn',
          List.take_succ_cons]
      · rename_i hlt
        have hn : d - seen.count e.key = 0 := by omega
        simp [ih, hn]
    · split
      · simp [ih, hk, List.count_cons_of_ne hk]
      · simp [ih, hk]

/-- `trim d` keeps the first `d` versions of each key. -/
theorem filter_trim : (trim d L).filter (fun e => e.key = k) =
    (L.filter fun e => e.key = k).take d := by
  rw [trim, filter_trimAux, List.count_nil, Nat.sub_zero]

theorem filter_newVersions (T : Txn κ ν) (t : TxnId) (k : κ) :
    ((newVersions T t).filter fun e => e.key = k).map Version.val = (T.lastWrite k).toList := by
  have hgen : ∀ L : List κ, L.Nodup →
      ((L.filterMap fun x => (T.lastWrite x).map fun v => (⟨x, v, t⟩ : Version κ ν)).filter
        fun e => e.key = k).map Version.val = if k ∈ L then (T.lastWrite k).toList else [] := by
    intro L hL
    induction L with
    | nil => simp
    | cons x L ih =>
      obtain ⟨hx, hL⟩ := List.nodup_cons.mp hL
      by_cases hxk : x = k
      · subst hxk
        cases hv : T.lastWrite x <;> simp [hv, ih hL, hx]
      · have hkx : k ≠ x := Ne.symm hxk
        cases hv : T.lastWrite x <;> simp [hv, ih hL, hxk, hkx]
  rw [newVersions, hgen _ (List.nodup_dedup _)]
  by_cases hk : k ∈ T.writeKeys
  · simp [hk]
  · simp [hk, Txn.lastWrite_eq_none.mpr hk]

end Trim

variable [DecidableEq ν] {I : Level} {d : ℕ} {l : List (Arrival κ ν)} {σ : State κ ν}

theorem lookup_isSome_iff {V : List (Version κ ν)} {kv : κ × ν} :
    (lookup V kv).isSome ↔ kv.2 ∈ (V.filter fun e => e.key = kv.1).map Version.val := by
  simp only [lookup, Option.isSome_map, List.find?_isSome, decide_eq_true_eq, List.mem_map,
    List.mem_filter, and_assoc]

theorem step_of_broken (h : σ.broken = true) (a : Arrival κ ν) : step I d σ a = σ := by
  simp [step, h]

/-- The flag `broken` does not go back to `false`. -/
theorem broken_of_step {a : Arrival κ ν} (h : (step I d σ a).broken = false) :
    σ.broken = false := by
  cases hb : σ.broken with
  | false => rfl
  | true => rw [step_of_broken hb, hb] at h; exact h

/-- If the flag `broken` is `false` after a step, the step found the version of each external read,
and it updated the state. -/
theorem step_eq_update {a : Arrival κ ν} (h : (step I d σ a).broken = false) :
    (∀ kv ∈ a.txn.extReads, (lookup σ.versions kv).isSome) ∧
      step I d σ a = update I d σ a.sid a.txn (a.txn.extReads.filterMap (lookup σ.versions)) := by
  have hb := broken_of_step h
  unfold step at h ⊢
  rw [hb] at h ⊢
  by_cases hall : (a.txn.extReads.all fun kv => (lookup σ.versions kv).isSome) = true
  · exact ⟨List.all_eq_true.mp hall, by simp [hall]⟩
  · simp [hall] at h

/-- If the flag `broken` is `true` after a step, the step did not change the flag `violation`. -/
theorem violation_step_of_broken {a : Arrival κ ν} (h : (step I d σ a).broken = true) :
    (step I d σ a).violation = σ.violation := by
  by_cases hb : σ.broken = true
  · rw [step_of_broken hb]
  · by_cases hall : (a.txn.extReads.all fun kv => (lookup σ.versions kv).isSome) = true
    · simp only [step, hb, hall] at h
      exact Bool.noConfusion h
    · simp [step, hb, hall]

/-- Let the flag `broken` be `false`. For each key, the values of its versions in the state are the
values of its last `d` versions in the input. The newest version is the first one. -/
theorem versions_run (h : ((staleChecker I d).run l).broken = false) (k : κ) :
    (((staleChecker I d).run l).versions.filter fun e => e.key = k).map Version.val =
      (versions l k).take d := by
  induction l using List.reverseRecOn with
  | nil => exact (List.take_nil (i := d)).symm
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat] at h ⊢
    have ih := ih (broken_of_step h)
    rw [show (staleChecker I d).step = step I d from rfl, (step_eq_update h).2]
    change ((trim d (newVersions _ _ ++ _)).filter _).map _ = _
    rw [filter_trim, List.filter_append, List.map_take, List.map_append, filter_newVersions, ih,
      versions_concat]
    cases a.txn.lastWrite k with
    | none => simp [List.take_take]
    | some v =>
      cases d with
      | zero => simp
      | succ d => simp [List.take_take]

/--
**The checker decides `Fresh d`.** After an input, the flag `broken` is `false` if and only if the
input satisfies `Fresh d`. The input and the level are arbitrary.
-/
theorem broken_run_eq_false_iff : ((staleChecker I d).run l).broken = false ↔ Fresh d l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => fresh_nil d, fun _ => rfl⟩
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat, fresh_concat, ← ih]
    change (step I d _ a).broken = false ↔ _
    constructor
    · intro h
      have hb := broken_of_step h
      refine ⟨hb, fun kv hkv => ?_⟩
      rw [← versions_run hb]
      exact lookup_isSome_iff.mp ((step_eq_update h).1 kv hkv)
    · rintro ⟨hb, h⟩
      have hall : (a.txn.extReads.all fun kv =>
          (lookup ((staleChecker I d).run l).versions kv).isSome) = true := by
        refine List.all_eq_true.mpr fun kv hkv => lookup_isSome_iff.mpr ?_
        rw [versions_run hb]
        exact h kv hkv
      unfold step
      rw [hb, hall]
      rfl

/-! ### The invariant of a run -/

theorem inv_init : Inv I (∅ : History κ ν) State.init := by
  have hrel : ∀ a b, ¬ (∅ : History κ ν).toAbs.rel a b := fun a b h =>
    notMem_empty a (mem_of_rel h).1
  have hsat : ∀ a b, ¬ (∅ : History κ ν).toAbs.saturation I a b := fun a b h =>
    notMem_empty a (mem_of_saturation h).1
  have hac : ∀ r : TxnId → TxnId → Prop, (∀ a b, ¬ r a b) → Acyclic r := fun r hr =>
    acyclic_iff.mpr fun a ha => by
      obtain ⟨b, hab, -⟩ := TransGen.head'_iff.mp ha
      exact hr a b hab
  refine ⟨fun t ht => absurd (mem_ids.mp ht) (notMem_empty t), hac _ hrel, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun e he => absurd he List.not_mem_nil
  · exact fun u => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 (notMem_empty u)⟩
  · exact fun e => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 List.not_mem_nil⟩
  · funext a b
    exact propext ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 List.not_mem_nil⟩
  · exact ⟨fun _ => hac _ hsat, fun _ => rfl⟩

/-- Let the history be differentiated, let the invariant hold, and let the state contain the version
that a read returns. Then the state and the history give the same writer. The history contains this
writer, and the writer is live. -/
theorem lookup_eq_resolve {H : History κ ν} (hd : H.Differentiated) (inv : Inv I H σ) {kv : κ × ν}
    (h : (lookup σ.versions kv).isSome) : lookup σ.versions kv = H.resolve kv ∧
      (H.writer? kv.1 kv.2).isSome ∧ ∀ x ∈ lookup σ.versions kv, x.2 ∈ σ.live := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hmem := List.mem_of_find?_eq_some he
  have hp := List.find?_some (p := fun e : Version κ ν => decide (e.key = kv.1 ∧ e.val = kv.2)) he
  obtain ⟨hk, hv⟩ := of_decide_eq_true hp
  have hw : H.writer? kv.1 kv.2 = some e.writer := by
    rw [writer?_eq_some_iff hd, ← hk, ← hv]
    exact inv.versions e hmem
  refine ⟨by rw [hx, resolve, hw]; rfl, by rw [hw]; rfl, fun y hy => ?_⟩
  rw [hx] at hy
  cases hy
  exact List.mem_append_left _ (List.mem_map_of_mem hmem)

/--
Let the level be RC, RA, or CC, let the input be differentiated, and let the flag `broken` be
`false` after the input. Then the state satisfies the invariant.
-/
theorem inv_run (hI : I ≤ .cc) (hd : (ofTrace l).Differentiated)
    (h : ((staleChecker I d).run l).broken = false) :
    Inv I (ofTrace l) ((staleChecker I d).run l) := by
  induction l using List.reverseRecOn with
  | nil => exact inv_init
  | append_singleton l a ih =>
    rw [ofTrace_concat] at hd ⊢
    rw [OnlineChecker.run_concat] at h ⊢
    have hd' : (ofTrace l).Differentiated := hd.of_le (le_add _ a)
    have inv := ih hd' (broken_of_step h)
    obtain ⟨hall, heq⟩ := step_eq_update h
    have hreads : a.txn.extReads.filterMap (lookup ((staleChecker I d).run l).versions) =
        newReads (ofTrace l) a.txn :=
      List.filterMap_congr rfl fun kv hkv => (lookup_eq_resolve hd' inv (hall kv hkv)).1
    rw [show (staleChecker I d).step = step I d from rfl, heq, hreads]
    refine inv.update hI ⟨hd, inv.resolved, fun kv hkv =>
      (lookup_eq_resolve hd' inv (hall kv hkv)).2.1⟩ fun w hw => ?_
    rw [← hreads] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨kv, hkv, hx⟩ := List.mem_filterMap.mp hx
    exact (lookup_eq_resolve hd' inv (hall kv hkv)).2.2 x hx

/--
If the invariant holds, the state keeps the last writer of each key in each session. This
transaction is an anchor of the last transaction of the session. Thus the checker does not need a
separate list for it.
-/
theorem Inv.lastWriter_mem_kept {H : History κ ν} (inv : Inv I H σ) {a : TxnId} {k : κ}
    (hw : H.toAbs.Writes a k)
    (hmax : ∀ c, c.sid = a.sid → H.toAbs.Writes c k → c.idx ≤ a.idx) : a ∈ σ.kept := by
  obtain ⟨u, hu, hau⟩ := inv.exists_last (mem_of_toAbs_writes hw)
  have hr : ReflTransGen H.toAbs.rel a u := by
    rcases hau with rfl | h
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (Or.inl h)
  have hl : u ∈ σ.live := List.mem_append_right _ (mem_prev.mp hu).1
  exact Inv.writer_mem_kept (e := ⟨u, k, a⟩)
    ((inv.anchors _).mpr ⟨hl, hw, hr, fun c hs hc _ => hmax c hs hc⟩)

/-! ### The main theorems -/

/--
**Main theorem.** For RC, RA, and CC, the checker gives the exact verdict after each differentiated
input with `Fresh d`. The input can contain a transaction that is not internally consistent.
-/
theorem staleChecker_monitors_fresh (hI : I ≤ .cc) (d : ℕ) :
    (staleChecker I d : OnlineChecker κ ν).Monitors I
      fun l => (ofTrace l).Differentiated ∧ Fresh d l := by
  intro l hl
  have inv := inv_run hI hl.1 (broken_run_eq_false_iff.mpr hl.2)
  rw [sat_iff_acyclic hI, ← inv.violation]
  change (!((staleChecker I d).run l).violation) = true ↔ _
  rw [Bool.not_eq_true']

/--
For RC, RA, and CC, the checker gives the exact verdict after each input with arrival staleness `d`.
This is a corollary of `staleChecker_monitors_fresh`. The theorem `Admissible.stale_iff` gives the
exact relation between the two sets of inputs.
-/
theorem staleChecker_monitors (hI : I ≤ .cc) (d : ℕ) :
    (staleChecker I d : OnlineChecker κ ν).Monitors I (Admissible.stale d) :=
  (staleChecker_monitors_fresh hI d).mono fun _ hl => ⟨hl.differentiated, hl.2⟩

/--
**Soundness without a staleness bound.** For RC, RA, and CC, and for each differentiated input, a
violation that the checker reports is a violation. An external read can return a version outside the
staleness bound.
-/
theorem staleChecker_sound (hI : I ≤ .cc) (d : ℕ) :
    (staleChecker I d : OnlineChecker κ ν).Sound I Admissible.differentiated := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ hv => Bool.noConfusion hv
  | append_singleton l a ih =>
    intro hd hv
    have hd' : (ofTrace l).Differentiated :=
      hd.of_le (ofTrace_le_of_prefix (List.prefix_append _ _))
    cases hb : ((staleChecker I d).run (l ++ [a])).broken with
    | false =>
      have hf := broken_run_eq_false_iff.mp hb
      exact fun hs => Bool.noConfusion
        (hv.symm.trans ((staleChecker_monitors_fresh hI d _ ⟨hd, hf⟩).mpr hs))
    | true =>
      refine not_sat_of_le (ofTrace_le_of_prefix (List.prefix_append l [a])) hd (ih hd' ?_)
      rw [OnlineChecker.run_concat] at hb
      rw [← hv, OnlineChecker.verdictAfter, OnlineChecker.verdictAfter, OnlineChecker.run_concat]
      exact congrArg not (violation_step_of_broken hb).symm

/-- Let an input be differentiated and internally consistent. Then it has arrival staleness `d` if
and only if the flag `broken` is `false` after the input. The level is arbitrary. -/
theorem stale_iff_broken_eq_false (hd : (ofTrace l).Differentiated)
    (hc : (ofTrace l).IntConsistent) :
    Admissible.stale d l ↔ ((staleChecker I d).run l).broken = false := by
  rw [Admissible.stale_iff, broken_run_eq_false_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hd, hc, h⟩⟩

end IsolationMonitoring.Staleness
