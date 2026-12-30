module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePair
public import IsolationMonitoring.Monitoring.Optimal.LowerBound

/-!
# An SI checker with bit tests at depth two

Restore the values that the transaction reads externally. Apply the front step. For each
written key, compute a new tag from the new value and the previous newest value,
if any. Keep the tags of the other keys. `run` relates the result to the ordinary
front checker. `monitors` gives correctness on all of `Admissible.updateStale 2`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front.Pair

open History Staleness OnlineChecker

variable {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {σ : Core ℕ ℕ} {k : ℕ}

/-- Retain the tag of an unchanged key. Compute the new tag of each written key. -/
def finish (σ : Core ℕ ℕ) (a : Arrival ℕ ℕ) (u : Core ℕ ℕ) : Core ℕ ℕ :=
  replace u fun k xs => if a.txn.Writes k then tag xs else σ.window k

/-- The step restores the external reads, runs the front step and updates the tags. -/
def step (σ : Core ℕ ℕ) (a : Arrival ℕ ℕ) : Option (Core ℕ ℕ) :=
  ((restore σ a).step 2 a).map (finish σ a)

/-- An SI checker on inputs with no blind overwrite and staleness at most two. -/
def pairChecker : OnlineChecker ℕ ℕ where
  State := Option (Core ℕ ℕ)
  init := some (pack Core.empty)
  step o a := o.bind fun σ => step σ a
  verdict o := o.isSome

/-- Compare the states by the violation flag and the two finite maps. -/
instance : DecidableEq pairChecker.State :=
  inferInstanceAs (DecidableEq (Option (Core ℕ ℕ)))

private theorem length_restore (h : Inv 2 l σ) (a : Arrival ℕ ℕ) (k : ℕ) :
    ((restore (pack σ) a).window k).length = (σ.window k).length := by
  rw [window_restore,h.window]
  rcases versions l k with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> rfl

private theorem next_length (h : Inv 2 l σ) (a : Arrival ℕ ℕ) (k : ℕ) :
    ((restore (pack σ) a).nextWindow 2 a k).length = (σ.nextWindow 2 a k).length := by
  simp only [Core.nextWindow,List.length_take,List.length_append,length_restore h]

private theorem next_write (h : Inv 2 l σ) (ha : Admissible.noBlindOverwrite (l ++ [a]))
    (hf : Fresh 2 (l ++ [a])) (ht : Latest l a) (hk : a.txn.Writes k) :
    (restore (pack σ) a).nextWindow 2 a k = σ.nextWindow 2 a k := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
  simp only [Core.nextWindow,hv,Option.toList_some,List.cons_append,List.nil_append,
    List.take_succ_cons,List.cons.injEq,true_and]
  cases he : σ.window k with
  | nil =>
    have hh := length_restore h a k
    rw [he] at hh
    rw [List.eq_nil_of_length_eq_zero hh]
  | cons x xs =>
    have hx : (σ.window k)[0]? = some x := by rw [he]; rfl
    have hp := hx
    rw [h.window] at hp
    obtain ⟨w,hw⟩ := writer_of_get (get_version hp).2
    obtain ⟨y,hy,hy'⟩ := (ht hk).mpr hw
    obtain ⟨z,hz,hz'⟩ := hw
    obtain rfl := Option.some.inj (hz.symm.trans (get_version hp).2)
    obtain rfl := Option.some.inj ((lastWrite_of_writer? hy').symm.trans (lastWrite_of_writer? hz'))
    have hget := (restore_get h ha hf hy (i := 0) (by omega)).mpr hx
    cases hw : (restore (pack σ) a).window k with
    | nil => rw [hw] at hget; contradiction
    | cons z zs =>
      rw [hw,List.getElem?_cons_zero] at hget
      obtain rfl := Option.some.inj hget
      rfl

private theorem next_front (h : Inv 2 l σ)
    (hr : (restore (pack σ) a).reads 2 a = σ.reads 2 a) (r : Role ℕ) (k : ℕ) :
    (restore (pack σ) a).nextFront 2 a r k = σ.nextFront 2 a r k := by
  have hc : (restore (pack σ) a).covers = σ.covers := rfl
  have he (i : ℕ) : (restore (pack σ) a).fromOld 2 a k i r = σ.fromOld 2 a k i r := by
    cases r <;> simp only [Core.fromOld,Core.incoming,Core.inherited,Core.direct,
      Core.children,hr,hc]
  have hp (i : ℕ) : (restore (pack σ) a).path 2 a r k i = σ.path 2 a r k i := by
    cases i <;> simp only [Core.path,he]
  simp only [Core.nextFront,next_length h,hp]

private theorem finish_update (h : Inv 2 l σ) (ha : Admissible.noBlindOverwrite (l ++ [a]))
    (hf : Fresh 2 (l ++ [a])) (ht : Latest l a) :
    finish (pack σ) a ((restore (pack σ) a).update 2 a) = pack (σ.update 2 a) := by
  apply Core.ext
  · funext k
    rw [window_pack (σ.update 2 a),Core.window_update,finish,window_replace,Core.window_update]
    · by_cases hk : a.txn.Writes k
      · rw [ite_eq_left hk,next_write h ha hf ht hk]
      · rw [ite_eq_right hk,window_pack,Core.nextWindow,Txn.lastWrite_eq_none.mpr hk]
        have hh : (σ.window k).length ≤ 2 := by rw [h.window]; simp
        simp [List.take_of_length_le hh]
    · intro he
      split
      · rfl
      rw [Core.window_update] at he
      have he' := congrArg List.length he
      rw [next_length h] at he'
      simp only [Core.nextWindow,List.length_take,List.length_append,List.length_nil] at he'
      rw [window_pack,List.eq_nil_of_length_eq_zero (show (σ.window k).length = 0 by omega)]
      rfl
  · funext r k
    change ((restore (pack σ) a).update 2 a).front r k = (σ.update 2 a).front r k
    rw [Core.front_update,Core.front_update,next_front h (restore_reads h ha hf)]

/-- On an admissible extension of an input with the invariant, the step commutes
with replacement of the windows by their tags. -/
theorem step_pack (h : Inv 2 l σ) (ha : Admissible.noBlindOverwrite (l ++ [a]))
    (hf : Fresh 2 (l ++ [a])) : step (pack σ) a = (σ.step 2 a).map pack := by
  have hr := restore_reads h ha hf
  have hc : (restore (pack σ) a).covers = σ.covers := rfl
  have hf' : (restore (pack σ) a).fork 2 a = σ.fork 2 a := by
    simp only [Core.fork,Core.children,hr]
  have hd : (restore (pack σ) a).cycle 2 a = σ.cycle 2 a := by
    simp only [Core.cycle,Core.children,Core.direct,hr,hc]
  unfold step Core.step
  rw [hf',hd]
  split
  · rfl
  · rename_i he
    have ht := (h.fork hf ha).mp (by simp only [Bool.or_eq_true,not_or] at he; exact he.1)
    exact congrArg some (finish_update h ha hf ht)

/-- On `Admissible.updateStale 2` the run gives exactly the tags and lags of the
SI front checker at depth two. Both checkers use `none` for a violation. -/
theorem run (hl : Admissible.updateStale 2 l) :
    pairChecker.run l = ((checker ℕ ℕ 2).run l).map pack := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have ha := (Admissible.noBlindOverwrite_concat_iff.mp hl.1).1
    have hf := (fresh_concat.mp hl.2).1
    rw [OnlineChecker.run_concat,OnlineChecker.run_concat,ih ⟨ha,hf⟩]
    cases he : (checker ℕ ℕ 2).run l with
    | none => rfl
    | some σ =>
      have hi := run_spec ha hf
      rw [he] at hi
      exact step_pack (σ := σ) hi hl.1 hl.2

/-- The checker with bit tests is correct for SI on all inputs with no blind
overwrite and arrival staleness at most two. -/
theorem monitors : pairChecker.Monitors .si (Admissible.updateStale 2) := by
  intro l hl
  have h := Front.monitors 2 l hl
  rw [verdictAfter,run hl]
  change (((checker ℕ ℕ 2).run l).map pack).isSome = true ↔ _
  change ((checker ℕ ℕ 2).run l : Option (Core ℕ ℕ)).isSome = true ↔ _ at h
  cases he : (checker ℕ ℕ 2).run l <;> rw [he] at h <;> exact h

end IsolationMonitoring.SI.Front.Pair
