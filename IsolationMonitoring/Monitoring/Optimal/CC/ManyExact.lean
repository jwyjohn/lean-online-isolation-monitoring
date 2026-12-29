module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyProbes

/-!
# Exactness of the CC checker for any number of keys

Keys and values are natural numbers. After a successful run on an input without a late writer,
the diagonal of the writer order determines the versions. A session with an empty frontier
can copy each version frontier. Thus the tests for the order and the session frontiers suffice.

`exact_noLateWriter` compares the checker with all checkers correct for CC on the larger set
`Admissible.noLateWriter`. On each subset of that set, `usesBits_of_monitors` transfers each
bit bound of such a checker. If that checker reaches finitely many states there, `ncard_le` bounds
the number of states too. When our checker reaches finitely many states on the subset,
`isLeast_ncard` gives the minimum among correct checkers with finite image there.
A checker correct only on `Admissible.writerFirst` can reach fewer states on some sets.
The bridge `exactRel_writerFirst` compares writer-first inputs with the same writer-first
continuations.

The bit bounds limit the number of reached states by giving codes for them. They give no
bound on the memory or time of the executable checker.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History OnlineChecker

variable {l l₁ l₂ w : List (Arrival ℕ ℕ)} {g₁ g₂ : Graph}

theorem run_none_iff (h : Admissible.noLateWriter l) :
    checker.run l = none ↔ ¬ ofTrace l ⊨ .cc := by
  rw [← monitors l h, verdictAfter_eq_true_iff]
  cases checker.run l with
  | none => exact ⟨fun _ ⟨_, he⟩ => Option.some_ne_none _ he.symm, fun _ => rfl⟩
  | some g => exact ⟨fun he => (Option.some_ne_none _ he).elim, fun h => (h ⟨g, rfl⟩).elim⟩

theorem same_failure (hd : ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂)
    (h₁ : Admissible.noLateWriter (l₁ ++ w)) (h₂ : Admissible.noLateWriter (l₂ ++ w)) :
    checker.run (l₁ ++ w) = none ↔ checker.run (l₂ ++ w) = none := by
  rw [run_none_iff h₁, run_none_iff h₂]
  exact not_congr (not_not.mp fun hn => hd ⟨w, h₁, h₂, hn⟩)

/-- Both inputs permit a new version of the key of `x` that differs from `x` and `y`. -/
theorem common_version (l₁ l₂ : List (Arrival ℕ ℕ)) (x y : Version) :
    ∃ c : Version, c.1 = x.1 ∧ c ≠ x ∧ c ≠ y ∧ Unused l₁ c ∧ Unused l₂ c := by
  obtain ⟨v, hv, hu⟩ := exists_unused_value (Probes.read 0 y :: (l₁ ++ l₂)) x.2
  refine ⟨(x.1, v), rfl, fun e => hv (congrArg Prod.snd e), ?_, ?_, ?_⟩
  · exact fun e => (hu _ List.mem_cons_self x.1).1 (List.mem_singleton.mpr e)
  · exact fun a ha => hu a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)) x.1
  · exact fun a ha => hu a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)) x.1

/-- After two successful runs on inputs without a late writer, some session other than `s`
has an empty frontier in both graphs. -/
theorem common_session (h₁ : Live l₁ g₁) (h₂ : Live l₂ g₂) (s : ℕ) :
    ∃ t, s ≠ t ∧ g₁.sess t = ∅ ∧ g₂.sess t = ∅ := by
  obtain ⟨t, ht⟩ := exists_unused_session (Probes.read s (0, 0) :: (l₁ ++ l₂))
  exact ⟨t, ht _ List.mem_cons_self,
    h₁.empty_session (fun a ha => ht a (List.mem_cons_of_mem _ (List.mem_append_left _ ha))),
    h₂.empty_session (fun a ha => ht a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))⟩

theorem le_eq (h₁ : Live l₁ g₁) (h₂ : Live l₂ g₂)
    (hd : ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂) : g₁.le = g₂.le := by
  apply Order.ext
  intro x y
  obtain ⟨c, hk, hn, hy, hc₁, hc₂⟩ := common_version l₁ l₂ x y
  obtain ⟨s, _, hs₁, hs₂⟩ := common_session h₁ h₂ 0
  rw [Bool.eq_iff_iff, ← h₁.order_probe hs₁ hc₁ hk hn hy, ← h₂.order_probe hs₂ hc₂ hk hn hy]
  apply same_failure hd
  · rw [List.append_cons]
    exact adm_read (hc₁.adm_readWrite h₁.adm s hy) _ _
  · rw [List.append_cons]
    exact adm_read (hc₂.adm_readWrite h₂.adm s hy) _ _

theorem sess_eq (h₁ : Live l₁ g₁) (h₂ : Live l₂ g₂)
    (hd : ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂) : g₁.sess = g₂.sess := by
  funext s
  ext x
  obtain ⟨c, hk, hn, _, hc₁, hc₂⟩ := common_version l₁ l₂ x x
  obtain ⟨t, ht, ht₁, ht₂⟩ := common_session h₁ h₂ s
  rw [← h₁.session_probe ht₁ hc₁ ht hk hn, ← h₂.session_probe ht₂ hc₂ ht hk hn]
  apply same_failure hd
  · rw [List.append_cons, List.append_cons]
    exact adm_read (adm_read (hc₁.adm_write h₁.adm t) _ _) _ _
  · rw [List.append_cons, List.append_cons]
    exact adm_read (adm_read (hc₂.adm_write h₂.adm t) _ _) _ _

theorem past_eq (h₁ : Live l₁ g₁) (h₂ : Live l₂ g₂)
    (hd : ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂) : g₁.past = g₂.past := by
  funext y
  obtain ⟨s, _, hs₁, hs₂⟩ := common_session h₁ h₂ 0
  obtain ⟨_, h₁', e₁⟩ := h₁.first_read hs₁ y
  obtain ⟨_, h₂', e₂⟩ := h₂.first_read hs₂ y
  rw [← e₁, ← e₂, sess_eq h₁' h₂' (fun he => hd (distinguishable_of_append he))]

theorem graph_eq (h₁ : Live l₁ g₁) (h₂ : Live l₂ g₂)
    (hd : ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂) : g₁ = g₂ := by
  have he := le_eq h₁ h₂ hd
  refine Graph.ext ?_ he (sess_eq h₁ h₂ hd) (past_eq h₁ h₂ hd)
  ext x
  constructor
  · intro hx
    have h := h₁.inv.refl hx
    rw [he] at h
    exact (h₂.inv.le_mem h).1
  · intro hx
    have h := h₂.inv.refl hx
    rw [← he] at h
    exact (h₁.inv.le_mem h).1

/--
If two inputs without a late writer give different states, a common admissible continuation
separates them for CC. Each checker correct on the larger set `Admissible.noLateWriter`
must also separate them. A checker correct only on `Admissible.writerFirst` can reach fewer
states on some sets. The bridge `exactRel_writerFirst` gives the comparison on writer-first
inputs within one `SameFutures` class.
-/
theorem exact_noLateWriter :
    checker.Exact .cc Admissible.noLateWriter Admissible.noLateWriter := by
  apply exact_of_run_eq
  intro l₁ l₂ h₁ h₂ hd
  have hf : checker.run l₁ = none ↔ checker.run l₂ = none := by
    simpa using same_failure (w := []) hd (by simpa using h₁) (by simpa using h₂)
  cases he₁ : checker.run l₁ with
  | none => exact (hf.mp he₁).symm
  | some g₁ =>
    cases he₂ : checker.run l₂ with
    | none => exact he₁.symm.trans (hf.mpr he₂)
    | some g₂ => exact congrArg some (graph_eq ⟨h₁, he₁⟩ ⟨h₂, he₂⟩ hd)

/--
On `Admissible.noLateWriter`, this checker reaches equal states exactly when no common
admissible continuation gives different CC verdicts. Each checker correct on this larger
set must separate distinguishable inputs. Another correct checker can also separate
indistinguishable inputs. The writer-first result is `run_eq_iff_writerFirst`.
-/
theorem run_eq_iff (h₁ : Admissible.noLateWriter l₁) (h₂ : Admissible.noLateWriter l₂) :
    checker.run l₁ = checker.run l₂ ↔ ¬ Distinguishable .cc Admissible.noLateWriter l₁ l₂ :=
  exact_noLateWriter.run_eq_iff monitors h₁ h₂

/--
Let each member of `Q` be in `Admissible.noLateWriter`. Let `C'` be correct for CC on all of
`Admissible.noLateWriter`. If `C'` reaches finitely many states on `Q`, this checker reaches
at most that many states on `Q`.
A checker correct only on `Admissible.writerFirst` can reach fewer states on some sets.
The bridge `exactRel_writerFirst` gives the comparison on writer-first inputs within one
`SameFutures` class.
-/
theorem ncard_le {C' : OnlineChecker ℕ ℕ} (hm : C'.Monitors .cc Admissible.noLateWriter)
    {Q : Set (List (Arrival ℕ ℕ))} (hQ : ∀ l ∈ Q, Admissible.noLateWriter l)
    (hfin : (C'.run '' Q).Finite) : (checker.run '' Q).ncard ≤ (C'.run '' Q).ncard :=
  exact_noLateWriter.ncard_le hm hQ hfin

/--
Let each member of `Q` be in `Admissible.noLateWriter`. Suppose this checker reaches
finitely many states on `Q`. It reaches the fewest states on `Q` among checkers that meet
both conditions below.

* The checker is correct for CC on all of `Admissible.noLateWriter`.
* The checker reaches finitely many states on `Q`.

For the smaller domain `Admissible.writerFirst`, `exactRel_writerFirst` compares inputs
within one `SameFutures` class.
-/
theorem isLeast_ncard {Q : Set (List (Arrival ℕ ℕ))}
    (hQ : ∀ l ∈ Q, Admissible.noLateWriter l) (hfin : (checker.run '' Q).Finite) :
    IsLeast {n | ∃ D : OnlineChecker ℕ ℕ, D.Monitors .cc Admissible.noLateWriter ∧
      (D.run '' Q).Finite ∧ (D.run '' Q).ncard = n} (checker.run '' Q).ncard :=
  exact_noLateWriter.isLeast_ncard monitors hQ hfin

/--
Let each member of `Q` be in `Admissible.noLateWriter`. Let `C'` be correct for CC on all of
`Admissible.noLateWriter`. A code of `b` bits for the states of `C'` on `Q` gives the same bit
bound for this checker on `Q`.
A checker correct only on `Admissible.writerFirst` can reach fewer states on some sets.
The bridge `exactRel_writerFirst` gives the comparison on writer-first inputs within one
`SameFutures` class.
-/
theorem usesBits_of_monitors {C' : OnlineChecker ℕ ℕ} (hm : C'.Monitors .cc Admissible.noLateWriter)
    {Q : List (Arrival ℕ ℕ) → Prop} (hQ : ∀ l, Q l → Admissible.noLateWriter l)
    {b : ℕ} (hb : C'.UsesBits Q b) : checker.UsesBits Q b :=
  exact_noLateWriter.usesBits hm hQ hb

/-- For writer-first inputs with the same admissible continuations, the checker is exact
relative to checkers correct on writer-first inputs.
`OnlineChecker.Exact.exactRel_writerFirst` uses the comparison with checkers correct on
the larger set `Admissible.noLateWriter`. -/
theorem exactRel_writerFirst :
    checker.ExactRel .cc Admissible.writerFirst Admissible.writerFirst :=
  exact_noLateWriter.exactRel_writerFirst

/-- Let two writer-first inputs have the same writer-first continuations. This checker reaches
the same state exactly when no such continuation separates the inputs for CC. The bridge
`exactRel_writerFirst` uses the comparison with checkers correct on the larger set
`Admissible.noLateWriter`. -/
theorem run_eq_iff_writerFirst (h₁ : Admissible.writerFirst l₁)
    (h₂ : Admissible.writerFirst l₂) (hs : SameFutures Admissible.writerFirst l₁ l₂) :
    checker.run l₁ = checker.run l₂ ↔ ¬ Distinguishable .cc Admissible.writerFirst l₁ l₂ :=
  exactRel_writerFirst.run_eq_iff monitors_writerFirst h₁ h₂ hs

end IsolationMonitoring.Optimal.CC.ManyKeys
