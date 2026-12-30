module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountGraph
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowExact
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountValues
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactWindow

/-!
# Codes of SER window states from SI front states

The expansion preserves the windows and commutes with concatenation. Equal SI states
on expanded inputs give the same SER verdict on each common admissible continuation.
On accepted inputs they also give the same admissible single reads. Thus they determine
the SER window state by `run_eq_of_read_iff`.

For each reached SER state, choose one input that gives it. Code the SI state of
its expansion. The theorem `ncard_le_front` compares the numbers of states the two
checkers reach on `SI.Within d K V S`. The theorem `usesBits_of_front` transfers
each code bound from SI to SER. Each code of `b` bits permits at most `2 ^ b` states.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible OnlineChecker
open SI.Front (tableBits sessionBits fullBits sessionRate countExtra)

variable {l r : List (Arrival ℕ ℕ)} {d : ℕ}

private theorem reject (hl : updateStale d l) (hn : ¬ ofTrace (expand l) ⊨ .si) :
    (checker d).run l = none := by
  have hr : ¬ ((checker d).run l : Option State).isSome :=
    fun h => hn ((sat_expand_iff hl).mpr ((monitors d l hl).mp h))
  exact Option.not_isSome_iff_eq_none.mp hr

/-- On `updateStale d`, equal SI front states on the expansions give equal SER
window states on the original inputs. -/
theorem run_eq_of_expand_eq (hl : updateStale d l) (hr : updateStale d r)
    (he : (SI.Front.checker ℕ ℕ d).run (expand l) = (SI.Front.checker ℕ ℕ d).run (expand r)) :
    (checker d).run l = (checker d).run r := by
  have hu := updateStale_expand hl
  have hv := updateStale_expand hr
  have h₁ := SI.Front.run_spec hu.1 hu.2
  have h₂ := SI.Front.run_spec hv.1 hv.2
  rw [he] at h₁
  cases h : (SI.Front.checker ℕ ℕ d).run (expand r) with
  | none =>
    rw [h] at h₁ h₂
    exact (reject hl h₁).trans (reject hr h₂).symm
  | some σ =>
    rw [h] at h₁ h₂
    change SI.Front.Inv d (expand l) σ at h₁
    change SI.Front.Inv d (expand r) σ at h₂
    apply run_eq_of_read_iff hl hr
    · rintro ⟨k, v⟩
      change updateStale d (l ++ [OnlineChecker.Probe.readProbe 0 k v]) ↔
        updateStale d (r ++ [OnlineChecker.Probe.readProbe 0 k v])
      rw [Admissible.updateStale.read_iff hl, Admissible.updateStale.read_iff hr,
        ← versions_expand l, ← versions_expand r, ← h₁.window, ← h₂.window]
    · rintro ⟨w, hlw, hrw, hn⟩
      apply hn
      rw [← sat_expand_iff hlw, ← sat_expand_iff hrw,
        ← SI.Front.monitors_updateStale d _ (updateStale_expand hlw),
        ← SI.Front.monitors_updateStale d _ (updateStale_expand hrw),
        expand_append, expand_append, verdictAfter_append_of_run_eq he]

/-- There is an injection from the reached SER window states into the reached
SI front states on the same class `SI.Within d K V S`. -/
theorem exists_front_code (d K V S : ℕ) :
    ∃ f : (checker d).State → (SI.Front.checker ℕ ℕ d).State,
      Set.MapsTo f ((checker d).run '' {l | SI.Within d K V S l})
        ((SI.Front.checker ℕ ℕ d).run '' {l | SI.Within d K V S l}) ∧
      Set.InjOn f ((checker d).run '' {l | SI.Within d K V S l}) := by
  classical
  let c := checker d
  let rep (s : c.State) :=
    if h : ∃ l, SI.Within d K V S l ∧ c.run l = s then h.choose else []
  have spec (l) (hl : SI.Within d K V S l) :
      SI.Within d K V S (rep (c.run l)) ∧ c.run (rep (c.run l)) = c.run l := by
    unfold rep
    split
    next h => exact h.choose_spec
    next h => exact (h ⟨l, hl, rfl⟩).elim
  refine ⟨fun s => (SI.Front.checker ℕ ℕ d).run (expand (rep s)), ?_, ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact ⟨_, within_expand (spec l hl).1, rfl⟩
  · rintro _ ⟨l, hl, rfl⟩ _ ⟨r, hr, rfl⟩ he
    obtain ⟨h₁, e₁⟩ := spec l hl
    obtain ⟨h₂, e₂⟩ := spec r hr
    exact e₁.symm.trans ((run_eq_of_expand_eq h₁.1 h₂.1 he).trans e₂)

/-- The SER window checker reaches at most as many states on `SI.Within d K V S`
as the SI front checker reaches on the same class. -/
theorem ncard_le_front (d K V S : ℕ) :
    ((checker d).run '' {l | SI.Within d K V S l}).ncard ≤
      ((SI.Front.checker ℕ ℕ d).run '' {l | SI.Within d K V S l}).ncard := by
  obtain ⟨f, hm, hi⟩ := exists_front_code d K V S
  obtain ⟨g, hg⟩ := SI.Front.usesBits_count d K V S
  refine Set.ncard_le_ncard_of_injOn f (fun _ h => hm h) hi ?_
  refine Set.Finite.of_injOn (Set.mapsTo_univ g _) ?_ Set.finite_univ
  rintro _ ⟨l, hl, rfl⟩ _ ⟨r, hr, rfl⟩
  exact hg l r hl hr

/-- Each bit bound on SI front states on `SI.Within d K V S` also bounds the bits
for SER window states on the same class. -/
theorem usesBits_of_front {K V S b : ℕ}
    (h : (SI.Front.checker ℕ ℕ d).UsesBits (SI.Within d K V S) b) :
    (checker d).UsesBits (SI.Within d K V S) b := by
  obtain ⟨f, hm, hi⟩ := exists_front_code d K V S
  obtain ⟨g, hg⟩ := h
  refine ⟨fun s => g (f s), fun l r hl hr he => ?_⟩
  apply hi ⟨l, hl, rfl⟩ ⟨r, hr, rfl⟩
  obtain ⟨u, hu, h₁⟩ := hm ⟨l, hl, rfl⟩
  obtain ⟨v, hv, h₂⟩ := hm ⟨r, hr, rfl⟩
  dsimp only at he
  rw [← h₁, ← h₂] at he ⊢
  exact hg u v hu hv he

/-- A shared table and one code per session suffice for SER states on `SI.Within d K V S`. -/
theorem usesBits_count (d K V S : ℕ) :
    (checker d).UsesBits (SI.Within d K V S) (tableBits d K V + S * sessionBits d K) :=
  usesBits_of_front (SI.Front.usesBits_count d K V S)

/-- Three times the session term plus a term independent of the session limit bounds
the bits for SER states on `SI.Within d K V S`. -/
theorem usesBits_rate (d K V S : ℕ) :
    (checker d).UsesBits (SI.Within d K V S)
      (3 * ((S - 1) * sessionRate d K) + countExtra d K V) :=
  usesBits_of_front (SI.Front.usesBits_rate d K V S)

/-- For `V ≤ d`, `fullBits` bounds the bits for SER states on `SI.Within d K V S`. -/
theorem usesBits_full (d K V S : ℕ) (hv : V ≤ d) :
    (checker d).UsesBits (SI.Within d K V S) (fullBits d K V S) :=
  usesBits_of_front (SI.Front.usesBits_full d K V S hv)

/-- For every depth, `fullBits` at depth `V` bounds the bits for SER states
on `SI.Within d K V S`. -/
theorem usesBits_values (d K V S : ℕ) :
    (checker d).UsesBits (SI.Within d K V S) (fullBits V K V S) :=
  usesBits_of_front (SI.Front.usesBits_values d K V S)

end IsolationMonitoring.Optimal.SER.Window
