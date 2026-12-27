module

public import IsolationMonitoring.Checker.Online

/-!
# Conversions between offline checkers and online checkers

## Main definitions

* `OfflineChecker.rerun C`: the online checker that keeps the full history and runs the offline
  checker `C` after each arrival. This is the baseline for online checking.
* `History.arrivals H`: the transactions of `H` as a list of arrivals, session after session.
* `OnlineChecker.toOffline C`: the offline checker that gives the arrivals of the history to the
  online checker `C`.

## Main statements

* `OfflineChecker.Decides.rerun_monitors`: the rerun of a correct offline checker is a correct
  online checker.
* `History.session_ofTrace_arrivals`: the history of `H.arrivals` has the same sessions as `H`.
* `OnlineChecker.Monitors.toOffline_decides`: a correct online checker gives a correct offline
  checker for differentiated histories.
* `OnlineChecker.Monitors.verdictAfter_eq_of_decides`: a correct online checker and a correct
  offline checker give the same verdict.
* `OnlineChecker.Monitors.verdictAfter_batches_eq`: the same statement after each batch of a
  stream.
-/

@[expose] public section

namespace IsolationMonitoring

open History

variable {κ ν : Type}

/-! ### From offline to online -/

/-- Keep the full history and run the offline checker after each arrival. -/
def OfflineChecker.rerun (C : OfflineChecker κ ν) : OnlineChecker κ ν where
  State := History κ ν
  init := ∅
  step H a := H.add a
  verdict := C

@[simp] theorem OfflineChecker.rerun_run (C : OfflineChecker κ ν) (l : List (Arrival κ ν)) :
    C.rerun.run l = ofTrace l := rfl

@[simp] theorem OfflineChecker.rerun_verdictAfter (C : OfflineChecker κ ν)
    (l : List (Arrival κ ν)) : C.rerun.verdictAfter l = C (ofTrace l) := rfl

/-- The rerun of a correct offline checker is a correct online checker. -/
theorem OfflineChecker.Decides.rerun_monitors [DecidableEq κ] [DecidableEq ν]
    {C : OfflineChecker κ ν} {I : Level} {A : History κ ν → Prop} (h : C.Decides I A) :
    C.rerun.Monitors I (fun l => A (ofTrace l)) :=
  fun l hl => h (ofTrace l) hl

/-! ### From online to offline -/

namespace History

variable {H : History κ ν}

/-- The transactions of a history as a list of arrivals, session after session. -/
def arrivals (H : History κ ν) : List (Arrival κ ν) :=
  (List.range H.sessions.length).flatMap fun s => (H.session s).map (Arrival.mk s)

theorem session_eq_nil {s : ℕ} (h : H.sessions.length ≤ s) : H.session s = [] :=
  List.getD_eq_default _ _ h

theorem flatMap_range_ite {β : Type} (n s : ℕ) (L : List β) :
    ((List.range n).flatMap fun s' => if s' = s then L else []) = if s < n then L else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases h : s < n
    · have h₁ : n ≠ s := by omega
      have h₂ : s < n + 1 := by omega
      simp [h, h₁, h₂]
    · by_cases h' : n = s
      · subst h'
        simp
      · have h₂ : ¬ s < n + 1 := by omega
        simp [h, h', h₂]

/-- The history of `H.arrivals` has the same sessions as `H`. -/
theorem session_ofTrace_arrivals (H : History κ ν) (s : ℕ) :
    (ofTrace H.arrivals).session s = H.session s := by
  have key : ∀ s', (((H.session s').map (Arrival.mk s')).filter fun a => a.sid = s).map
      Arrival.txn = if s' = s then H.session s else [] := by
    intro s'
    by_cases h : s' = s
    · subst h
      simp [List.filter_map, Function.comp_def]
    · simp [h, List.filter_map, Function.comp_def]
  rw [session_ofTrace, arrivals, List.filter_flatMap, List.map_flatMap]
  simp only [key, flatMap_range_ite]
  split
  · rfl
  · rename_i h
    exact (session_eq_nil (Nat.le_of_not_lt h)).symm

theorem ofTrace_arrivals_le (H : History κ ν) : ofTrace H.arrivals ≤ H :=
  fun s => by rw [session_ofTrace_arrivals]

theorem le_ofTrace_arrivals (H : History κ ν) : H ≤ ofTrace H.arrivals :=
  fun s => by rw [session_ofTrace_arrivals]

variable [DecidableEq κ] [DecidableEq ν] {H₁ H₂ : History κ ν} {I : Level}

/-- Two differentiated histories with the same sessions satisfy the same levels. -/
theorem sat_congr (h₁ : H₁ ≤ H₂) (h₂ : H₂ ≤ H₁) (hd : H₂.Differentiated) :
    H₁ ⊨ I ↔ H₂ ⊨ I :=
  ⟨fun h => h.of_le h₂ (hd.of_le h₁), fun h => h.of_le h₁ hd⟩

theorem sat_ofTrace_arrivals (hd : H.Differentiated) : ofTrace H.arrivals ⊨ I ↔ H ⊨ I :=
  sat_congr (ofTrace_arrivals_le H) (le_ofTrace_arrivals H) hd

end History

/-- Give the arrivals of the history to the online checker. -/
def OnlineChecker.toOffline (C : OnlineChecker κ ν) : OfflineChecker κ ν :=
  fun H => C.verdictAfter H.arrivals

/-- A correct online checker gives a correct offline checker for differentiated histories. -/
theorem OnlineChecker.Monitors.toOffline_decides [DecidableEq κ] [DecidableEq ν]
    {C : OnlineChecker κ ν} {I : Level} {A : List (Arrival κ ν) → Prop} (h : C.Monitors I A) :
    C.toOffline.Decides I (fun H => H.Differentiated ∧ A H.arrivals) :=
  fun H hH => (h H.arrivals hH.2).trans (History.sat_ofTrace_arrivals hH.1)

/-! ### The online verdict and the offline verdict -/

/--
A correct online checker and a correct offline checker give the same verdict on each input that
is admissible for the two checkers.
-/
theorem OnlineChecker.Monitors.verdictAfter_eq_of_decides [DecidableEq κ] [DecidableEq ν]
    {C : OnlineChecker κ ν} {F : OfflineChecker κ ν} {I : Level}
    {A : List (Arrival κ ν) → Prop} {A' : History κ ν → Prop} (hC : C.Monitors I A)
    (hF : F.Decides I A') {l : List (Arrival κ ν)} (hl : A l) (hl' : A' (ofTrace l)) :
    C.verdictAfter l = F (ofTrace l) := by
  rw [Bool.eq_iff_iff, hC l hl, hF _ hl']

/--
After each batch of a stream, a correct online checker gives the verdict of a correct offline
checker on the history of the batches that it got.
-/
theorem OnlineChecker.Monitors.verdictAfter_batches_eq [DecidableEq κ] [DecidableEq ν]
    {C : OnlineChecker κ ν} {F : OfflineChecker κ ν} {I : Level}
    {A : List (Arrival κ ν) → Prop} {A' : History κ ν → Prop} (hC : C.Monitors I A)
    (hF : F.Decides I A') (S : Stream κ ν)
    (hA : ∀ S' : Stream κ ν, S' <+: S → A S'.trace ∧ A' S'.history) :
    ∀ S' : Stream κ ν, S' <+: S → C.verdictAfter S'.trace = F S'.history :=
  fun S' hS' => hC.verdictAfter_eq_of_decides hF (hA S' hS').1 (hA S' hS').2

end IsolationMonitoring
