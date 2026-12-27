module

public import IsolationMonitoring.Examples.Anomalies
public import IsolationMonitoring.Isolation.Hierarchy

/-!
# The hierarchy of isolation levels is strict

## Main statements

* `level_strict`: for each pair of levels `I < J`, a differentiated and well-formed history
  satisfies `I` and does not satisfy `J`.
* `sat_imp_iff_le`: the implication `H ⊨ J → H ⊨ I` holds for all histories if and only if
  `I ≤ J`.
-/

@[expose] public section

namespace IsolationMonitoring.Examples

open History

/-- For `I < J`, a history satisfies `I` and does not satisfy `J`. -/
theorem level_strict (I J : Level) (h : I < J) :
    ∃ H : History ℕ ℕ, H.Differentiated ∧ H.WellFormed ∧ H ⊨ I ∧ ¬ H ⊨ J := by
  cases I <;> cases J <;> first
    | exact absurd h (by decide)
    | exact ⟨fracturedRead, fracturedRead_ok.1, fracturedRead_ok.2, fracturedRead_rc,
        fun hs => fracturedRead_not_ra (hs.mono (by decide))⟩
    | exact ⟨causalityViolation, causalityViolation_ok.1, causalityViolation_ok.2,
        causalityViolation_ra, fun hs => causalityViolation_not_cc (hs.mono (by decide))⟩
    | exact ⟨longFork, longFork_ok.1, longFork_ok.2, longFork_cc,
        fun hs => longFork_not_pc (hs.mono (by decide))⟩
    | exact ⟨lostUpdate, lostUpdate_ok.1, lostUpdate_ok.2, lostUpdate_pc,
        fun hs => lostUpdate_not_si (hs.mono (by decide))⟩
    | exact ⟨writeSkew, writeSkew_ok.1, writeSkew_ok.2, writeSkew_si,
        fun hs => writeSkew_not_ser (hs.mono (by decide))⟩

/-- The implication between two levels holds for all histories if and only if `I ≤ J`. -/
theorem sat_imp_iff_le (I J : Level) : (∀ H : History ℕ ℕ, H ⊨ J → H ⊨ I) ↔ I ≤ J := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨H, -, -, hJ, hI⟩ := level_strict J I (lt_of_not_ge hlt)
    exact hI (h H hJ)
  · intro h H hs
    exact hs.mono h

end IsolationMonitoring.Examples
