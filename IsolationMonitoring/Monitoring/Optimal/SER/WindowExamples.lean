module

public import IsolationMonitoring.Monitoring.Optimal.SER.Examples
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCorrect

/-!
# Write skew inside a window

`writeSkew_level` uses a window of size two or more. The input has no blind overwrite.
It satisfies SI and violates SER. The SER window checker rejects it, and every SI checker
correct on the same promise accepts it.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible

/-- For each `d ≥ 2`, write skew belongs to `updateStale d` and separates SI from SER.
The SER window checker rejects it. Every SI monitor on `updateStale d` accepts it. -/
theorem writeSkew_level {d : ℕ} (hd : 2 ≤ d) :
    updateStale d writeSkew ∧ ofTrace writeSkew ⊨ .si ∧ ¬ ofTrace writeSkew ⊨ .ser ∧
      (checker d).verdictAfter writeSkew = false ∧
      ∀ C : OnlineChecker ℕ ℕ, C.Monitors .si (updateStale d) →
        C.verdictAfter writeSkew = true := by
  have h₂ : updateStale 2 writeSkew := by decide +kernel
  have h : updateStale d writeSkew := ⟨h₂.1, h₂.2.mono hd⟩
  exact ⟨h, writeSkew_sat.2.1, writeSkew_sat.2.2, (monitors d).complete _ h writeSkew_sat.2.2,
    fun _ hm => (hm _ h).mpr writeSkew_sat.2.1⟩

end IsolationMonitoring.Optimal.SER.Window
