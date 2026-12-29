module

public import IsolationMonitoring.Checker.Convert
public import IsolationMonitoring.Examples.Anomalies
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyCorrect

/-!
# The SI verdicts on lost update and write skew

`lostUpdate_level` separates CC and SI. `writeSkew_level` separates SI and SER.
Both inputs satisfy `noBlindOverwrite`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Admissible Examples

/-- Lost update has no blind overwrite. It satisfies CC and violates SI.
The checker rejects it. -/
theorem lostUpdate_level :
    noBlindOverwrite lostUpdate.arrivals ∧ ofTrace lostUpdate.arrivals ⊨ .cc ∧
      ¬ ofTrace lostUpdate.arrivals ⊨ .si ∧ siChecker.verdictAfter lostUpdate.arrivals = false := by
  have h : noBlindOverwrite lostUpdate.arrivals := by decide +kernel
  have hn : ¬ ofTrace lostUpdate.arrivals ⊨ .si :=
    fun hs => lostUpdate_not_si ((sat_ofTrace_arrivals lostUpdate_ok.1).mp hs)
  exact ⟨h, (sat_ofTrace_arrivals lostUpdate_ok.1).mpr (cc_of_pc lostUpdate_pc),
    hn, monitors_noBlindOverwrite.complete _ h hn⟩

/-- Write skew has no blind overwrite. It satisfies SI and violates SER.
The checker accepts it. -/
theorem writeSkew_level :
    noBlindOverwrite writeSkew.arrivals ∧ ofTrace writeSkew.arrivals ⊨ .si ∧
      ¬ ofTrace writeSkew.arrivals ⊨ .ser ∧ siChecker.verdictAfter writeSkew.arrivals = true := by
  have h : noBlindOverwrite writeSkew.arrivals := by decide +kernel
  have hs := (sat_ofTrace_arrivals writeSkew_ok.1).mpr writeSkew_si
  exact ⟨h, hs, fun ht => writeSkew_not_ser ((sat_ofTrace_arrivals writeSkew_ok.1).mp ht),
    (monitors_noBlindOverwrite _ h).mpr hs⟩

end IsolationMonitoring.Optimal.SI.Many
