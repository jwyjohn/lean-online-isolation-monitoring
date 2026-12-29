module

public import IsolationMonitoring.Examples.Anomalies
public import IsolationMonitoring.Monitoring.Optimal.EmptyInput
public import IsolationMonitoring.Monitoring.Optimal.NoBlindOverwrite
public import IsolationMonitoring.Monitoring.Optimal.SER.Checker

/-!
# Serializability on inputs without blind overwrites

`writeSkew_sat` separates Snapshot Isolation and Serializability on `noBlindOverwrite`.
`writeSkew_level` gives the two verdicts of the port checker.
`not_exact_noBlindOverwrite` uses the empty input and two prefixes of one session.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open History OnlineChecker Admissible

/-- Two sessions read both keys. Each session writes a different key. -/
def writeSkew : List (Arrival ℕ ℕ) := Examples.writeSkew.arrivals

/-- The write skew input has no blind overwrite. It satisfies SI and violates SER. -/
theorem writeSkew_sat :
    noBlindOverwrite writeSkew ∧ ofTrace writeSkew ⊨ .si ∧ ¬ ofTrace writeSkew ⊨ .ser :=
  ⟨by decide +kernel, (sat_ofTrace_arrivals Examples.writeSkew_ok.1).mpr Examples.writeSkew_si,
    fun h => Examples.writeSkew_not_ser ((sat_ofTrace_arrivals Examples.writeSkew_ok.1).mp h)⟩

/-- The write skew input satisfies SI and violates SER. The port checker rejects this input
and accepts its first two arrivals. -/
theorem writeSkew_level :
    ofTrace writeSkew ⊨ .si ∧ ¬ ofTrace writeSkew ⊨ .ser ∧
      serChecker.verdictAfter writeSkew = false ∧
      serChecker.verdictAfter (writeSkew.take 2) = true :=
  ⟨writeSkew_sat.2.1, writeSkew_sat.2.2, by decide +kernel, by decide +kernel⟩

/-- No checker correct for SER on `noBlindOverwrite` is exact on that set. A read of the
first version distinguishes two satisfying inputs. Neither input is distinguishable from
the empty input. -/
theorem not_exact_noBlindOverwrite (C : OnlineChecker ℕ ℕ) (hm : C.Monitors .ser noBlindOverwrite) :
    ¬ C.Exact .ser noBlindOverwrite noBlindOverwrite := by
  let l : List (Arrival ℕ ℕ) := [⟨0, ⟨[.write 0 0]⟩⟩]
  let m := l ++ [⟨0, ⟨[.read 0 0, .write 0 1]⟩⟩]
  let w : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 0]⟩⟩]
  have hd : Distinguishable .ser noBlindOverwrite l m :=
    ⟨w, by decide +kernel, by decide +kernel, fun h =>
      (by decide +kernel : ¬ ofTrace (m ++ w) ⊨ .ser) (h.mp (by decide +kernel))⟩
  exact not_exact_of_distinguishable (fun _ h => h.writerFirst) hm noBlindOverwrite_nil
    (by decide +kernel : noBlindOverwrite l) (by decide +kernel : noBlindOverwrite m)
    (by decide +kernel) (by decide +kernel) hd

end IsolationMonitoring.Optimal.SER
