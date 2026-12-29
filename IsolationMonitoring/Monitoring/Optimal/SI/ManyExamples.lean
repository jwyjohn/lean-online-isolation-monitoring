module

public import IsolationMonitoring.Checker.Convert
public import IsolationMonitoring.Examples.Anomalies
public import IsolationMonitoring.Monitoring.Forget.StateMap
public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyCorrect

/-!
# SI verdicts and the effect of blind overwrites

`lostUpdate_level` separates CC and SI. `writeSkew_level` separates SI and SER.
Both inputs satisfy `noBlindOverwrite`.

`not_exactRel_writerFirst` and `not_exactRel_noBlindOverwrite_writerFirst`
show that relative exactness fails on the class of all writer-first inputs.
The first result uses writer-first continuations. The second requires each
extended input to satisfy `noBlindOverwrite`.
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

open OnlineChecker
open Forget (twoWrites)

/-- Both writer-first inputs violate SI and have the same writer-first continuations.
None distinguishes them. For the input with a blind overwrite, the checker stores two
versions and no paths. It rejects the input where the second writer reads the first version. -/
theorem writerFirst_counterexample :
    let l := twoWrites 0 1 ++ [⟨0, ⟨[.read 0 0]⟩⟩]
    let r : List (Arrival ℕ ℕ) :=
      [⟨0, ⟨[.write 0 0]⟩⟩, ⟨0, ⟨[.read 0 0, .write 0 1]⟩⟩, ⟨0, ⟨[.read 0 0]⟩⟩]
    writerFirst l ∧ writerFirst r ∧ SameFutures writerFirst l r ∧
      ¬ ofTrace l ⊨ .si ∧ ¬ ofTrace r ⊨ .si ∧
      siChecker.run l = some ⟨{(0, 0), (0, 1)}, ∅⟩ ∧ siChecker.run r = none ∧
      ¬ Distinguishable .si writerFirst l r := by
  intro l r
  have hl : writerFirst l := by decide +kernel
  have hr : writerFirst r := by decide +kernel
  have hsl : ¬ ofTrace l ⊨ .si := by decide +kernel
  have hsr : ¬ ofTrace r ⊨ .si := by decide +kernel
  refine ⟨hl, hr, ?_, hsl, hsr, rfl, rfl,
    not_distinguishable_of_not_sat (fun _ h => h.differentiated) hsl hsr⟩
  apply sameFutures_writerFirst_of_lastWrite hl hr
  intro k v
  simp [l, r, twoWrites, Txn.lastWrite, Txn.bufAux]

/-- With writer-first continuations, relative exactness fails for `siChecker` on
the class of all writer-first inputs. -/
theorem not_exactRel_writerFirst : ¬ siChecker.ExactRel .si writerFirst writerFirst := by
  obtain ⟨hl, hr, hs, _, _, ha, hb, hd⟩ := writerFirst_counterexample
  intro h
  apply hd (h _ _ hl hr hs ?_)
  rw [ha, hb]
  exact Option.some_ne_none _

/-- These writer-first inputs reach different states. Both have the empty set of
admissible continuations under `noBlindOverwrite`. Thus no such continuation
distinguishes them. -/
theorem writerFirst_empty_futures :
    let l := twoWrites 0 1
    let r := twoWrites 0 2
    writerFirst l ∧ writerFirst r ∧
      (∀ w, ¬ noBlindOverwrite (l ++ w)) ∧ (∀ w, ¬ noBlindOverwrite (r ++ w)) ∧
      SameFutures noBlindOverwrite l r ∧ siChecker.run l ≠ siChecker.run r ∧
      ¬ Distinguishable .si noBlindOverwrite l r := by
  intro l r
  have hl : ¬ noBlindOverwrite l := by decide +kernel
  have hr : ¬ noBlindOverwrite r := by decide +kernel
  have left (w) : ¬ noBlindOverwrite (l ++ w) :=
    fun hw => hl (hw.of_prefix (List.prefix_append l w))
  have right (w) : ¬ noBlindOverwrite (r ++ w) :=
    fun hw => hr (hw.of_prefix (List.prefix_append r w))
  exact ⟨by decide +kernel, by decide +kernel, left, right,
    fun w => iff_of_false (left w) (right w), by decide +kernel, fun ⟨w, hw, _⟩ => left w hw⟩

/-- With `noBlindOverwrite` as the promise for extensions, relative exactness fails
for `siChecker` on the class of all writer-first inputs. -/
theorem not_exactRel_noBlindOverwrite_writerFirst :
    ¬ siChecker.ExactRel .si noBlindOverwrite writerFirst := by
  obtain ⟨hl, hr, _, _, hs, hn, hd⟩ := writerFirst_empty_futures
  exact fun h => hd (h _ _ hl hr hs hn)

end IsolationMonitoring.Optimal.SI.Many
