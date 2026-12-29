module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.CC.Exact
public import IsolationMonitoring.Monitoring.Optimal.SI.ChainUnique

/-!
# Exact states for Snapshot Isolation and Serializability with one key

With one key, Snapshot Isolation and Serializability are the same level.
Lost update separates them from Causal Consistency.

* `Chain.exact_noLateWriter`, `Chain.exact_si` and `Chain.exact_ser` compare the chain checker
  with all checkers correct on the larger set `Admissible.noLateWriter`.
  The type of values must be infinite. The proof uses the probes of `Chain.Agree`.
* `Chain.run_eq_iff` characterizes equality of states by the verdicts of common continuations.
* `Chain.ncard_le`, `Chain.isLeast_ncard` and `Chain.usesBits` compare the checker with
  checkers correct on the larger set `Admissible.noLateWriter`. The bounds count the states
  that the checker reaches on the specified inputs. A bound of `b` bits permits at most
  `2 ^ b` such states. The minimum compares checkers with finite image on these inputs.
* `Chain.exactRel_writerFirst` and `Chain.run_eq_iff_writerFirst` use the bridge
  `OnlineChecker.Exact.exactRel_writerFirst` for inputs with the same admissible continuations.
* `Chain.lostUpdate_levels` gives the verdicts for lost update.
-/

@[expose] public section

namespace IsolationMonitoring.Chain

open History OnlineChecker

variable {ν : Type} [DecidableEq ν] {I : Level} {l k : List (Arrival Unit ν)}

/-- On inputs without a late writer, the chain checker monitors SI and SER. -/
theorem monitors (hI : .si ≤ I) : (chainChecker ν).Monitors I Admissible.noLateWriter :=
  fun l hl => ⟨fun hv => ((monitors_ser l hl).mp hv).mono (Level.le_ser I),
    fun hs => (monitors_si l hl).mpr (hs.mono hI)⟩

/-- The chain checker monitors both levels on writer-first inputs. -/
theorem monitors_writerFirst (hI : .si ≤ I) :
    (chainChecker ν).Monitors I Admissible.writerFirst :=
  (monitors hI).mono fun _ hl => hl.noLateWriter

section Exact

variable [Infinite ν]

/-- Assume infinitely many values. Different states require a common admissible continuation
with different verdicts.
This compares the chain checker with all checkers correct on the larger set
`Admissible.noLateWriter`. The bridge `OnlineChecker.Exact.exactRel_writerFirst` gives the
result for writer-first inputs with the same admissible continuations. -/
theorem exact_noLateWriter (hI : .si ≤ I) :
    (chainChecker ν).Exact I Admissible.noLateWriter Admissible.noLateWriter := by
  refine exact_of_run_eq fun l k hl hk hn => ?_
  have test : ∀ w, Admissible.noLateWriter (l ++ w) → Admissible.noLateWriter (k ++ w) →
      ((chainChecker ν).verdictAfter (l ++ w) = true ↔
        (chainChecker ν).verdictAfter (k ++ w) = true) := by
    intro w hw hw'
    rw [monitors hI _ hw, monitors hI _ hw']
    exact by_contra fun h => hn ⟨w, hw, hw', h⟩
  have he : (chainChecker ν).verdictAfter l = true ↔ (chainChecker ν).verdictAfter k = true := by
    simpa using test [] (by simpa using hl) (by simpa using hk)
  rw [verdictAfter_eq_true_iff, verdictAfter_eq_true_iff] at he
  cases hs : (chainChecker ν).run l with
  | none =>
    cases ht : (chainChecker ν).run k with
    | none => rfl
    | some τ =>
      obtain ⟨σ, hr⟩ := he.mpr ⟨τ, ht⟩
      rw [hs] at hr
      cases hr
  | some σ =>
    obtain ⟨τ, ht⟩ := he.mp ⟨σ, hs⟩
    have h : Agree l k σ τ := ⟨hl, hk, hs, ht, test⟩
    rw [ht, h.eq]

/-- Assume infinitely many values. For Snapshot Isolation, the chain checker is exact among
checkers correct on the larger set `Admissible.noLateWriter`. The bridge for writer-first
inputs is `OnlineChecker.Exact.exactRel_writerFirst`. -/
theorem exact_si :
    (chainChecker ν).Exact .si Admissible.noLateWriter Admissible.noLateWriter :=
  exact_noLateWriter le_rfl

/-- Assume infinitely many values. For Serializability, the chain checker is exact among
checkers correct on the larger set `Admissible.noLateWriter`. The bridge for writer-first
inputs is `OnlineChecker.Exact.exactRel_writerFirst`. -/
theorem exact_ser :
    (chainChecker ν).Exact .ser Admissible.noLateWriter Admissible.noLateWriter :=
  exact_noLateWriter (Level.le_ser .si)

/-- Assume infinitely many values. For two inputs without a late writer, states are equal
exactly when no common admissible continuation distinguishes the inputs. The comparison
uses checkers correct on the larger set `Admissible.noLateWriter`.
The bridge is `OnlineChecker.Exact.exactRel_writerFirst`. -/
theorem run_eq_iff (hI : .si ≤ I) (hl : Admissible.noLateWriter l)
    (hk : Admissible.noLateWriter k) :
    (chainChecker ν).run l = (chainChecker ν).run k ↔
      ¬ Distinguishable I Admissible.noLateWriter l k :=
  (exact_noLateWriter hI).run_eq_iff (monitors hI) hl hk

/-- Assume infinitely many values. On each set of admissible inputs, the chain checker reaches
at most as many states as a comparison checker with finite image on this set. The comparison
requires correctness on the larger set `Admissible.noLateWriter`. The bridge is
`OnlineChecker.Exact.exactRel_writerFirst`. -/
theorem ncard_le (hI : .si ≤ I) {C : OnlineChecker Unit ν}
    (hm : C.Monitors I Admissible.noLateWriter) {Q : Set (List (Arrival Unit ν))}
    (hQ : ∀ l ∈ Q, Admissible.noLateWriter l) (hfin : (C.run '' Q).Finite) :
    ((chainChecker ν).run '' Q).ncard ≤ (C.run '' Q).ncard :=
  (exact_noLateWriter hI).ncard_le hm hQ hfin

/-- Assume infinitely many values and a finite image of the chain checker on `Q`.
For SI or SER, the chain checker reaches the fewest states on `Q` among checkers with
finite image on `Q` that are correct on the larger set `Admissible.noLateWriter`.
Each input in `Q` must be in that set. The bridge is
`OnlineChecker.Exact.exactRel_writerFirst`. -/
theorem isLeast_ncard (hI : .si ≤ I) {Q : Set (List (Arrival Unit ν))}
    (hQ : ∀ l ∈ Q, Admissible.noLateWriter l) (hfin : ((chainChecker ν).run '' Q).Finite) :
    IsLeast {n | ∃ D : OnlineChecker Unit ν, D.Monitors I Admissible.noLateWriter ∧
      (D.run '' Q).Finite ∧ (D.run '' Q).ncard = n} ((chainChecker ν).run '' Q).ncard :=
  (exact_noLateWriter hI).isLeast_ncard (monitors hI) hQ hfin

/-- Assume infinitely many values. The chain checker meets each bit bound on admissible inputs
that a checker correct on the larger set `Admissible.noLateWriter` meets. The bridge is
`OnlineChecker.Exact.exactRel_writerFirst`. -/
theorem usesBits (hI : .si ≤ I) {C : OnlineChecker Unit ν}
    (hm : C.Monitors I Admissible.noLateWriter) {Q : List (Arrival Unit ν) → Prop}
    (hQ : ∀ l, Q l → Admissible.noLateWriter l) {b : ℕ} (hb : C.UsesBits Q b) :
    (chainChecker ν).UsesBits Q b :=
  (exact_noLateWriter hI).usesBits hm hQ hb

/-- Assume infinitely many values. For writer-first inputs with the same admissible
continuations, different states require different verdicts on some common writer-first
continuation. The bridge
`OnlineChecker.Exact.exactRel_writerFirst` transfers the comparison with checkers correct on
the larger set `Admissible.noLateWriter` to checkers correct on writer-first inputs. -/
theorem exactRel_writerFirst (hI : .si ≤ I) :
    (chainChecker ν).ExactRel I Admissible.writerFirst Admissible.writerFirst :=
  (exact_noLateWriter hI).exactRel_writerFirst

/-- Assume infinitely many values. For writer-first inputs with the same admissible
continuations, equal states are equivalent to the absence of a distinguishing writer-first
continuation. This follows from the comparison with checkers correct on the larger set
`Admissible.noLateWriter` by
`OnlineChecker.Exact.exactRel_writerFirst`. -/
theorem run_eq_iff_writerFirst (hI : .si ≤ I) (hl : Admissible.writerFirst l)
    (hk : Admissible.writerFirst k) (hs : SameFutures Admissible.writerFirst l k) :
    (chainChecker ν).run l = (chainChecker ν).run k ↔
      ¬ Distinguishable I Admissible.writerFirst l k :=
  (exactRel_writerFirst hI).run_eq_iff (monitors_writerFirst hI) hl hk hs

end Exact

open Optimal.CC.OneKey (lostUpdate)

/-- With one key, Snapshot Isolation and Serializability are the same level.
Lost update separates them from Causal Consistency. The chain checker rejects this input. -/
theorem lostUpdate_levels :
    Admissible.writerFirst lostUpdate ∧ ofTrace lostUpdate ⊨ .cc ∧
      ¬ ofTrace lostUpdate ⊨ .si ∧ ¬ ofTrace lostUpdate ⊨ .ser ∧
        (chainChecker ℕ).verdictAfter lostUpdate = false := by
  have ha : Admissible.writerFirst lostUpdate := by decide +kernel
  have hn : ¬ ofTrace lostUpdate ⊨ .si := by decide +kernel
  exact ⟨ha, by decide +kernel, hn, fun hs => hn (si_of_ser hs),
    monitors_si.complete _ ha.noLateWriter hn⟩

end IsolationMonitoring.Chain
