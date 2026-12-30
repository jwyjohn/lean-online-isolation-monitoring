module

public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Staleness.Basic

/-!
# A bound on the number of versions per key

`NamesBelow.length_versions_le` counts the distinct values of a key in a differentiated
history with bounded names.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal

open History Staleness

/-- If names satisfy `NamesBelow S K V l` and the history is differentiated,
each key has at most `V` versions. -/
theorem NamesBelow.length_versions_le {S K V : ℕ} {l : List (Arrival ℕ ℕ)}
    (hn : NamesBelow S K V l) (hd : (ofTrace l).Differentiated) (k : ℕ) :
    (versions l k).length ≤ V := by
  rw [← List.toFinset_card_of_nodup (versions_nodup hd k)]
  refine (Finset.card_le_card (t := Finset.range V) ?_).trans (Finset.card_range V).le
  intro v hv
  obtain ⟨a, ha, hw⟩ := mem_versions.mp (List.mem_toFinset.mp hv)
  exact Finset.mem_range.mpr (hn.of_lastWrite ha hw).2

end IsolationMonitoring.Optimal
