module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.EmptyInput
public import IsolationMonitoring.Monitoring.Staleness.Basic

/-!
# Disjoint staleness windows

If two histories satisfy any level and their ordered windows have no common value,
no common continuation in `Admissible.stale d` can distinguish them.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History Staleness OnlineChecker

variable {d : ℕ} {l r : List (Arrival ℕ ℕ)}

private theorem from_window {p q : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {x : ℕ × ℕ}
    (hf : Fresh d (l ++ (p ++ a :: q))) (hx : x ∈ a.txn.extReads)
    (hn : x.2 ∉ versions (p ++ a :: q) x.1) : x.2 ∈ (versions l x.1).take d := by
  have hm := hf (l ++ p) a ⟨q, by simp⟩ x hx
  rw [show versions (l ++ p) x.1 = versions p x.1 ++ versions l x.1 by
    simp [versions], List.take_append] at hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨c, hc, hw⟩ := mem_versions.mp (List.mem_of_mem_take h)
    exact False.elim (hn (mem_versions.mpr ⟨c, List.mem_append_left _ hc, hw⟩))
  exact List.take_subset_take_left _ (Nat.sub_le _ _) h

/-- For any level, if both histories satisfy the level and their ordered windows
have no common value for any key, no continuation in `Admissible.stale d`
distinguishes the inputs. -/
theorem not_distinguishable_of_disjoint {I : Level} (sl : ofTrace l ⊨ I) (sr : ofTrace r ⊨ I)
    (h : ∀ k v, v ∈ (versions l k).take d → v ∉ (versions r k).take d) :
    ¬ Distinguishable I (Admissible.stale d) l r := by
  rintro ⟨w, hl, hr, hn⟩
  have hw : (ofTrace w).ReadsResolved := by
    apply readsResolved_ofTrace_iff.mpr
    intro a ha x hx
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
    apply mem_versions.mp
    by_contra he
    exact h _ _ (from_window hl.2 hx he) (from_window hr.2 hx he)
  apply hn
  rw [sat_append_iff hl.1.1 (hl.1.of_prefix (List.prefix_append _ _)).readsResolved hw,
    sat_append_iff hr.1.1 (hr.1.of_prefix (List.prefix_append _ _)).readsResolved hw,
    and_iff_right sl, and_iff_right sr]

end IsolationMonitoring.Optimal.CC.Window
