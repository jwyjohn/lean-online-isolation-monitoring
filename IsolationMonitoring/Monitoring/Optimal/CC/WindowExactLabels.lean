module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLower
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactFutures
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactResult
public import IsolationMonitoring.Monitoring.Optimal.Comparison
public import IsolationMonitoring.Monitoring.Optimal.Versions

/-!
# Labels for CC windows and admissible continuations

For inputs in `All.Within d K V S`, one optional value per key and lag determines
the window. The lag is below `min d V` because each key has at most `V` versions.
One more bit per key and value specifies which versions have occurred.

`Query.futures_labels` bounds the number of classes of admissible continuations.
`usesBits_query_futures` compares the reached states of the query checker with
those of any checker correct for CC on all of `Admissible.stale d`.
The additive term does not depend on the session limit.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker Staleness

namespace Query

/-- The cost of one optional value per key and lag below the effective depth. -/
def windowBits (d K V : ℕ) : ℕ := K * min d V * Nat.clog 2 (V + 1)

/-- The cost of one bit per possible version and the ordered windows. -/
def futuresBits (d K V : ℕ) : ℕ := K * V + windowBits d K V

variable {d K V S : ℕ} {l r : List (Arrival ℕ ℕ)}

private def entry (V : ℕ) : Option ℕ → Option (Fin V)
  | none => none
  | some v => if h : v < V then some ⟨v, h⟩ else none

private theorem entry_eq (hn : NamesBelow S K V l) (k i : ℕ) :
    (entry V (versions l k)[i]?).map Fin.val = (versions l k)[i]? := by
  cases he : (versions l k)[i]? with
  | none => rfl
  | some v =>
    obtain ⟨a, ha, hw⟩ := mem_versions.mp (List.mem_of_getElem? he)
    simp [entry, (hn.of_lastWrite ha hw).2]

private def slots (d K V : ℕ) (l : List (Arrival ℕ ℕ)) :
    Slot (min d V) K → Option (Fin V) :=
  fun p => entry V (versions l p.1.val)[p.2.val]?

private theorem slot_bounds (hl : All.Within d K V S l) {k i v : ℕ}
    (he : ((versions l k).take d)[i]? = some v) : k < K ∧ i < min d V := by
  obtain ⟨hi, hv⟩ := get_version he
  obtain ⟨a, ha, hw⟩ := mem_versions.mp (List.mem_of_getElem? hv)
  exact ⟨(hl.2.of_lastWrite ha hw).1, lt_min hi
    ((List.getElem?_eq_some_iff.mp hv).1.trans_le (hl.2.length_versions_le hl.1.1.1 k))⟩

private theorem slots_eq (hl : All.Within d K V S l) (hr : All.Within d K V S r)
    (he : slots d K V l = slots d K V r) : SameWindow d l r := by
  intro k
  apply List.ext_getElem?
  intro i
  by_cases h : k < K ∧ i < min d V
  · have hi := h.2.trans_le (min_le_left _ _)
    rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
      ← entry_eq hl.2, ← entry_eq hr.2]
    exact congrArg (Option.map Fin.val) (congrFun he (⟨k, h.1⟩, ⟨i, h.2⟩))
  exact Option.ext fun _ => iff_of_false (mt (slot_bounds hl) h) (mt (slot_bounds hr) h)

/-- On `All.Within d K V S`, labels of `windowBits d K V` bits determine the ordered
windows. This holds at all depths and name limits. -/
theorem window_labels (d K V S : ℕ) :
    ∃ φ : List (Arrival ℕ ℕ) → Fin (2 ^ windowBits d K V),
      ∀ l r, All.Within d K V S l → All.Within d K V S r → φ l = φ r → SameWindow d l r := by
  obtain ⟨e⟩ : Nonempty ((Slot (min d V) K → Option (Fin V)) ↪ Fin (2 ^ windowBits d K V)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      simpa [Slot, windowBits] using pow_le_two_pow_clog (V + 1) (K * min d V))
  exact ⟨fun l => e (slots d K V l), fun _ _ hl hr he => slots_eq hl hr (e.injective he)⟩

private def used (K V : ℕ) (l : List (Arrival ℕ ℕ)) : Fin K × Fin V → Bool :=
  fun p => decide (p.2.val ∈ versions l p.1.val)

private theorem used_sub (hn : NamesBelow S K V l) (he : used K V l = used K V r)
    {k v : ℕ} (hm : v ∈ versions l k) : v ∈ versions r k := by
  obtain ⟨a, ha, hw⟩ := mem_versions.mp hm
  obtain ⟨hk, hv⟩ := hn.of_lastWrite ha hw
  have h := congrFun he (⟨k, hk⟩, ⟨v, hv⟩)
  exact of_decide_eq_true (h.symm.trans (decide_eq_true hm))

/-- On `All.Within d K V S`, labels of `futuresBits d K V` bits determine all
admissible continuations under `Admissible.stale d`, including those with larger names. -/
theorem futures_labels (d K V S : ℕ) :
    ∃ φ : List (Arrival ℕ ℕ) → Fin (2 ^ futuresBits d K V),
      ∀ l r, All.Within d K V S l → All.Within d K V S r → φ l = φ r →
        SameFutures (Admissible.stale d) l r := by
  obtain ⟨φ, hf⟩ := window_labels d K V S
  obtain ⟨e⟩ : Nonempty (((Fin K × Fin V → Bool) × Fin (2 ^ windowBits d K V)) ↪
      Fin (2 ^ futuresBits d K V)) :=
    Function.Embedding.nonempty_of_card_le (by simp [futuresBits, Nat.pow_add])
  refine ⟨fun l => e (used K V l, φ l), ?_⟩
  intro l r hl hr he
  obtain ⟨hu, hw⟩ := Prod.mk.inj (e.injective he)
  exact (sameFutures_stale_iff hl.1 hr.1).mpr ⟨hf l r hl hr hw,
    fun _ _ => ⟨used_sub hl.2 hu, used_sub hr.2 hu.symm⟩⟩

end Query

variable {d K V S b M : ℕ} {C : OnlineChecker ℕ ℕ}

/-- At any depth and name limits, let `C` monitor CC on all of `Admissible.stale d`.
If `C` uses `b` bits on `All.Within d K V S`, the query checker uses at most
`Query.futuresBits d K V + b` bits on this class. -/
theorem usesBits_query_futures (hm : C.Monitors .cc (Admissible.stale d))
    (hb : C.UsesBits (All.Within d K V S) b) :
    (queryChecker d).UsesBits (All.Within d K V S) (Query.futuresBits d K V + b) := by
  obtain ⟨φ, hf⟩ := Query.futures_labels d K V S
  exact (exactRel_query d).usesBits_add (fun _ h => h.1) φ hf hm hb

/-- Assume `d,V ≥ 2`, positive `K,S` and a cost of futures at most `M` times
`All.lowerBits d K V S`. On `All.Within d K V S`, a code of `b` bits for any checker
correct for CC on all of `Admissible.stale d` gives `(M + 1) * b` bits for the query checker. -/
theorem usesBits_query_futures_factor (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S)
    (hle : Query.futuresBits d K V ≤ M * All.lowerBits d K V S)
    (hm : C.Monitors .cc (Admissible.stale d)) (hb : C.UsesBits (All.Within d K V S) b) :
    (queryChecker d).UsesBits (All.Within d K V S) ((M + 1) * b) := by
  obtain ⟨φ, hf⟩ := Query.futures_labels d K V S
  exact (exactRel_query d).usesBits_factor (fun _ h => h.1) φ hf
    (All.needsBits_lower hd hk hs hv) hle hm hb

end IsolationMonitoring.Optimal.CC.Window
