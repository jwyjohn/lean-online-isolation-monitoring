module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCount
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountColumns

/-!
# The SI front checker when all versions fit in the windows

For `V ≤ d`, the columns determine the ranks. Store one subset of `Fin (2 * d + 1)`
per ordered pair of keys in addition to the windows, session codes and violation flag.
`usesBits_full` bounds the size of an injective code for the reached states.
The executable state and the step do not depend on these codes.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

variable {d K V S : ℕ} {l : List (Arrival ℕ ℕ)} {σ τ : Core ℕ ℕ}

/-- A flag for a violation, the columns with the windows, and the session codes. -/
abbrev FullCode (d K V S : ℕ) :=
  Option (ColumnCode d K V × (Fin S → SessionCode d K))

/-- A table of session codes for one state. Use the ranks from a trace to that state. -/
private def Describes (V : ℕ) (σ : Core ℕ ℕ) (f : Fin S → SessionCode d K) : Prop :=
  ∃ l, SI.Within d K V S l ∧ (checker ℕ ℕ d).run l = some σ ∧
    Records σ (encode d K V 0 (some σ),
      fun k x => ⟨sourceRank l k x, Nat.lt_succ_of_le (sourceRank_le l k x)⟩, f)

private theorem describes_run (hl : SI.Within d K V S l)
    (hs : (checker ℕ ℕ d).run l = some σ) :
    ∃ f : Fin S → SessionCode d K, Describes V σ f := by
  obtain ⟨f, hf⟩ := session_table hl hs
  exact ⟨f, l, hl, hs, hf⟩

private theorem describes_eq {f : Fin S → SessionCode d K} (hv : V ≤ d)
    (hσ : Describes V σ f) (hτ : Describes V τ f)
    (he : columns d K V σ = columns d K V τ) : σ = τ := by
  obtain ⟨l, hl, hs, hσ⟩ := hσ
  obtain ⟨r, hr, ht, hτ⟩ := hτ
  have h := run_spec hl.1.1 hl.1.2
  have h' := run_spec hr.1.1 hr.1.2
  rw [hs] at h
  rw [ht] at h'
  change Inv d l σ at h
  change Inv d r τ at h'
  have hw := columns_encode h h' hs ht he
  have he' : (fun k x => (⟨sourceRank l k x, Nat.lt_succ_of_le (sourceRank_le l k x)⟩ :
      Fin (K * (d - 1) + 1))) = (fun (k : Fin K) (x : Source d K) =>
        ⟨sourceRank r k x, Nat.lt_succ_of_le (sourceRank_le r k x)⟩) :=
    funext fun k => funext fun x => Fin.ext (columns_rank hv hl hr h h' hs ht he k x)
  rw [hw, he'] at hσ
  exact hσ.eq hτ hl hr hs ht

/-- With all versions in the windows, no separate ranks occur in the code. -/
theorem fullCode_inj (d K V S : ℕ) (hv : V ≤ d) :
    ∃ f : Option (Core ℕ ℕ) → FullCode d K V S, ∀ l r,
      SI.Within d K V S l → SI.Within d K V S r →
      f ((checker ℕ ℕ d).run l) = f ((checker ℕ ℕ d).run r) →
        (checker ℕ ℕ d).run l = (checker ℕ ℕ d).run r := by
  classical
  let f (σ : Core ℕ ℕ) :=
    if h : ∃ g : Fin S → SessionCode d K, Describes V σ g then h.choose else fun _ => none
  have spec {l σ} (hl : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ) :
      Describes V σ (f σ) := by
    simp only [f, dite_eq_left (describes_run hl hs)]
    exact (describes_run hl hs).choose_spec
  refine ⟨fun o => o.map fun σ => (columns d K V σ, f σ), fun l r hl hr he => ?_⟩
  cases hs : (checker ℕ ℕ d).run l <;> cases ht : (checker ℕ ℕ d).run r <;> rw [hs, ht] at he
  · cases he
  · cases he
  · obtain ⟨hw, hf⟩ := Prod.mk.inj (Option.some.inj he)
    exact congrArg some (describes_eq hv (spec hl hs) (hf.symm ▸ spec hr ht) hw)

/-- The bound in bits for windows that contain all versions. -/
def fullBits (d K V S : ℕ) : ℕ :=
  K * d * Nat.clog 2 (V + 1) + (K * K) * (2 * d + 1) + S * sessionBits d K + 1

private theorem full_card (d K V S : ℕ) :
    Fintype.card (FullCode d K V S) ≤ 2 ^ fullBits d K V S := by
  have hw : (V + 1) ^ (K * d) ≤ 2 ^ (K * d * Nat.clog 2 (V + 1)) := by
    rw [Nat.mul_comm (K * d), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have hs : Fintype.card (Fin S → SessionCode d K) ≤ 2 ^ (S * sessionBits d K) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.mul_comm S, Nat.pow_mul]
    exact Nat.pow_le_pow_left (session_card d K) _
  unfold FullCode ColumnCode fullBits
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Nat.pow_succ, Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  rw [Nat.pow_add, Nat.pow_add]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) hs
  · simpa using hw
  · simp [← Nat.pow_mul, Nat.mul_comm]

/-- For `V ≤ d`, the code uses one set of positions per ordered pair of keys.
The bound applies on the full class with no blind overwrite and the given limits. -/
theorem usesBits_full (d K V S : ℕ) (hv : V ≤ d) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S) (fullBits d K V S) := by
  have h := full_card d K V S
  rw [← Fintype.card_fin (2 ^ _)] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨f, hf⟩ := fullCode_inj d K V S hv
  exact ⟨fun σ => e (f σ), fun l r hl hr he => hf l r hl hr (e.injective he)⟩

end IsolationMonitoring.SI.Front
