module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllPaths

/-!
# Bit cost of the shared order

`usesBits_shared` bounds the space of the window checker on `Admissible.stale d`
with `NamesBelow S K V`. It uses positive lengths `L,B` for the live writers and
all writers, respectively. Assume `K*d ≤ S*L`, `K*V ≤ S*B`, `B ≤ L*2^h` and
`2*S*min B (S+3*(K*d)+1) ≤ V*2^r`. Each key needs `V*(r+2)` bits in addition to the shared
tables, the live layout and the window values.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open Few

variable {d K V S L B h r : ℕ} {σ τ : State}

/-- The window values and the data for all marks. -/
abbrev Code (d K V S L B h r : ℕ) :=
  (Slot d K → Option (Fin V)) × Marks d K V S L B h r

/-- Bits for window values, live positions, writer lists, three tables,
session lengths and rejection. -/
def sharedBits (d K V S L B h r : ℕ) :=
  K*d * Nat.clog 2 (V+1) + K*d * Nat.clog 2 (2*S*L+1) + K*V*(r+2) +
    3*(2*S)*(2*S)*L*(h+2) + S*(2*S) * Nat.clog 2 (B+1) + 1

private def Represents (c : Code d K V S L B h r) (σ : State) : Prop :=
  Fits d K V S σ ∧ c.1 = value V σ ∧
    ∀ (p : Slot d K) (i : Address d K S) (t : Option (Fin K)) x j,
      version V σ p = some x → index V σ i = some j →
      ((j,x,t.map Fin.val) ∈ σ.paths ↔ Marked c.2 p i t)

private theorem unique {c : Code d K V S L B h r} (h : Represents c σ)
    (h' : Represents c τ) : σ = τ :=
  eq_of_marks h.1 h'.1 (h.2.1.symm.trans h'.2.1) fun p i t x j hv hi hv' hi' =>
    (h.2.2 p i t x j hv hi).trans (h'.2.2 p i t x j hv' hi').symm

private local instance finiteTable (S L h : ℕ) : Fintype (Table S L h) := inferInstance

private local instance finiteMarks (d K V S L B h r : ℕ) :
    Fintype (Marks d K V S L B h r) := inferInstance

private theorem size (d K V S L B h r : ℕ) :
    Fintype.card (Option (Code d K V S L B h r)) ≤ 2 ^ sharedBits d K V S L B h r := by
  have pow := pow_le_two_pow_clog
  unfold sharedBits
  rw [Fintype.card_option,Nat.pow_succ,Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  simp only [Code,Marks,Slot,Layout,Sequence,Table,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option,Fintype.card_set,Fintype.card_bool,Fintype.card_fin,← Nat.pow_mul,
    ← Nat.pow_add]
  refine (Nat.mul_le_mul (pow _ _) (Nat.mul_le_mul (pow _ _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow _ _)))))).trans ?_
  simp only [← Nat.pow_add]
  apply le_of_eq
  congr 1
  ring

/-- Take positive `L,B` with `K*d ≤ S*L`, `K*V ≤ S*B`, `B ≤ L*2^h` and
`2*S*min B (S+3*(K*d)+1) ≤ V*2^r`. The window checker uses at most `sharedBits d K V S L B h r`
bits on `Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_shared (d K V S L B h r : ℕ)
    (hL : 0 < L) (hN : K*d ≤ S*L) (hB : 0 < B) (hV : K*V ≤ S*B)
    (hh : B ≤ L*2^h) (hr : 2*S*min B (S+3*(K*d)+1) ≤ V*2^r) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (sharedBits d K V S L B h r) := by
  apply usesBits_of_decodes Represents (size d K V S L B h r) _ unique
  intro l σ hd hw hn hs
  obtain ⟨c,hc⟩ := exists_marks hd hw hn hs hL hN hB hV hh hr
  exact ⟨(value V σ,c),fits_run hw hn hs,rfl,hc⟩

end IsolationMonitoring.Optimal.CC.Window.All
