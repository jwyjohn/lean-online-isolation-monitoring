module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewCode
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewSparse

/-!
# Bit count with a separate layout for each key

Give the live writers chains of length `L`. For each key, give all its writers
chains of length `B`. Store only the live layout, the window values and the data
of `KeyCode` for each key. Take `L,B > 0`, `K*d ≤ S*L`, `V ≤ S*B` and `L ≤ B*2^h`.

`usesBits_sparse` gives a code for the original window checker on inputs in
`Admissible.stale d` with `NamesBelow S K V`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys

variable {d K V S L B h : ℕ} {σ τ : State} {l : List (Arrival ℕ ℕ)}

/-- A table of window values, a layout of live writers and one code per key. -/
abbrev SparseCode (d K V S L B h : ℕ) :=
  (Slot d K → Option (Fin V)) × Layout K d S L × (Fin K → KeyCode S B h)

/-- The bits for the window values, the live layout, the codes for the keys and rejection. -/
def sparseBits (d K V S L B h : ℕ) :=
  K*d * Nat.clog 2 (V+1) + K*d * Nat.clog 2 (2*S*L+1) +
    K * (3*(2*S)*(2*S)*B*(h+2) + 2*S*B*(S+1)) + 1

private def Represents (c : SparseCode d K V S L B h) (σ : State) : Prop :=
  Fits d K V S σ ∧ c.1 = value V σ ∧
    ∀ (p : Slot d K) (r : Address d K S) (t : Option (Fin K)) x j,
      version V σ p = some x → index V σ r = some j →
      ((j,x,t.map Fin.val) ∈ σ.paths ↔ Recorded c.2.1 (c.2.2 (t.getD p.1)) p r t.isNone)

private theorem exists_sparse (hd : 2 ≤ d) (hw : Admissible.stale d l) (hn : NamesBelow S K V l)
    (hs : (windowChecker d).run l = some σ) (hL : 0 < L) (hN : K*d ≤ S*L)
    (hb : 0 < B) (hV : V ≤ S*B) (hl : L ≤ B*2^h) :
    ∃ c : SparseCode d K V S L B h, Represents c σ := by
  obtain ⟨g,hg,hr,ht⟩ := Observe.graph hd hw hs
  have hf := fits_run hw hn hs
  obtain ⟨a,ha⟩ := place (live_bounds hn hf) (live_unique hf) hL hN
  have key := exists_key hg.live.inv hg.live.acyclic hn hf ha hb hV hl
  refine ⟨(value V σ,a,fun k => (key k).choose),hf,rfl,?_⟩
  intro p r t x j hp hj
  obtain ⟨hx,hy,eq⟩ := mark_at hg hr ht hp hj
  exact (eq _).trans ((key (t.getD p.1)).choose_spec p r t x j rfl hp hj hx hy)

private theorem unique_sparse {c : SparseCode d K V S L B h}
    (h : Represents c σ) (h' : Represents c τ) : σ = τ :=
  All.eq_of_marks h.1 h'.1 (h.2.1.symm.trans h'.2.1) fun p i t x j hv hi hv' hi' =>
    (h.2.2 p i t x j hv hi).trans (h'.2.2 p i t x j hv' hi').symm

private theorem key_card (S B h : ℕ) :
    Fintype.card (KeyCode S B h) = 2 ^ (3*(2*S)*(2*S)*B*(h+2) + 2*S*B*(S+1)) := by
  simp only [KeyCode,Packed,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_set,Fintype.card_option,Fintype.card_fin,← Nat.pow_mul,← Nat.pow_add]
  congr 1
  ring

private local instance finiteKeyCode (S B h : ℕ) : Fintype (KeyCode S B h) := inferInstance

private theorem sparse_card (d K V S L B h : ℕ) :
    Fintype.card (Option (SparseCode d K V S L B h)) ≤ 2 ^ sparseBits d K V S L B h := by
  have pow := pow_le_two_pow_clog
  unfold sparseBits
  rw [Fintype.card_option,Nat.pow_succ,Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  unfold SparseCode
  rw [Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fun (α := Fin K) (β := KeyCode S B h),key_card]
  simp only [Slot,Layout,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,← Nat.pow_mul]
  rw [Nat.mul_comm _ K,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc ((V+1)^_)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (pow _ _) (pow _ _))

/-- Assume positive lengths `L,B`, `K*d ≤ S*L`, `V ≤ S*B` and `L ≤ B*2^h`.
The window checker uses at most `sparseBits d K V S L B h` bits on the inputs in
`Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_sparse (d K V S L B h : ℕ) (hL : 0 < L) (hN : K*d ≤ S*L)
    (hb : 0 < B) (hV : V ≤ S*B) (hl : L ≤ B*2^h) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (sparseBits d K V S L B h) :=
  usesBits_of_decodes Represents (sparse_card d K V S L B h)
    (fun hd hw hn hs => exists_sparse hd hw hn hs hL hN hb hV hl) unique_sparse

end IsolationMonitoring.Optimal.CC.Window.Few
