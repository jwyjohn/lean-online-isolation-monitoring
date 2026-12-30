module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewCode
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewSparse

/-!
# Bit count with a separate layout for each key

Give the live writers chains of length `L`. For each key, give all its writers
chains of length `B`. Store only the live layout, the window values and the data
of `KeyCode` for each key. The two lengths can differ by a factor of up to `2^h`.

`usesBits_sparse` gives a code for the original window checker on inputs in
`Admissible.stale d` with the stated name limits.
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
  have ht := sim_run hd hw
  rw [hs] at ht
  obtain ⟨g,he⟩ : ∃ g, checker.run l = some g := by
    cases he : checker.run l with
    | none => rw [he] at ht; exact False.elim ht
    | some g => exact ⟨_,rfl⟩
  rw [he,Sim] at ht
  have hf := fits_run hw hn hs
  obtain ⟨hsat,hg⟩ := (ManyKeys.run_spec hw.1).2 g he
  have hc := (sat_iff_acyclic le_rfl).mp hsat
  obtain ⟨a,ha⟩ := place (live_bounds hn hf) (live_unique hf) hL hN
  have key := exists_key hg hc hn hf ha hb hV hl
  refine ⟨(value V σ,a,fun k => (key k).choose),hf,rfl,?_⟩
  intro p r t x j hp hj
  have mem {p : Slot d K} {x} (e : version V σ p = some x) :
      x ∈ σ.cells.image Prod.fst := by
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp e
    exact Finset.mem_image.mpr ⟨_,mem_value hw,rfl⟩
  have hrow : keep (σ.cells.image Prod.fst) j = true := by
    cases r with
    | inl s => obtain rfl : Sum.inl s.val = j := Option.some.inj hj; rfl
    | inr q =>
      obtain ⟨y,hq,rfl⟩ := Option.map_eq_some_iff.mp hj
      exact decide_eq_true (mem hq)
  rw [ht.2,and_iff_right hrow,and_iff_right (mem hp)]
  refine (key (t.getD p.1)).choose_spec p r t x j rfl hp hj
    ((hg.vers x).mp (ht.1.subset he (mem hp))) ?_
  rintro y rfl
  exact (hg.vers y).mp (ht.1.subset he (of_decide_eq_true hrow))

private theorem unique_sparse {c : SparseCode d K V S L B h}
    (h : Represents c σ) (h' : Represents c τ) : σ = τ := by
  obtain ⟨hf,he,hp⟩ := h
  obtain ⟨hf',he',hp'⟩ := h'
  have hv := he.symm.trans he'
  have ev : @version d K V σ = @version d K V τ := by funext p; simp [version,hv]
  have ei : @index d K S V σ = @index d K S V τ := by
    funext i
    cases i <;> simp [index,ev]
  apply encode_inj hf hf'
  refine Prod.ext hv ?_
  funext ⟨r,p,t⟩
  cases h₁ : version V σ p with
  | none => simp [encode,← ev,h₁]
  | some x =>
    cases h₂ : index V σ r with
    | none => simp [encode,← ei,h₂]
    | some j =>
      have eq := (hp p r t x j h₁ h₂).trans
        (hp' p r t x j (by rw [← ev,h₁]) (by rw [← ei,h₂])).symm
      simp [encode,← ev,← ei,h₁,h₂,eq]

private theorem key_card (S B h : ℕ) :
    Fintype.card (KeyCode S B h) = 2 ^ (3*(2*S)*(2*S)*B*(h+2) + 2*S*B*(S+1)) := by
  simp only [KeyCode,Packed,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_set,Fintype.card_option,Fintype.card_fin,← Nat.pow_mul,← Nat.pow_add]
  congr 1
  ring

private local instance finiteKeyCode (S B h : ℕ) : Fintype (KeyCode S B h) := inferInstance

private theorem sparse_card (d K V S L B h : ℕ) :
    Fintype.card (Option (SparseCode d K V S L B h)) ≤ 2 ^ sparseBits d K V S L B h := by
  have pow (n m : ℕ) : n ^ m ≤ 2 ^ (m * Nat.clog 2 n) := by
    rw [Nat.mul_comm m,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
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
