module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewChains

/-!
# Prefix lengths for two chains of different lengths

Let the length limits be `L` for the sources and `B` for the targets.
Suppose `L ≤ B * 2^h`. Store the low `h` bits of each prefix length.
The high parts form a sequence of at most `B` steps with values at most `B`.
Store the range of the high parts after adding the position to each part.

`exists_packed` uses these codes for two layouts in session order and any
relation that satisfies `Ordered l`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys

variable {K V S B L h K' V' : ℕ} {l : List (Arrival ℕ ℕ)}
  {W W' : Version → TxnId → Prop} {a : Layout K V S L} {a' : Layout K' V' S B}
  {R : TxnId → TxnId → Prop}

/-- Each ordered pair of chains has a low part at each target and a set of
positions below `2*B` for all the high parts. -/
abbrev Packed (S B h : ℕ) :=
  Fin (2*S) × Fin (2*S) → (Fin B → Fin (2^h)) × Set (Fin (2*B))

/-- The source named by `x` lies in the prefix for target position `z`.
Subtract the position from the high part before combining it with the low part. -/
def Linked (a : Layout K V S L) (b : Packed S B h) (x : Version) (z : Fin (2*S) × Fin B) :
    Prop :=
  ∃ p i, Located a x p i ∧ ∃ f : Fin B → Fin (2*B),
    StrictMono f ∧ Set.range f = (b (p,z.1)).2 ∧
      i.val < 2^h * ((f z.2).val - z.2.val) + ((b (p,z.1)).1 z.2).val

/-- Given two layouts in session order and a relation that satisfies `Ordered l`,
suppose `L ≤ B * 2^h`. A code with `B*(h+2)` bits per ordered pair of chains
represents the relation at all occupied source and target positions. -/
theorem exists_packed (ha : Placed l W a) (ha' : Placed l W' a')
    (hr : Ordered l R) (hl : L ≤ B * 2^h) :
    ∃ b : Packed S B h, ∀ x u q j z, W x u → At W' a' q j z →
      (Linked a b x (q,j) ↔ R u z) := by
  let c (p q : Fin (2*S)) := (cuts ha ha' hr p q).choose
  have high (p q : Fin (2*S)) (j : Fin B) : c p q j / 2^h ≤ B := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact ((cuts ha ha' hr p q).choose_spec.2.1 j).trans hl
  let f (p q : Fin (2*S)) (j : Fin B) : Fin (2*B) :=
    ⟨j.val + c p q j / 2^h,by have := high p q j; omega⟩
  have hf (p q) : StrictMono (f p q) := by
    intro i j hij
    exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right
      ((cuts ha ha' hr p q).choose_spec.1 hij.le)))
  let low (p q : Fin (2*S)) (j : Fin B) : Fin (2^h) :=
    ⟨c p q j % 2^h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have eq (p q) (j : Fin B) :
      2^h * ((f p q j).val - j.val) + (low p q j).val = c p q j := by
    simp only [f,low,Nat.add_sub_cancel_left,Nat.div_add_mod]
  refine ⟨fun z => (low z.1 z.2,Set.range (f z.1 z.2)),?_⟩
  intro x u q j z hx hz
  constructor
  · rintro ⟨p,i,hi,g,hg,he,ht⟩
    obtain rfl := (hg.range_inj_of_wellFoundedLT (hf p q)).mp he
    rw [eq] at ht
    exact ((cuts ha ha' hr p q).choose_spec.2.2 i j u z ⟨x,hi,hx⟩ hz).mp ht
  · intro he
    obtain ⟨p,i,hi⟩ := (ha.used x).mpr ⟨u,hx⟩
    refine ⟨p,i,hi,f p q,hf p q,rfl,?_⟩
    rw [eq]
    exact ((cuts ha ha' hr p q).choose_spec.2.2 i j u z ⟨x,hi,hx⟩ hz).mpr he

end IsolationMonitoring.Optimal.CC.Window.Few
