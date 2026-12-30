module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewRange
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# A shared order for the writers of all keys

Use one layout for all writers, including those outside the window.
For each key, sort the occupied positions and omit the value names.
For each live version, store a prefix length on each chain of writers.
Use the order of the live versions to compress the sequence of lengths.

`positions` gives the positions of the writers of each key.
`paths` represents an ordered relation from all writers to live writers.
Both use the same code for a monotone sequence.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open History ManyKeys Few

variable {K V S L B d h r n : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State}

/-- A low part of `h` bits at each index and the range of the high parts
after addition of the index. -/
abbrev Sequence (n h : ℕ) := (Fin n → Fin (2^h)) × Set (Fin (2*n))

/-- A strictly increasing function with the stored range supplies the high parts.
At index `i`, the high and low parts give `x`. -/
def Entry (c : Sequence n h) (i : Fin n) (x : ℕ) : Prop :=
  ∃ f : Fin n → Fin (2*n), StrictMono f ∧ Set.range f = c.2 ∧
    2^h * ((f i).val - i.val) + (c.1 i).val = x

/-- A monotone sequence of `n` numbers at most `n*2^h` has a code that gives
exactly the number at each index. -/
theorem sequence (a : Fin n → ℕ) (hm : Monotone a) (hb : ∀ i, a i ≤ n*2^h) :
    ∃ c : Sequence n h, ∀ i x, Entry c i x ↔ a i = x := by
  have high (i : Fin n) : a i / 2^h ≤ n :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hb i)
  let f (i : Fin n) : Fin (2*n) := ⟨i.val + a i / 2^h, by have := high i; omega⟩
  have hf : StrictMono f := fun i j hij =>
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right (hm hij.le)))
  let low (i : Fin n) : Fin (2^h) := ⟨a i % 2^h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have eq (i : Fin n) : 2^h * ((f i).val - i.val) + (low i).val = a i := by
    simp only [f,low,Nat.add_sub_cancel_left,Nat.div_add_mod]
  refine ⟨(low,Set.range f),fun i x => ⟨?_,fun e => ⟨f,hf,rfl,(eq i).trans e⟩⟩⟩
  rintro ⟨g,hg,he,ht⟩
  obtain rfl := (hg.range_inj_of_wellFoundedLT hf).mp he
  exact (eq i).symm.trans ht

/-- The code for a key lists position `z`. Zero denotes an unused value. -/
def Lists (c : Sequence V r) (z : Fin (2*S) × Fin B) : Prop :=
  ∃ i, Entry c i ((finProdFinEquiv z).val + 1)

/-- If `2*S*B ≤ V*2^r`, then for each key of a layout of length `B` there
is a sequence code for the set of positions of that key. -/
theorem positions (a : Layout K V S B) (hr : 2*S*B ≤ V*2^r) (k : Fin K) :
    ∃ c : Sequence V r, ∀ z : Fin (2*S) × Fin B, Lists c z ↔ ∃ v, a (k,v) = some z := by
  let f (v : Fin V) := match a (k,v) with
    | none => 0
    | some z => (finProdFinEquiv z).val + 1
  have hb (v) : f v ≤ V*2^r := by
    unfold f
    split
    · exact Nat.zero_le _
    next z _ => exact (finProdFinEquiv z).isLt.trans_le hr
  obtain ⟨c,hc⟩ := sequence _ (Tuple.monotone_sort f) (fun i => hb _)
  refine ⟨c,fun z => ?_⟩
  simp only [Lists,hc,Function.comp_apply]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨Tuple.sort f i,?_⟩
    unfold f at hi
    split at hi
    · omega
    next w hw =>
      have : w = z := finProdFinEquiv.injective (Fin.ext (Nat.succ.inj hi))
      exact hw.trans (congrArg some this)
  · rintro ⟨v,hv⟩
    obtain ⟨i,rfl⟩ := (Tuple.sort f).surjective v
    exact ⟨i,by unfold f; rw [hv]⟩

/-- A table of prefix lengths, one sequence per pair of chains. -/
abbrev Table (S L h : ℕ) := Fin (2*S) × Fin (2*S) → Sequence L h

/-- The prefix at the position of `p` on a live chain contains writer position `z`. -/
def InCut (a : Layout K d S L) (c : Table S L h) (z : Fin (2*S) × Fin B)
    (p : Slot d K) : Prop :=
  ∃ q j, Located a (p.1.val,p.2.val) q j ∧
    ∃ x, Entry (c (z.1,q)) j x ∧ z.2.val < x

/-- Suppose the writers and live writers have layouts in session order with
lengths `B,L` and `B ≤ L*2^h`. For any ordered relation `R`, a table gives
exactly `R` from each occupied writer position to each live writer. -/
theorem paths {a : Layout K d S L} {b : Layout K V S B} {R : TxnId → TxnId → Prop}
    (ha : Placed l (LiveWriter l σ) a) (hb : Placed l (Writer (ofTrace l)) b)
    (hr : Ordered l R) (hl : B ≤ L*2^h) :
    ∃ c : Table S L h, ∀ (p : Slot d K) u i j t, LiveWriter l σ (p.1.val,p.2.val) u →
      At (Writer (ofTrace l)) b i j t → (InCut a c (i,j) p ↔ R t u) := by
  have exists_seq (i q) : ∃ c : Sequence L h, ∀ j k t u,
      At (Writer (ofTrace l)) b i j t → At (LiveWriter l σ) a q k u →
      ((∃ x, Entry c k x ∧ j.val < x) ↔ R t u) := by
    obtain ⟨f,hm,ht,he⟩ := cuts hb ha hr i q
    obtain ⟨c,hc⟩ := sequence f hm (fun k => (ht k).trans hl)
    exact ⟨c,fun j k t u hj hk => by simpa [hc] using he j k t u hj hk⟩
  refine ⟨fun z => (exists_seq z.1 z.2).choose,?_⟩
  intro p u i j t hu ht
  constructor
  · rintro ⟨q,k,hk,hx⟩
    exact ((exists_seq i q).choose_spec j k t u ht ⟨_,hk,hu⟩).mp hx
  · intro he
    obtain ⟨q,k,hk⟩ := (ha.used _).mpr ⟨u,hu⟩
    exact ⟨q,k,hk,((exists_seq i q).choose_spec j k t u ht ⟨_,hk,hu⟩).mpr he⟩

end IsolationMonitoring.Optimal.CC.Window.All
