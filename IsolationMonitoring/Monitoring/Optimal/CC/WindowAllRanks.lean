module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllCuts

/-!
# Positions with equal answers to all prefix tests

A writer position matters only through the tests on its chain. Every
test holds on a prefix. Therefore equal counts of passing tests on one
chain imply equal answers. Store the smaller of the original position
space and the space of counts. `compressed` shows that a list of these
positions preserves every query determined by the answers and the chain.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open Few

variable {K V S B r : ℕ} {ι : Type} [Fintype ι]

/-- Each test on a chain of length `B` holds on a prefix of that chain. -/
def Prefixes (f : Fin (2*S) → Fin B → ι → Prop) :=
  ∀ q i j t, i ≤ j → f q j t → f q i t

/-- The set of tests that pass at position `i` of chain `q`. -/
noncomputable def yes (f : Fin (2*S) → Fin B → ι → Prop)
    (q : Fin (2*S)) (i : Fin B) : Finset ι := by
  classical
  exact Finset.univ.filter (f q i)

/-- Keep the original position if there are at most as many positions as
possible counts. Otherwise keep the number of passing tests. -/
noncomputable def rank (f : Fin (2*S) → Fin B → ι → Prop) (q : Fin (2*S)) (i : Fin B) :
    Fin (min B (Fintype.card ι+1)) :=
  if h : B ≤ Fintype.card ι+1 then ⟨i.val,by rw [min_eq_left h]; exact i.isLt⟩
  else ⟨(yes f q i).card,by
    rw [min_eq_right (le_of_not_ge h)]
    exact Nat.lt_succ_of_le (yes f q i).card_le_univ⟩

private theorem same {f : Fin (2*S) → Fin B → ι → Prop} (hf : Prefixes f) {q i j}
    (h : rank f q i = rank f q j) : ∀ t, f q i t ↔ f q j t := by
  unfold rank at h
  split at h
  · have he : i = j := Fin.ext (congrArg (@Fin.val (min B (Fintype.card ι+1))) h)
    rw [he]
    simp
  have he : (yes f q i).card = (yes f q j).card := congrArg Fin.val h
  have sub {u v} (h : u ≤ v) : yes f q v ⊆ yes f q u := by
    intro t ht
    simp only [yes,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
    exact hf q _ _ _ h ht
  have eq : yes f q i = yes f q j := by
    rcases le_total i j with e | e
    · exact (Finset.eq_of_subset_of_card_le (sub e) he.le).symm
    · exact Finset.eq_of_subset_of_card_le (sub e) he.ge
  intro t
  simpa [yes] using (show t ∈ yes f q i ↔ t ∈ yes f q j by rw [eq])

/-- Let `f` give prefix tests on each writer chain. If
`2*S*min B (Fintype.card ι+1) ≤ V*2^r`, a sequence of length `V` for key `k`
answers every existence query `P` that depends only on the chain and the tests. -/
theorem compressed (a : Layout K V S B) {f : Fin (2*S) → Fin B → ι → Prop}
    (hf : Prefixes f) (hr : 2*S*min B (Fintype.card ι+1) ≤ V*2^r) (k : Fin K) :
    ∃ c : Sequence V r, ∀ P : Fin (2*S) × Fin B → Prop,
      (∀ q i j, (∀ t, f q i t ↔ f q j t) → (P (q,i) ↔ P (q,j))) →
      ((∃ z, Lists c (z.1,rank f z.1 z.2) ∧ P z) ↔
        ∃ z, (∃ v, a (k,v) = some z) ∧ P z) := by
  let b := fun x => (a x).map fun z => (z.1,rank f z.1 z.2)
  obtain ⟨c,hc⟩ := positions b hr k
  refine ⟨c,fun P hp => ⟨?_,?_⟩⟩
  · rintro ⟨⟨q,i⟩,h,hi⟩
    obtain ⟨v,hv⟩ := (hc _).mp h
    obtain ⟨⟨p,j⟩,ha,he⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    exact ⟨_,⟨v,ha⟩,(hp _ i j (same hf he.symm)).mp hi⟩
  · rintro ⟨z,⟨v,hv⟩,hp⟩
    exact ⟨z,(hc _).mpr ⟨v,by simp [b,hv]⟩,hp⟩

end IsolationMonitoring.Optimal.CC.Window.All
