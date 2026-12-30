module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOne

/-!
# A code with one value per session on a single key

Store the window values and one optional maximum per session. A table gives
the order from each live version to all possible maxima. At each version
row the maximum is that version. On inputs in `Admissible.stale d` with
`NamesBelow S 1 V`, `usesBits_one` gives `(d+S)*Nat.clog 2 (V+1)+d*V+1` bits.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open History ManyKeys Few Relation

variable {d V S : ℕ} {l : List (Arrival ℕ ℕ)} {g : Graph} {σ τ : State}

/-- One value per position and session, a table of paths from the window
to each possible value, and a rejection bit. -/
def oneBits (d V S : ℕ) := (d+S)*Nat.clog 2 (V+1)+d*V+1

private theorem top {H : History ℕ ℕ} (hg : Inv H g) (ha : Acyclic (satRel H))
    {P : Finset Version} {z : Version} (hz : z ∈ P) (ht : ∀ y ∈ P, g.le y z = true)
    (hk : ∀ y ∈ P, y.1 = 0) (x t) :
    Hits g.le P x t ↔ g.le x z = true ∧ Tag x t 0 (z ≠ x) := by
  constructor
  · rintro ⟨y,hy,he,hm⟩
    rw [hk _ hy] at hm
    refine ⟨hg.rep.trans he (ht _ hy),hm.imp_right fun h => ⟨h.1,h.2.1,?_⟩⟩
    rintro rfl
    exact h.2.2 (hg.rep.antisymm ha (by rw [hk _ hy,hk _ hz]) (ht _ hy) he)
  · rintro ⟨he,hm⟩
    exact ⟨z,hz,he,by rwa [hk _ hz]⟩

private theorem heads (hw : Admissible.stale d l) (hn : NamesBelow S 1 V l)
    (he : checker.run l = some g) (s : Fin S) :
    ∃ z : Option (Fin V), ∀ x t, Hits g.le (g.sess s.val) x t ↔
      ∃ v, z = some v ∧ g.le x (0,v.val) = true ∧ Tag x t 0 ((0,v.val) ≠ x) := by
  have hg := inv_run hw.1.noLateWriter he
  have ha := (sat_iff_acyclic (le_refl _)).mp ((run_spec hw.1).2 _ he).1
  have bound (y) (hy : y ∈ g.sess s.val) : y.1 = 0 ∧ y.2 < V := by
    obtain ⟨a,hm,ht⟩ := (vers_run he _).mp (hg.sess_mem hy)
    have := hn.of_lastWrite hm ht
    exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this.1),this.2⟩
  rcases session_max hw hn he s.val with h | ⟨⟨k,v⟩,hz,ht⟩
  · exact ⟨none,by simp [Hits,h]⟩
  obtain ⟨rfl,hv⟩ : k = 0 ∧ v < V := bound _ hz
  refine ⟨some ⟨v,hv⟩,fun x t => ?_⟩
  rw [top hg ha hz ht (fun _ h => (bound _ h).1)]
  simp

private abbrev OneCode (d V S : ℕ) :=
  (Slot d 1 → Option (Fin V)) × (Fin S → Option (Fin V)) × (Slot d 1 × Fin V → Bool)

private def headAt (c : OneCode d V S) : Address d 1 S → Option (Fin V)
  | .inl s => c.2.1 s
  | .inr p => c.1 p

private def Reads (c : OneCode d V S) (σ : State) :=
  Fits d 1 V S σ ∧ c.1 = value V σ ∧
    ∀ (p : Slot d 1) (i : Address d 1 S) (t : Option (Fin 1)) x j,
      version V σ p = some x → index V σ i = some j →
      ((j,x,t.map Fin.val) ∈ σ.paths ↔
        ∃ v, headAt c i = some v ∧ c.2.2 (p,v) = true ∧
          Tag x (t.map Fin.val) 0 ((0,v.val) ≠ x))

private theorem exists_one (hd : 2 ≤ d) (hw : Admissible.stale d l)
    (hn : NamesBelow S 1 V l) (hs : (windowChecker d).run l = some σ) :
    ∃ c : OneCode d V S, Reads c σ := by
  have ht := sim_run hd hw
  rw [hs] at ht
  obtain ⟨g,he⟩ : ∃ g, checker.run l = some g := by
    cases he : checker.run l with
    | none => rw [he] at ht; exact False.elim ht
    | some g => exact ⟨_,rfl⟩
  rw [he,Sim] at ht
  have hg := inv_run hw.1.noLateWriter he
  have ha := (sat_iff_acyclic (le_refl _)).mp ((run_spec hw.1).2 _ he).1
  let paths (z : Slot d 1 × Fin V) :=
    (version V σ z.1).any fun x => g.le x (0,z.2.val)
  refine ⟨(value V σ,fun s => (heads hw hn he s).choose,paths),
    fits_run hw hn hs,rfl,fun p i t x j hp hj => ?_⟩
  have mem {q : Slot d 1} {y} (h : version V σ q = some y) :
      y ∈ σ.cells.image Prod.fst := by
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Finset.mem_image.mpr ⟨_,mem_value hv,rfl⟩
  rw [ht.2,and_iff_right (mem hp)]
  simp only [paths,hp,Option.any_some]
  cases i with
  | inl s =>
    obtain rfl : Sum.inl s.val = j := Option.some.inj hj
    exact (and_iff_right (by rfl)).trans ((heads hw hn he s).choose_spec _ _)
  | inr q =>
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hj
    have hv := ht.1.subset he (mem hy)
    rw [and_iff_right (show keep (σ.cells.image Prod.fst) (.inr y) = true from
      decide_eq_true (mem hy)),frontier]
    have hk (z) (hz : z ∈ g.past y) : z.1 = 0 := by
      obtain ⟨a,hm,hv⟩ := (vers_run he _).mp (hg.past_mem hz).2
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hn.of_lastWrite hm hv).1)
    rw [top hg ha (hg.past_self hv) (fun _ h => hg.past_le h) hk]
    obtain ⟨v,hv',rfl⟩ := Option.map_eq_some_iff.mp hy
    simp [headAt,hv']

private theorem unique_one {c : OneCode d V S} (h : Reads c σ) (h' : Reads c τ) : σ = τ :=
  eq_of_marks h.1 h'.1 (h.2.1.symm.trans h'.2.1) fun p i t x j hv hi hv' hi' =>
    (h.2.2 p i t x j hv hi).trans (h'.2.2 p i t x j hv' hi').symm

/-- For every depth and all value and session limits, the window checker
uses at most `oneBits d V S` bits on `Admissible.stale d` with `NamesBelow S 1 V`. -/
theorem usesBits_one (d V S : ℕ) :
    (windowChecker d).UsesBits (Within d 1 V S) (oneBits d V S) := by
  apply usesBits_of_decodes Reads _ exists_one unique_one
  simp only [OneCode,Slot,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.one_mul,oneBits]
  rw [Nat.pow_succ,Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.pow_add 2,Nat.mul_comm (d+S),Nat.pow_mul 2 _ (d+S)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _)

end IsolationMonitoring.Optimal.CC.Window.All
