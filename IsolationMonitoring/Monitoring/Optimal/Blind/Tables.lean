module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Checker
public import Mathlib.Data.Finset.Union

/-!
# The meaning of the five tables

`Tracks` specifies each table by the transactions of a concrete history.
For a transaction `t`, `sources H t` contains its external reads and the external
reads and last writes of earlier transactions in its session. The proof of
`tracks_run` uses only session order. It applies on every input.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History

variable {H : History ℕ ℕ} {t u : TxnId} {x y : Version} {σ : State}

/-- The external reads and last writes of a transaction. -/
def touched (T : Txn ℕ ℕ) : Finset Version := T.extReads.toFinset ∪ T.writes

/-- The external reads and last writes of earlier transactions of the session,
together with the external reads of `t`. -/
def sources (H : History ℕ ℕ) (t : TxnId) : Finset Version :=
  ((H.ids.toFinset.filter fun u => H.so u t).biUnion fun u => touched (H.txn u)) ∪
    (H.txn t).extReads.toFinset

/-- A source comes from an earlier transaction of this session or an external read of `t`. -/
theorem mem_sources : x ∈ sources H t ↔
    (∃ u, H.so u t ∧ x ∈ touched (H.txn u)) ∨ x ∈ (H.txn t).extReads := by
  simp only [sources, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    List.mem_toFinset, mem_ids]
  exact or_congr ⟨fun ⟨u,h,hx⟩ => ⟨u,h.2,hx⟩,
    fun ⟨u,h,hx⟩ => ⟨u,⟨h.mem_left,h⟩,hx⟩⟩ Iff.rfl

/-- Each table consists exactly of the pairs contributed by the transactions in `H`. -/
structure Tracks (H : History ℕ ℕ) (σ : State) : Prop where
  /-- Sessions paired with the external reads and last writes of their transactions. -/
  seen : ∀ s x, (s,x) ∈ σ.seen ↔ ∃ t ∈ H, t.sid = s ∧ x ∈ touched (H.txn t)
  /-- Last writes of the same transaction. -/
  same : ∀ x y, (x,y) ∈ σ.same ↔
    ∃ t ∈ H, x ∈ (H.txn t).writes ∧ y ∈ (H.txn t).writes
  /-- Sources and last writes of the transaction. -/
  prior : ∀ x y, (x,y) ∈ σ.prior ↔ ∃ t ∈ H, x ∈ sources H t ∧ y ∈ (H.txn t).writes
  /-- Sources and external reads of the transaction. -/
  observed : ∀ x y, (x,y) ∈ σ.observed ↔
    ∃ t ∈ H, x ∈ sources H t ∧ y ∈ (H.txn t).extReads
  /-- External reads and last writes of the transaction. -/
  update : ∀ x y, (x,y) ∈ σ.update ↔
    ∃ t ∈ H, x ∈ (H.txn t).extReads ∧ y ∈ (H.txn t).writes

private theorem old_sources (ht : t ∈ H) (s : ℕ) (T : Txn ℕ ℕ) :
    sources (H.push s T) t = sources H t := by
  ext x
  rw [mem_sources, mem_sources, txn_push_of_mem s T ht]
  apply or_congr_left
  constructor
  · rintro ⟨u,h,hx⟩
    have hu := so_of_so_push (ne_nextId_of_mem ht) h
    rw [txn_push_of_mem s T hu.mem_left] at hx
    exact ⟨u,hu,hx⟩
  · rintro ⟨u,h,hx⟩
    exact ⟨u, so_of_le (le_push _ _ _) h, by rwa [txn_push_of_mem s T h.mem_left]⟩

private theorem new_sources (h : Tracks H σ) (s : ℕ) (T : Txn ℕ ℕ) :
    sources (H.push s T) (H.nextId s) = σ.past s ∪ T.extReads.toFinset := by
  ext x
  rw [mem_sources, txn_push_nextId, Finset.mem_union, List.mem_toFinset]
  refine or_congr ?_ Iff.rfl
  have e : x ∈ σ.past s ↔ (s,x) ∈ σ.seen := by
    simp [State.past]
  rw [e, h.seen]
  constructor
  · rintro ⟨u,hu,hx⟩
    obtain ⟨hm,he⟩ := so_push_nextId.mp hu
    rw [txn_push_of_mem s T hm] at hx
    exact ⟨u,hm,he,hx⟩
  · rintro ⟨u,hm,he,hx⟩
    exact ⟨u, so_push_nextId.mpr ⟨hm,he⟩, by rwa [txn_push_of_mem s T hm]⟩

private theorem mem_step {s : ℕ} {T : Txn ℕ ℕ} {P Q : TxnId → Prop} {A B : Prop}
    (ha : A ↔ ∃ t ∈ H, P t) (ho : ∀ t ∈ H, Q t ↔ P t)
    (hn : Q (H.nextId s) ↔ B) : A ∨ B ↔ ∃ t ∈ H.push s T, Q t := by
  rw [ha, ← hn]
  constructor
  · rintro (⟨t,ht,h⟩ | h)
    · exact ⟨t, mem_push.mpr (.inl ht), (ho t ht).mpr h⟩
    · exact ⟨_, mem_push.mpr (.inr rfl), h⟩
  · rintro ⟨t,ht,h⟩
    rcases mem_push.mp ht with ht | rfl
    · exact .inl ⟨t,ht,(ho t ht).mp h⟩
    · exact .inr h

/-- If the tables describe a history, a step adds exactly the pairs of the next arrival. -/
theorem Tracks.step (h : Tracks H σ) (a : Arrival ℕ ℕ) :
    Tracks (H.add a) (σ.step a) := by
  unfold History.add State.step
  constructor
  · intro s x
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, List.mem_toFinset]
    refine mem_step (h.seen s x) (fun t ht => by rw [txn_push_of_mem _ _ ht]) ?_
    rw [txn_push_nextId]
    simp [nextId, touched, eq_comm]
  · intro x y
    rw [Finset.mem_union, Finset.mem_product]
    exact mem_step (h.same x y) (fun t ht => by rw [txn_push_of_mem _ _ ht])
      (by rw [txn_push_nextId])
  · intro x y
    rw [Finset.mem_union, Finset.mem_product]
    exact mem_step (h.prior x y) (fun t ht => by rw [old_sources ht, txn_push_of_mem _ _ ht])
      (by rw [new_sources h, txn_push_nextId])
  · intro x y
    simp only [Finset.mem_union, Finset.mem_product, List.mem_toFinset]
    exact mem_step (h.observed x y) (fun t ht => by rw [old_sources ht, txn_push_of_mem _ _ ht])
      (by rw [new_sources h]; simp [txn_push_nextId])
  · intro x y
    simp only [Finset.mem_union, Finset.mem_product, List.mem_toFinset]
    exact mem_step (h.update x y) (fun t ht => by rw [txn_push_of_mem _ _ ht])
      (by rw [txn_push_nextId])

/-- On each input, the checker stores exactly the pairs in `Tracks`. -/
theorem tracks_run (I : Level) (l : List (Arrival ℕ ℕ)) :
    Tracks (ofTrace l) ((checker I).run l) := by
  induction l using List.reverseRecOn with
  | nil =>
    change Tracks ∅ State.empty
    constructor <;> simp [State.empty]
  | append_singleton l a ih =>
    rw [ofTrace_concat, OnlineChecker.run_concat]
    exact ih.step a

/-- The domain of the tables for `H` consists of all versions written in `H`. -/
theorem Tracks.domain (h : Tracks H σ) :
    x ∈ σ.domain ↔ ∃ t ∈ H, x ∈ (H.txn t).writes := by
  constructor
  · intro hx
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,hw,_⟩ := (h.same x y).mp hm
    exact ⟨t,ht,hw⟩
  · rintro ⟨t,ht,hw⟩
    exact Finset.mem_image.mpr ⟨(x,x), (h.same x x).mpr ⟨t,ht,hw,hw⟩, rfl⟩

end IsolationMonitoring.Optimal.Blind
