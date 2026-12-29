module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountSession
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontOptimal

/-!
# A shared table of ranks for the SI front checker

Keep the window and all entries for versions and reader groups. Replace the entries
for sessions with one table of ranks for all sessions and one code per session.
`countCode_inj` gives an injective code on the states reached on `SI.Within d K V S`.
The proof chooses a code for each state. The checker still uses its two finite maps.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness

variable {d K V S : ℕ} {l : List (Arrival ℕ ℕ)} {σ τ : Core ℕ ℕ}

/-- A code for the windows and the other roles, a table of ranks and a code per session. -/
abbrev CountCode (d K V S : ℕ) := Code d K V 0 ×
  (Fin K → Source d K → Fin (K * (d - 1) + 1)) × (Fin S → SessionCode d K)

/-- The first table records all roles except sessions. The other two tables answer
the path queries to sessions from sources with a parent in the window. -/
def Records (σ : Core ℕ ℕ) (c : CountCode d K V S) : Prop :=
  c.1 = encode d K V 0 (some σ) ∧ ∀ s x,
    receives (fun k y => (c.2.1 k y).val) (c.2.2 s) x ↔
      x.2.val + 1 < (σ.window x.1.val).length ∧ σ.covers (.last s.val) x.1.val x.2.val = true

/-- Under `Inv`, a session receives a source exactly when the window contains its
parent and the lag test for that session succeeds. -/
theorem seen_iff (h : Inv d l σ) (s : ℕ) (x : Source d K) :
    Seen l s x ↔ x.2.val + 1 < (σ.window x.1.val).length ∧
      σ.covers (.last s) x.1.val x.2.val = true := by
  rw [h.window]
  constructor
  · rintro ⟨t, ht, hi, w, hw, hp⟩
    exact ⟨hi, (h.covers hw hi (r := .last s) rfl).mpr ⟨t, hp, ht⟩⟩
  · rintro ⟨hi, he⟩
    have hj : x.2.val < (versions l x.1.val).length := by
      rw [List.length_take] at hi
      omega
    obtain ⟨w, hw⟩ := writer_of_get (List.getElem?_eq_getElem hj)
    obtain ⟨t, hp, ht⟩ := (h.covers hw hi (r := .last s) rfl).mp he
    exact ⟨t, ht, hi, w, hw, hp⟩

/-- The ranks of a trace and a suitable table of session codes describe the state. -/
theorem session_table (hl : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ) :
    ∃ f : Fin S → SessionCode d K, Records σ (encode d K V 0 (some σ),
      fun k x => ⟨sourceRank l k x, Nat.lt_succ_of_le (sourceRank_le l k x)⟩, f) := by
  have h := run_spec hl.1.1 hl.1.2
  rw [hs] at h
  change Inv d l σ at h
  have hc (s : Fin S) := session_code (d := d) hl.1.1.writerFirst.1 h.chains hl.2 s.val
  refine ⟨fun s => (hc s).choose, rfl, fun s x => ?_⟩
  exact ((hc s).choose_spec x).trans (seen_iff h s.val x)

/-- The invariant gives a code for each reached state before a violation. -/
theorem exists_records (hl : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ) :
    ∃ c : CountCode d K V S, Records σ c := by
  obtain ⟨_, hc⟩ := session_table hl hs
  exact ⟨_, hc⟩

variable {c : CountCode d K V S} {r : List (Arrival ℕ ℕ)}

private theorem Records.le (h : Records σ c) (h' : Records τ c)
    (hs : (checker ℕ ℕ d).run l = some σ) (s : Fin S) (k : Fin K) {i : ℕ}
    (he : σ.front (.last s.val) k.val = some i) :
    ∃ j, τ.front (.last s.val) k.val = some j ∧ j ≤ i := by
  obtain ⟨_, hi, hp⟩ := stored hs he
  have hx := (h.2 s (k, ⟨i, hi⟩)).mpr ⟨hp, by simp [Core.covers, he]⟩
  have ht : τ.covers (.last s.val) k.val i = true := ((h'.2 s _).mp hx).2
  cases e : τ.front (.last s.val) k.val with
  | none => simp [Core.covers, e] at ht
  | some j => exact ⟨j, rfl, by simpa [Core.covers, e] using ht⟩

private theorem Records.last (h : Records σ c) (h' : Records τ c)
    (hs : (checker ℕ ℕ d).run l = some σ) (ht : (checker ℕ ℕ d).run r = some τ)
    (s : Fin S) (k : Fin K) : σ.front (.last s.val) k.val = τ.front (.last s.val) k.val := by
  have imp {a b : Core ℕ ℕ} {u v : List (Arrival ℕ ℕ)} (ha : Records a c) (hb : Records b c)
      (hu : (checker ℕ ℕ d).run u = some a) (hv : (checker ℕ ℕ d).run v = some b) {i : ℕ}
      (he : a.front (.last s.val) k.val = some i) : b.front (.last s.val) k.val = some i := by
    obtain ⟨j, hj, hji⟩ := ha.le hb hu s k he
    obtain ⟨t, ht, htj⟩ := hb.le ha hv s k hj
    rw [he] at ht
    obtain rfl := Option.some.inj ht
    rw [hj, Nat.le_antisymm htj hji]
  exact Option.ext fun _ => ⟨imp h h' hs ht, imp h' h ht hs⟩

/-- Two accepted inputs in the class that give the same code reach the same state. -/
theorem Records.eq (h : Records σ c) (h' : Records τ c)
    (hl : SI.Within d K V S l) (hr : SI.Within d K V S r)
    (hs : (checker ℕ ℕ d).run l = some σ) (ht : (checker ℕ ℕ d).run r = some τ) :
    σ = τ := by
  apply encode_inj (fits_run hl.1.1 hl.1.2 hl.2 hs) (fits_run hr.1.1 hr.1.2 hr.2 ht)
  obtain ⟨hw, hf⟩ := Prod.mk.inj (Option.some.inj (h.1.symm.trans h'.1))
  apply congrArg some
  refine Prod.ext hw ?_
  funext ⟨i, k⟩
  cases i with
  | inl s => exact congrArg (entry _) (h.last h' hs ht s k)
  | inr u =>
    have hu := congrFun hf (.inr u, k)
    cases u <;> exact hu

/-- There is an injective code of the states reached on the class. The same state
can have several tables of ranks. Select one table for that state. -/
theorem countCode_inj (d K V S : ℕ) :
    ∃ f : Option (Core ℕ ℕ) → CountCode d K V S, ∀ l r,
      SI.Within d K V S l → SI.Within d K V S r →
      f ((checker ℕ ℕ d).run l) = f ((checker ℕ ℕ d).run r) →
        (checker ℕ ℕ d).run l = (checker ℕ ℕ d).run r := by
  classical
  let zero : CountCode d K V S := (none, fun _ _ => 0, fun _ => none)
  let f (σ : Core ℕ ℕ) := if h : ∃ c : CountCode d K V S, Records σ c then h.choose else zero
  have spec {l σ} (hl : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ) :
      Records σ (f σ) := by
    simp only [f, dite_eq_left (exists_records hl hs)]
    exact (exists_records hl hs).choose_spec
  refine ⟨fun o => o.elim zero f, fun l r hl hr he => ?_⟩
  cases hs : (checker ℕ ℕ d).run l <;> cases ht : (checker ℕ ℕ d).run r <;> rw [hs, ht] at he
  · cases (congrArg Prod.fst he).trans (spec hr ht).1
  · cases (congrArg Prod.fst he.symm).trans (spec hl hs).1
  · rename_i σ τ
    change f σ = f τ at he
    exact congrArg some ((spec hl hs).eq (he.symm ▸ spec hr ht) hl hr hs ht)

end IsolationMonitoring.SI.Front
