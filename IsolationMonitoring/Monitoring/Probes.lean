module

public import IsolationMonitoring.Monitoring.Trace

/-!
# Read and update probes

`Probes.read` reads one version. `Probes.update` reads two candidate values of the same key
and writes a value. `Probes.Unused` excludes the two candidates and the values of external
reads and last writes of this key. `Probes.unused_both` gives an unused value for two inputs.
-/

@[expose] public section

namespace IsolationMonitoring.Probes

open History

/-- A read of one value. -/
def read (s : ℕ) (x : ℕ × ℕ) : Arrival ℕ ℕ := ⟨s, ⟨[.read x.1 x.2]⟩⟩

/-- The read of `x` is the only external read. -/
@[simp] theorem reads_read (s : ℕ) (x : ℕ × ℕ) : (read s x).txn.extReads = [x] := rfl

/-- The probe runs in session `s`. -/
@[simp] theorem sid_read (s : ℕ) (x : ℕ × ℕ) : (read s x).sid = s := rfl

/-- A read probe has no last writes. -/
@[simp] theorem writes_read (s : ℕ) (x : ℕ × ℕ) : (read s x).txn.writes = ∅ := rfl

/-- Read the candidate values `v` and `w` of key `k`, then write `z`. -/
def update (s k v w z : ℕ) : Arrival ℕ ℕ :=
  ⟨s, ⟨[.read k v, .read k w, .write k z]⟩⟩

/-- The value `z` differs from both candidates.
No external read or last write in `l` uses `(k, z)`. -/
def Unused (l : List (Arrival ℕ ℕ)) (k v w z : ℕ) : Prop :=
  z ≠ v ∧ z ≠ w ∧ ∀ b ∈ l, (k, z) ∉ b.txn.extReads ∧ b.txn.lastWrite k ≠ some z

/-- For each key and pair of candidates, one value satisfies `Unused` for both inputs. -/
theorem unused_both (l r : List (Arrival ℕ ℕ)) (k v w : ℕ) :
    ∃ z, Unused l k v w z ∧ Unused r k v w z := by
  obtain ⟨z, hz, h⟩ := exists_unused_value (read 0 (k, w) :: (l ++ r)) v
  have hw : z ≠ w := by
    rintro rfl
    exact (h _ List.mem_cons_self k).1 List.mem_cons_self
  exact ⟨z, ⟨hz, hw, fun b hb => h b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) k⟩,
    ⟨hz, hw, fun b hb => h b (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) k⟩⟩

/-- The two reads of the update are external. -/
theorem reads_update (s k v w z : ℕ) :
    (update s k v w z).txn.extReads = [(k, v), (k, w)] := rfl

/-- The update writes only key `k`. -/
theorem writes_update (s k v w z : ℕ) :
    (update s k v w z).txn.writeKeys = [k] := rfl

end IsolationMonitoring.Probes
