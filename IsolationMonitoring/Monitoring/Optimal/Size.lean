module

public import IsolationMonitoring.Monitoring.Trace

/-!
# Size limits for inputs

The bit bounds use codes that limit the number of reached states. They give no bound on the
memory or time of the executable checkers. This file limits names (session indices, keys and
values) and the number of versions. It imposes no separate limit on arrivals or operations.
For a positive limit, any number of empty transactions in session 0 fits. A zero limit on
session indices excludes every arrival.

## Main definitions

* `Optimal.NamesBelow S K V l`: each session index of `l` is less than `S`, each key is less than
  `K`, and each value is less than `V`.
* `Optimal.numVersions l`: the number of versions of `l`. Each arrival gives one version for each
  key that it writes.
* `Optimal.Bounded n l`: the names of `l` are less than `n`, and `l` has at most `n` versions.

## Main statements

* `Optimal.NamesBelow.of_prefix`, `Optimal.numVersions_le_of_prefix`, `Optimal.Bounded.of_prefix`:
  the limits hold for each prefix.
* `Optimal.NamesBelow.mono`, `Optimal.Bounded.mono`: a larger limit is a weaker condition.
* `Optimal.numVersions_append`, `Optimal.numVersions_concat`: the number of versions of a
  concatenation.
* `Optimal.bounded_nil`: the empty input is within each limit.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal

variable {κ ν : Type} [DecidableEq κ] {l l₁ l₂ : List (Arrival κ ν)}

/-- The number of versions of the input: the sum, for all arrivals, of the number of keys that the
arrival writes. -/
def numVersions (l : List (Arrival κ ν)) : ℕ :=
  (l.map fun a => a.txn.writeKeys.dedup.length).sum

@[simp] theorem numVersions_nil : numVersions ([] : List (Arrival κ ν)) = 0 := rfl

theorem numVersions_append (l₁ l₂ : List (Arrival κ ν)) :
    numVersions (l₁ ++ l₂) = numVersions l₁ + numVersions l₂ := by
  simp [numVersions]

theorem numVersions_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    numVersions (l ++ [a]) = numVersions l + a.txn.writeKeys.dedup.length := by
  simp [numVersions]

/-- A prefix has at most as many versions as the input. -/
theorem numVersions_le_of_prefix (h : l₁ <+: l₂) : numVersions l₁ ≤ numVersions l₂ := by
  obtain ⟨r, rfl⟩ := h
  rw [numVersions_append]
  exact Nat.le_add_right _ _

/-- An arrival without a write gives no version. -/
theorem numVersions_concat_of_not_writes (l : List (Arrival κ ν)) {a : Arrival κ ν}
    (h : a.txn.writeKeys = []) : numVersions (l ++ [a]) = numVersions l := by
  simp [numVersions_concat, h]

/-- Each session index is less than `S`, each key is less than `K`, and each value is less than
`V`. The condition applies to all operations of the input. -/
def NamesBelow (S K V : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  ∀ a ∈ l, a.sid < S ∧ ∀ o ∈ a.txn.ops, o.key < K ∧ o.val < V

/-- Decide whether each session index, key and value is below its limit. -/
instance (S K V : ℕ) (l : List (Arrival ℕ ℕ)) : Decidable (NamesBelow S K V l) :=
  inferInstanceAs (Decidable (∀ a ∈ l, _))

/-- All names are below `n` and the input has at most `n` versions. For positive `n`, the number
of arrivals and operations can be arbitrarily large. For `n = 0`, the input must be empty. -/
def Bounded (n : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  NamesBelow n n n l ∧ numVersions l ≤ n

/-- Decide whether all names are below `n` and the input has at most `n` versions. -/
instance (n : ℕ) (l : List (Arrival ℕ ℕ)) : Decidable (Bounded n l) :=
  inferInstanceAs (Decidable (_ ∧ _))

section Names

variable {S K V S' K' V' n n' : ℕ} {l l₁ l₂ : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ}

theorem namesBelow_nil : NamesBelow S K V [] := fun _ h => absurd h List.not_mem_nil

theorem namesBelow_append :
    NamesBelow S K V (l₁ ++ l₂) ↔ NamesBelow S K V l₁ ∧ NamesBelow S K V l₂ := by
  simp only [NamesBelow, List.forall_mem_append]

theorem namesBelow_concat :
    NamesBelow S K V (l ++ [a]) ↔
      NamesBelow S K V l ∧ a.sid < S ∧ ∀ o ∈ a.txn.ops, o.key < K ∧ o.val < V := by
  simp only [NamesBelow, List.forall_mem_append, List.forall_mem_singleton]

/-- The limits on the names hold for each prefix. -/
theorem NamesBelow.of_prefix (h : NamesBelow S K V l₂) (hp : l₁ <+: l₂) : NamesBelow S K V l₁ :=
  fun a ha => h a (hp.subset ha)

/-- Larger limits on the names are a weaker condition. -/
theorem NamesBelow.mono (h : NamesBelow S K V l) (hS : S ≤ S') (hK : K ≤ K') (hV : V ≤ V') :
    NamesBelow S' K' V' l :=
  fun a ha => ⟨Nat.lt_of_lt_of_le (h a ha).1 hS, fun o ho =>
    ⟨Nat.lt_of_lt_of_le ((h a ha).2 o ho).1 hK, Nat.lt_of_lt_of_le ((h a ha).2 o ho).2 hV⟩⟩

/-- An external read of an input within the limits has a key and a value within the limits. -/
theorem NamesBelow.of_mem_extReads (h : NamesBelow S K V l) (ha : a ∈ l) {k v : ℕ}
    (hr : (k, v) ∈ a.txn.extReads) : k < K ∧ v < V :=
  (h a ha).2 _ (Txn.mem_ops_of_mem_extReads hr)

/-- A last write of an input within the limits has a key and a value within the limits. -/
theorem NamesBelow.of_lastWrite (h : NamesBelow S K V l) (ha : a ∈ l) {k v : ℕ}
    (hw : a.txn.lastWrite k = some v) : k < K ∧ v < V :=
  (h a ha).2 _ (Txn.mem_ops_of_lastWrite hw)

theorem bounded_nil : Bounded n [] := ⟨namesBelow_nil, Nat.zero_le _⟩

/-- The limit holds for each prefix. -/
theorem Bounded.of_prefix (h : Bounded n l₂) (hp : l₁ <+: l₂) : Bounded n l₁ :=
  ⟨h.1.of_prefix hp, Nat.le_trans (numVersions_le_of_prefix hp) h.2⟩

/-- A larger limit is a weaker condition. -/
theorem Bounded.mono (h : Bounded n l) (hn : n ≤ n') : Bounded n' l :=
  ⟨h.1.mono hn hn hn, Nat.le_trans h.2 hn⟩

end Names

end IsolationMonitoring.Optimal
