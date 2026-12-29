module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowBits
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyProbes
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.List.Sort

/-!
# A lower bound for CC with blind overwrites

Use pairs of keys. For each pair and each value, one session writes the value to the
first key and then to the second key. Each session outside the writers of a pair reads
an arbitrary subset of the values of the second key in increasing order.

The first key keeps a record of each subset in the session frontier. Three reads of
the first key test one bit of this record. `needsBits_subsets` counts the independent
bits. `tightBits_window` compares this bound with the code of the window checker.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History OnlineChecker ManyKeys Staleness

namespace Subsets

/-- A key pair and a value. Each such index has one writer session. -/
abbrev Item (m d : ℕ) := Fin m × Fin d

/-- An item and a reader outside the writer sessions of its pair. -/
abbrev Field (m d S : ℕ) := Item m d × Fin (S - d)

variable {m d S : ℕ} {i j : Item m d} {g : Graph} {l : List (Arrival ℕ ℕ)}
  {x : Version} {s : ℕ}

/-- The version of the first key. -/
def A (i : Item m d) : Version := (2 * i.1.val, i.2.val)

/-- The version of the second key. -/
def B (i : Item m d) : Version := (2 * i.1.val + 1, i.2.val)

/-- The writers of a pair occupy a block of `d` session indices. -/
def writer (i : Item m d) := i.1.val * d + i.2.val

/-- Skip the block of writers of the selected pair. -/
def reader (r : Field m d S) : ℕ :=
  if r.2.val < r.1.1.val * d then r.2.val else r.2.val + d

private theorem writer_lt (i : Item m d) (hs : m * d ≤ S) : writer i < S := by
  have h := Nat.mul_le_mul_right d i.1.isLt
  rw [Nat.succ_mul] at h
  unfold writer
  omega

private theorem writer_inj : Function.Injective (writer (m := m) (d := d)) := by
  intro i j h
  unfold writer at h
  have e : i.1 = j.1 := by
    rcases lt_trichotomy i.1.val j.1.val with he | he | he
    · have := Nat.mul_le_mul_right d he
      rw [Nat.succ_mul] at this
      omega
    · exact Fin.ext he
    · have := Nat.mul_le_mul_right d he
      rw [Nat.succ_mul] at this
      omega
  rw [e] at h
  exact Prod.ext e (Fin.ext (Nat.add_left_cancel h))

private theorem reader_lt (r : Field m d S) : reader r < S := by
  unfold reader
  split <;> omega

private theorem reader_ne (r : Field m d S) (h : i.1 = r.1.1) : reader r ≠ writer i := by
  unfold reader writer
  rw [h]
  split <;> omega

private theorem field_eq {r t : Field m d S} (h : r.1 = t.1) (he : reader r = reader t) :
    r = t := by
  refine Prod.ext h (Fin.ext ?_)
  unfold reader at he
  rw [h] at he
  split at he <;> split at he <;> omega

private theorem A_inj : Function.Injective (A (m := m) (d := d)) := by
  intro i j h
  simp only [A, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2)

private theorem B_inj : Function.Injective (B (m := m) (d := d)) := by
  intro i j h
  simp only [B, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2)

private theorem diff (i j : Item m d) : (A i).1 ≠ (B j).1 := by
  simp only [A, B]
  omega

private theorem ne (i j : Item m d) : A i ≠ B j :=
  fun h => diff i j (congrArg Prod.fst h)

private theorem group (h : (B i).1 = (B j).1) : i.1 = j.1 := by
  simp only [B] at h
  exact Fin.ext (by omega)

/-- Each writer makes two separate blind writes. -/
def pair (i : Item m d) := [writeAt (writer i) (A i), writeAt (writer i) (B i)]

/-- All items. -/
def items (m d : ℕ) : List (Item m d) :=
  ((List.finRange m) ×ˢ (List.finRange d)).dedup

private theorem mem_items (i : Item m d) : i ∈ items m d := by
  obtain ⟨a, b⟩ := i
  simp [items, List.mem_product]

/-- The common prefix of writes. -/
def header (m d : ℕ) := (items m d).flatMap pair

/-- The field determines a single read of the second key. -/
def read (r : Field m d S) := readAt (reader r) (B r.1)

/-- Order the selected reads by value. Ties can occur in different sessions or pairs. -/
def fields (R : Field m d S → Bool) : List (Field m d S) :=
  (((items m d) ×ˢ (List.finRange (S - d))).filter R).mergeSort fun r t =>
    decide (r.1.2.val ≤ t.1.2.val)

private theorem mem_fields {R : Field m d S → Bool} {r : Field m d S} :
    r ∈ fields R ↔ R r = true := by
  obtain ⟨i, a⟩ := r
  simp [fields, List.mem_product, mem_items]

private theorem sorted (R : Field m d S → Bool) :
    (fields R).Pairwise (fun r t => r.1.2.val ≤ t.1.2.val) := by
  unfold fields
  simpa using List.pairwise_mergeSort
    (le := fun r t : Field m d S => decide (r.1.2.val ≤ t.1.2.val))
    (fun _ _ _ => by simp only [decide_eq_true_eq]; exact Nat.le_trans)
    (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _)
    (((items m d) ×ˢ (List.finRange (S - d))).filter R)

/-- The prefix that encodes one Boolean choice per field. -/
def input (R : Field m d S → Bool) := header m d ++ (fields R).map read

private theorem names (R : Field m d S → Bool) (hs : m * d ≤ S) :
    NamesBelow S (2 * m) d (input R) := by
  apply namesBelow_append.mpr
  constructor
  · intro a ha
    obtain ⟨i, _, ha⟩ := List.mem_flatMap.mp ha
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> refine ⟨writer_lt i hs, ?_⟩ <;>
      simp [writeAt, A, B, Op.key, Op.val]
    omega
  · intro a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    refine ⟨reader_lt r, ?_⟩
    simp [read, readAt, B, Op.key, Op.val]
    omega

/-! ### The prefix of blind writes -/

/-- Before the reads, every strict path is from the first write to the second write
of one item. -/
private def Simple (m d : ℕ) (g : Graph) : Prop :=
  ∀ x y, g.le x y = true → x = y ∨ ∃ i : Item m d, x = A i ∧ y = B i

private theorem Simple.close_eq (h : Simple m d g) (hl : Live l g)
    {P : Finset Version} (hp : P ⊆ g.vers) : close g.vers g.le P = P := by
  ext x
  rw [close, Finset.mem_filter]
  constructor
  · rintro ⟨_, y, hy, hk, he⟩
    rcases h x y he with rfl | ⟨i, rfl, rfl⟩
    · exact hy
    · exact (diff i i hk.symm).elim
  · exact fun hx => ⟨hp hx, x, hx, rfl, hl.inv.refl (hp hx)⟩

private theorem Simple.write (h : Simple m d g) (hl : Live l g)
    (hu : Unused l x) (hs : ∀ y ∈ g.sess s, ∃ i : Item m d, y = A i ∧ x = B i) :
    ∃ q, Live (l ++ [writeAt s x]) q ∧ Simple m d q ∧
      (∀ t, q.sess t = if t = s then g.sess s ∪ {x} else g.sess t) ∧
      (∀ z, q.past z = if z = x then g.sess s ∪ {x} else g.past z) := by
  let q := g.push s (g.sess s) {x} g.le
  have hq : Live (l ++ [writeAt s x]) q := by
    refine ⟨hu.adm_write hl.adm _, ?_⟩
    rw [run_concat_of_some hl.run]
    have e : (writeAt s x).sid = s := rfl
    simp [Graph.step, Graph.parents, infer, e, q]
    rfl
  have ho : Simple m d q := by
    intro a b he
    simp only [q, Graph.push, addWriter_apply, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_singleton] at he
    rcases he with he | ⟨rfl, rfl | ⟨c, hc, hac⟩⟩
    · exact h a b he
    · exact Or.inl rfl
    · obtain ⟨i, rfl, rfl⟩ := hs c hc
      rcases h _ _ hac with rfl | ⟨j, _, hj⟩
      · exact Or.inr ⟨i, rfl, rfl⟩
      · exact (ne i j hj).elim
  have hp : g.sess s ∪ {x} ⊆ q.vers :=
    Finset.union_subset_union (fun _ hy => hl.inv.sess_mem hy) (Finset.Subset.refl _)
  refine ⟨q, hq, ho, fun t => ?_, fun z => ?_⟩
  · rw [show q.sess t = _ from Graph.sess_push g s (g.sess s) {x} g.le t]
    apply ho.close_eq hq
    split
    · exact hp
    · exact fun _ hy => Finset.mem_union_left _ (hl.inv.sess_mem hy)
  · rw [show q.past z = _ from Graph.past_push g s (g.sess s) {x} g.le z]
    simp only [Finset.mem_singleton]
    apply ho.close_eq hq
    split
    · exact hp
    · exact fun _ hy => Finset.mem_union_left _ (hl.inv.past_mem hy).2

private theorem unused {is : List (Item m d)} (hi : i ∉ is) :
    Unused (is.flatMap pair) (A i) ∧ Unused (is.flatMap pair ++ [writeAt (writer i) (A i)])
      (B i) := by
  have aux : ∀ a ∈ is.flatMap pair, a.txn.extReads = [] ∧
      A i ∉ writes a.txn ∧ B i ∉ writes a.txn := by
    intro a ha
    obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp ha
    have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      simp [ne i j, (ne j i).symm, A_inj.eq_iff, B_inj.eq_iff, hij]
  constructor
  · intro a ha
    obtain ⟨hr, hw, _⟩ := aux a ha
    exact ⟨by simp [hr], fun e => hw (mem_writes.mpr e)⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨hr, _, hw⟩ := aux a ha
      exact ⟨by simp [hr], fun e => hw (mem_writes.mpr e)⟩
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨List.not_mem_nil, fun e => (ne i i).symm ?_⟩
    simpa using (mem_writes.mpr e : B i ∈ _)

private theorem writers (is : List (Item m d)) (hn : is.Nodup) :
    ∃ g, Live (is.flatMap pair) g ∧ Simple m d g ∧
      (∀ s x, x ∈ g.sess s → ∃ i ∈ is, s = writer i ∧ (x = A i ∨ x = B i)) ∧
      ∀ i ∈ is, g.past (B i) = {A i, B i} := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty, ⟨Admissible.noLateWriter_nil, rfl⟩, ?_, ?_, by simp⟩
    · simp [Simple, Order.apply_iff, Graph.empty]
    · simp [Graph.sess, mem_row, Graph.empty]
  | append_singleton is i ih =>
    have hi : i ∉ is := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    obtain ⟨g, hl, ho, hs, hp⟩ := ih (List.nodup_append'.mp hn).1
    have he := hl.empty_session (s := writer i) (by
      intro a ha
      obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp ha
      have hji : writer j ≠ writer i := fun e => hi ((writer_inj e) ▸ hj)
      simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hji)
    obtain ⟨ha, hb⟩ := unused hi
    obtain ⟨q, hq, hqo, hqs, hqp⟩ := ho.write (s := writer i) hl ha (by simp [he])
    have eq : q.sess (writer i) = {A i} := by simp [hqs, he]
    obtain ⟨u, hu, huo, hus, hup⟩ := hqo.write (s := writer i) hq hb (by
      intro y hy
      exact ⟨i, by simpa [eq] using hy, rfl⟩)
    rw [List.flatMap_append, List.flatMap_singleton, pair, List.append_cons]
    refine ⟨u, hu, huo, ?_, ?_⟩
    · intro t x hx
      by_cases ht : t = writer i
      · exact ⟨i, by simp, ht, by simpa [hus, ht, eq] using hx⟩
      · obtain ⟨j, hj, heq⟩ := hs t x (by simpa [hus, hqs, ht] using hx)
        exact ⟨j, List.mem_append_left _ hj, heq⟩
    · intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [hup, hqp, B_inj.eq_iff, hji, (ne i j).symm, hp j hj]
      · obtain rfl := List.mem_singleton.mp hj
        simp [hup, eq]

private theorem header_mem (h : x = A i ∨ x = B i) :
    x.2 ∈ versions (header m d) x.1 := by
  refine mem_versions.mpr ⟨writeAt (writer i) x, ?_, mem_writes.mp ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨i, mem_items i, ?_⟩
    rcases h with rfl | rfl <;> simp [pair]
  · simp

private theorem present {w : List (Arrival ℕ ℕ)} (hl : Live (header m d ++ w) g)
    (h : x = A i ∨ x = B i) : x ∈ g.vers := by
  obtain ⟨a, ha, he⟩ := mem_versions.mp (header_mem h)
  exact (vers_run hl.run x).mpr ⟨a, List.mem_append_left _ ha, he⟩

private theorem nodup (hd : (ofTrace l).Differentiated) (k : ℕ) : (versions l k).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    obtain ⟨hl, h⟩ := differentiated_ofTrace_concat_iff.mp hd
    rw [versions_concat]
    cases hv : a.txn.lastWrite k with
    | none => exact ih hl
    | some v =>
      refine List.nodup_cons.mpr ⟨?_, ih hl⟩
      intro hm
      obtain ⟨b, hb, hw⟩ := mem_versions.mp hm
      exact h b hb k v hw hv

private theorem stale_reads (w : List (Arrival ℕ ℕ))
    (hw : ∀ a ∈ w, ∃ s, ∃ i : Item m d, a = readAt s (A i) ∨ a = readAt s (B i)) :
    Admissible.stale d (header m d ++ w) := by
  obtain ⟨_, hl, _⟩ := writers (items m d) (List.nodup_dedup _)
  have ha : Admissible.stale d (header m d) := by
    refine Admissible.stale_iff.mpr ⟨hl.adm.1, hl.adm.2.1, ?_⟩
    intro p a hp
    have hm : a ∈ header m d := hp.subset (by simp)
    obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hm
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp
  have hv (k : ℕ) : (versions (header m d) k).length ≤ d := by
    rw [← List.toFinset_card_of_nodup (nodup ha.1.1 k)]
    refine (Finset.card_le_card (t := Finset.range d) ?_).trans (Finset.card_range d).le
    intro v h
    obtain ⟨a, hm, he⟩ := mem_versions.mp (List.mem_toFinset.mp h)
    have hn : NamesBelow (m * d) (2 * m) d (header m d) :=
      (namesBelow_append.mp (names (fun _ : Field m d (m * d) => false) le_rfl)).1
    exact Finset.mem_range.mpr (hn.of_lastWrite hm he).2
  suffices Admissible.stale d (header m d ++ w) ∧
      ∀ k, versions (header m d ++ w) k = versions (header m d) k from this.1
  induction w using List.reverseRecOn with
  | nil => simpa using ha
  | append_singleton w a ih =>
    obtain ⟨hw', he⟩ := ih fun b hb => hw b (List.mem_append_left _ hb)
    obtain ⟨s, i, h⟩ := hw a (by simp)
    have step (x : Version) (hx : x = A i ∨ x = B i) :
        Admissible.stale d (header m d ++ w ++ [readAt s x]) := by
      refine stale_append_read_iff.mpr ⟨hw', ?_⟩
      rw [he, List.take_of_length_le (hv _)]
      exact header_mem hx
    rw [← List.append_assoc]
    rcases h with rfl | rfl
    · exact ⟨step _ (.inl rfl), fun k => by rw [versions_concat]; exact he k⟩
    · exact ⟨step _ (.inr rfl), fun k => by rw [versions_concat]; exact he k⟩

private theorem stale_input (R : Field m d S → Bool) : Admissible.stale d (input R) := by
  apply stale_reads
  intro a ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨_, r.1, Or.inr rfl⟩

/-! ### The selected reads -/

/-- No strict path ends on a first key. Paths from a second key lead to versions of
second keys with values at least as large. -/
private structure Ordered (m d : ℕ) (r : Order) : Prop where
  fixed : ∀ (i : Item m d) x y, y.1 = (A i).1 → r x y = true → x = y
  mono : ∀ (i : Item m d) y, r (B i) y = true → ∃ j : Item m d, y = B j ∧ i.2.val ≤ j.2.val

private theorem Simple.ordered (h : Simple m d g) : Ordered m d g.le := by
  constructor
  · intro i x y hk he
    rcases h _ _ he with he | ⟨j, _, rfl⟩
    · exact he
    · exact (diff i j hk.symm).elim
  · intro i y he
    rcases h _ _ he with rfl | ⟨j, he, _⟩
    · exact ⟨i, rfl, le_rfl⟩
    · exact (ne j i he.symm).elim

private theorem Ordered.close_A (h : Ordered m d g.le) (hl : Live l g)
    (hi : A i ∈ g.vers) (P : Finset Version) :
    A i ∈ close g.vers g.le P ↔ A i ∈ P := by
  rw [close, Finset.mem_filter]
  constructor
  · rintro ⟨_, y, hy, hk, he⟩
    exact (h.fixed i _ _ hk he).symm ▸ hy
  · exact fun ha => ⟨hi, A i, ha, rfl, hl.inv.refl hi⟩

/-- The session frontier at the first key records exactly the selected fields.
At the second key, no reader is ahead of the largest value read so far. -/
private structure Record (rs : List (Field m d S)) (g : Graph) : Prop where
  live : Live (header m d ++ rs.map read) g
  ord : Ordered m d g.le
  past : ∀ i j : Item m d, A i ∈ g.past (B j) ↔ i = j
  seen : ∀ r : Field m d S, A r.1 ∈ g.sess (reader r) ↔ r ∈ rs
  bound : ∀ (r : Field m d S) (i : Item m d), i.1 = r.1.1 → B i ∈ g.sess (reader r) →
    ∃ t ∈ rs, i.2.val ≤ t.1.2.val

private theorem initial (m d S : ℕ) : ∃ g, Record ([] : List (Field m d S)) g := by
  obtain ⟨g, hl, ho, hs, hp⟩ := writers (items m d) (List.nodup_dedup _)
  refine ⟨g, by simpa [header] using hl, ho.ordered, ?_, ?_, ?_⟩
  · intro i j
    simp [hp j (mem_items j), A_inj.eq_iff, ne i j]
  · intro r
    simp only [List.not_mem_nil, iff_false]
    intro he
    obtain ⟨i, _, he, hi | hi⟩ := hs _ _ he
    · obtain rfl := A_inj hi
      exact reader_ne r rfl he
    · exact ne _ _ hi
  · intro r i he hi
    obtain ⟨j, _, hs, hj | hj⟩ := hs _ _ hi
    · exact (ne _ _ hj.symm).elim
    obtain rfl := B_inj hj
    exact (reader_ne r he hs).elim

/-- The graph after one read that has a writer and passes the conflict test. -/
private def advance (g : Graph) (s : ℕ) (x : Version) :=
  let P := g.sess s ∪ g.past x
  g.push s P ∅ (extend g.le P x)

private theorem advance_le (g : Graph) (s : ℕ) (x : Version) :
    (advance g s x).le = extend g.le (g.sess s ∪ g.past x) x :=
  addWriter_empty _ _

private theorem advance_sess (g : Graph) (s : ℕ) (x : Version) (t : ℕ) :
    (advance g s x).sess t = close (advance g s x).vers (advance g s x).le
      (if t = s then g.sess s ∪ g.past x else g.sess t) := by
  simp only [advance, Graph.sess_push, Finset.union_empty]
  simp only [Graph.push, Finset.union_empty]

private theorem advance_past (g : Graph) (s : ℕ) (x y : Version) :
    (advance g s x).past y = close (advance g s x).vers (advance g s x).le (g.past y) := by
  simp only [advance, Graph.past_push, Finset.notMem_empty, ite_false]
  rfl

private theorem live_read (hl : Live l g) (hx : x ∈ g.vers)
    (hc : conflict g.le (g.sess s) x = false) :
    Live (l ++ [readAt s x]) (advance g s x) := by
  refine ⟨adm_read hl.adm _ _, ?_⟩
  rw [run_concat_of_some hl.run]
  simp [Graph.step, hx, Graph.parents, infer, hl.conflict_union, hc, advance]
  rfl

variable {rs : List (Field m d S)} {r : Field m d S}

/-- The next read can add paths only into second keys. Its parent row at the first
key adds one bit to the session, and the closure preserves that bit. -/
private theorem Record.next (h : Record rs g)
    (hs : ∀ t ∈ rs, t.1.2.val ≤ r.1.2.val) :
    Record (rs ++ [r]) (advance g (reader r) (B r.1)) := by
  let P := g.sess (reader r) ∪ g.past (B r.1)
  let q := advance g (reader r) (B r.1)
  have hb (i : Item m d) (hi : B i ∈ P) (hk : (B i).1 = (B r.1).1) :
      i.2.val ≤ r.1.2.val := by
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨t, ht, he⟩ := h.bound r i (group hk) hi
      exact he.trans (hs t ht)
    · obtain ⟨j, hj, he⟩ := h.ord.mono i _ (h.live.inv.past_le hi)
      rwa [← B_inj hj] at he
  have hc : conflict g.le (g.sess (reader r)) (B r.1) = false := by
    rw [Bool.eq_false_iff, ne_eq, conflict, decide_eq_true_eq]
    rintro ⟨y, hy, hk, hn, he⟩
    obtain ⟨j, rfl, hj⟩ := h.ord.mono _ _ he
    have hj' := hb j (Finset.mem_union_left _ hy) hk
    exact hn (congrArg B (Prod.ext (group hk) (Fin.ext (Nat.le_antisymm hj' hj))))
  have hl : Live (header m d ++ (rs ++ [r]).map read) q := by
    rw [List.map_append, ← List.append_assoc]
    exact live_read h.live (present h.live (i := r.1) (.inr rfl)) hc
  have ho : Ordered m d q.le := by
    rw [show q.le = _ from advance_le _ _ _]
    constructor
    · intro i x y hk he
      simp only [extend_apply, Bool.or_eq_true, Bool.and_eq_true] at he
      rcases he with he | ⟨_, he⟩
      · exact h.ord.fixed i _ _ hk he
      · obtain ⟨j, rfl, _⟩ := h.ord.mono _ _ he
        exact (diff _ _ hk.symm).elim
    · intro i y he
      simp only [extend_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with he | ⟨⟨z, hz, hk, he⟩, hy⟩
      · exact h.ord.mono _ _ he
      obtain ⟨j, rfl, hj⟩ := h.ord.mono _ _ he
      obtain ⟨k, hy, hk'⟩ := h.ord.mono _ _ hy
      exact ⟨k, hy, hj.trans ((hb j hz hk).trans hk')⟩
  have ha (i : Item m d) := ho.close_A hl (present hl (i := i) (.inl rfl))
  refine ⟨hl, ho, ?_, ?_, ?_⟩
  · intro i j
    rw [advance_past, ha i, h.past]
  · intro t
    rw [advance_sess, ha t.1, List.mem_append, List.mem_singleton]
    by_cases ht : reader t = reader r
    · rw [ite_eq_left ht, Finset.mem_union, h.past, ← ht, h.seen]
      exact or_congr Iff.rfl ⟨fun he => field_eq he ht, fun he => congrArg Prod.fst he⟩
    · have hn : t ≠ r := fun he => ht (congrArg reader he)
      rw [ite_eq_right ht, h.seen, or_iff_left hn]
  · intro t i hi he
    rw [advance_sess, close, Finset.mem_filter] at he
    obtain ⟨_, y, hy, hk, he⟩ := he
    obtain ⟨j, rfl, hj⟩ := ho.mono _ _ he
    have heq := (group hk).trans hi
    suffices (B j ∈ g.sess (reader t) ∨ B j ∈ g.past (B r.1)) by
      rcases this with hm | hm
      · obtain ⟨u, hu, hv⟩ := h.bound t j heq hm
        exact ⟨u, List.mem_append_left _ hu, hj.trans hv⟩
      · obtain ⟨k, he, hv⟩ := h.ord.mono _ _ (h.live.inv.past_le hm)
        rw [← B_inj he] at hv
        exact ⟨r, by simp, hj.trans hv⟩
    split at hy
    next ht => rw [ht]; exact Finset.mem_union.mp hy
    next => exact Or.inl hy

private theorem record (R : Field m d S → Bool) : ∃ g, Record (fields R) g := by
  have hs := sorted R
  generalize fields R = rs at *
  induction rs using List.reverseRecOn with
  | nil => exact initial m d S
  | append_singleton rs r ih =>
    obtain ⟨hp, _, ht⟩ := List.pairwise_append.mp hs
    obtain ⟨g, hg⟩ := ih hp
    exact ⟨_, hg.next fun t hm => ht t hm r (by simp)⟩

/-! ### A common continuation that reads one field -/

/-- Session `S` puts the first version below the second one. The last read tests
whether the second version is in the frontier of session `s`. -/
def probe (S s : ℕ) (i j : Item m d) :=
  [readAt S (A i), readAt S (A j), readAt s (A i)]

private theorem stale_probe (R : Field m d S → Bool) (s : ℕ) (i j : Item m d) :
    Admissible.stale d (input R ++ probe S s i j) := by
  rw [input, List.append_assoc]
  apply stale_reads
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨_, r.1, Or.inr rfl⟩
  simp only [probe, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨_, i, Or.inl rfl⟩
  · exact ⟨_, j, Or.inl rfl⟩
  · exact ⟨_, i, Or.inl rfl⟩

private theorem Ordered.free (h : Ordered m d g.le) (s : ℕ) (i : Item m d) :
    conflict g.le (g.sess s) (A i) = false := by
  rw [Bool.eq_false_iff, ne_eq, conflict, decide_eq_true_eq]
  rintro ⟨y, _, hk, hn, he⟩
  exact hn (h.fixed i _ _ hk he).symm

private theorem probe_failure (hl : Live l g) (ho : Ordered m d g.le)
    (hi : A i ∈ g.vers) (hj : A j ∈ g.vers) (hk : (A i).1 = (A j).1) (hne : i ≠ j)
    (he : g.sess S = ∅) (hs : s ≠ S) :
    checker.run (l ++ probe S s i j) = none ↔ A j ∈ g.sess s := by
  let q := advance g S (A i)
  have hq : Live (l ++ [readAt S (A i)]) q := live_read hl hi (ho.free S i)
  have eq : q.le = g.le := by
    rw [show q.le = _ from advance_le _ _ _, he, Finset.empty_union, hl.inv.extend_past]
  have oq : Ordered m d q.le := eq.symm ▸ ho
  have vq : q.vers = g.vers := Finset.union_empty _
  have sq (t : ℕ) : q.sess t = if t = S then g.past (A i) else g.sess t := by
    rw [show q.sess t = _ from advance_sess _ _ _ _, eq, vq, he, Finset.empty_union]
    split
    · exact (hl.inv.past _).closed hl.inv
    · exact (hl.inv.sess _).closed hl.inv
  let u := advance q S (A j)
  have hj' : A j ∈ q.vers := vq.symm ▸ hj
  have hu : Live (l ++ [readAt S (A i)] ++ [readAt S (A j)]) u :=
    live_read hq hj' (oq.free S j)
  have path : u.le (A i) (A j) = true := by
    rw [show u.le = _ from advance_le _ _ _, extend_apply, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine Or.inr ⟨⟨A i, Finset.mem_union_left _ ?_, hk, hq.inv.refl (vq.symm ▸ hi)⟩,
      hq.inv.refl hj'⟩
    rw [sq, ite_eq_left rfl]
    exact hl.inv.past_self hi
  have ends {x y : Version} (h : u.le x y = true) (hy : y.1 = (A i).1) :
      x = y ∨ A j = y := by
    rw [show u.le = _ from advance_le _ _ _, extend_apply, Bool.or_eq_true,
      Bool.and_eq_true] at h
    exact h.imp (oq.fixed i _ _ hy) (fun h => oq.fixed i _ _ hy h.2)
  rw [probe, List.append_cons, List.append_cons, hu.read_failure,
    conflict, decide_eq_true_eq]
  have su : u.sess s = close u.vers u.le (g.sess s) := by
    rw [show u.sess s = _ from advance_sess _ _ _ _, ite_eq_right hs, sq, ite_eq_right hs]
  rw [su]
  constructor
  · rintro ⟨y, hy, hyk, hyn, hp⟩
    obtain rfl : A j = y := (ends hp hyk).resolve_left (Ne.symm hyn)
    obtain ⟨_, z, hz, hzk, he⟩ := Finset.mem_filter.mp hy
    have heq := (ends he (hzk.trans hk.symm)).elim id id
    exact heq.symm ▸ hz
  · intro hm
    have hv := (hu.inv.le_mem path).2
    exact ⟨A j, Finset.mem_filter.mpr ⟨hv, A j, hm, rfl, hu.inv.refl hv⟩, hk.symm,
      fun e => hne (A_inj e.symm), path⟩

/-- The probe fails exactly when the selected field is true. The first two reads
use a fresh session index outside the name limit on the prefixes. -/
theorem sat_probe_iff (R : Field m d S → Bool) (hs : m * d ≤ S) (r : Field m d S)
    (i : Item m d) (hk : i.1 = r.1.1) (hne : i ≠ r.1) :
    ofTrace (input R ++ probe S (reader r) i r.1) ⊨ .cc ↔ R r = false := by
  obtain ⟨g, h⟩ := record R
  have hl : Live (input R) g := h.live
  have he := hl.empty_session (s := S) fun a ha => ((names R hs a ha).1).ne
  have hf := probe_failure hl h.ord (present h.live (i := i) (.inl rfl))
    (present h.live (i := r.1) (.inl rfl)) (by simp [A, hk]) hne he (reader_lt r).ne
  rw [h.seen, mem_fields] at hf
  rw [← monitors_writerFirst _ (stale_probe R _ _ _).1, verdictAfter_eq_true_iff,
    Bool.eq_false_iff, ne_eq, ← hf]
  cases checker.run (input R ++ probe S (reader r) i r.1) <;> simp
  · rfl
  · exact ⟨_, rfl⟩

private theorem distinguishable (hd : 2 ≤ d) (hs : m * d ≤ S)
    (R R' : Field m d S → Bool) (hne : R ≠ R') :
    Distinguishable .cc (Admissible.stale d) (input R) (input R') := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  let v : Fin d := ⟨if r.1.2.val = 0 then 1 else 0, by split <;> omega⟩
  let i : Item m d := (r.1.1, v)
  have hi : i ≠ r.1 := by
    intro e
    have hv : v.val = r.1.2.val := congrArg (fun a : Item m d => a.2.val) e
    simp only [v] at hv
    split at hv <;> omega
  refine ⟨probe S (reader r) i r.1, stale_probe _ _ _ _, stale_probe _ _ _ _, ?_⟩
  rw [sat_probe_iff R hs r i rfl hi, sat_probe_iff R' hs r i rfl hi]
  cases h : R r <;> cases h' : R' r <;> simp_all

end Subsets

/-- Let `2 ≤ d`, `d ≤ V` and `(K / 2) * d ≤ S`. Every checker correct for CC on all
of `Admissible.stale d` needs at least `d * (K / 2) * (S - d)` bits on the inputs
with `NamesBelow S K V`. Only the measured prefixes have these name limits.
The probes use session `S`. -/
theorem needsBits_subsets (d K V S : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) (hs : K / 2 * d ≤ S) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (d * (K / 2) * (S - d)) := by
  refine NeedsBits.of_distinguishable_card Subsets.input (fun R =>
    ⟨Subsets.stale_input R, (Subsets.names R hs).mono le_rfl (by omega) hv⟩)
    (Subsets.distinguishable hd hs) ?_
  simp [Subsets.Field, Subsets.Item, Nat.mul_comm d (K / 2)]

/-- The comparison factor for a value limit equal to the window size. -/
def windowFactor (K : ℕ) : ℕ := 3 * (1 + min (K + 2) 7 * (K + 1))

/-- The number of rows is at most `(K + 2) * (S - d)`. The writer limit also gives
`K * d ≤ 2 * S + d`. Thus there are at most `3 * S + d ≤ 7 * (S - d)` rows. -/
private theorem bits_le {d K S : ℕ} (hk : 2 ≤ K) (hs : 2 * d ≤ S)
    (hw : K / 2 * d ≤ S) :
    bits d K d S ≤ windowFactor K * (d * (K / 2) * (S - d)) + 1 := by
  have hd : d ≤ S - d := by omega
  have hv : Nat.clog 2 (d + 1) ≤ S - d :=
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self).trans hd
  have hr : S + K * d ≤ min (K + 2) 7 * (S - d) := by
    have hkd := Nat.mul_le_mul_right d (show K ≤ 2 * (K / 2) + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hkd
    have h := Nat.mul_le_mul_left K hd
    rcases le_total (K + 2) 7 with he | he
    · rw [min_eq_left he, Nat.add_mul]
      omega
    · rw [min_eq_right he]
      omega
  have hc := Nat.mul_le_mul_right d (show K ≤ 3 * (K / 2) by omega)
  unfold bits rowBits windowFactor
  apply Nat.add_le_add_right
  calc
    _ ≤ K * d * (S - d) + (min (K + 2) 7 * (S - d)) * (K * d * (K + 1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hv) (Nat.mul_le_mul_right _ hr)
    _ = K * d * ((1 + min (K + 2) 7 * (K + 1)) * (S - d)) := by ring
    _ ≤ 3 * (K / 2) * d * ((1 + min (K + 2) 7 * (K + 1)) * (S - d)) :=
      Nat.mul_le_mul_right _ hc
    _ = _ := by ring

/-- For `2 ≤ K`, the bit bounds are tight in the session limit `S` and window size
`d` together. The value limit is `d`. Assume `2 ≤ d`, `2 * d ≤ S` and `(K / 2) * d ≤ S`.
The factor `3 * (1 + min (K + 2) 7 * (K + 1))` depends only on the key limit.
The additive term is one bit. Each checker in the lower bound must be correct for CC
on all of `Admissible.stale d`. -/
theorem tightBits_window (K : ℕ) (hk : 2 ≤ K) :
    ∀ d S, 2 ≤ d → 2 * d ≤ S → K / 2 * d ≤ S →
      (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K d l)
        (windowFactor K * (d * (K / 2) * (S - d)) + 1) ∧
      NeedsBits .cc (Admissible.stale d)
        (fun l => Admissible.stale d l ∧ NamesBelow S K d l) (d * (K / 2) * (S - d)) :=
  fun d S hd hs hw =>
    ⟨(usesBits_code d K d S).mono_bits (bits_le hk hs hw),
      needsBits_subsets d K d S hd le_rfl hw⟩

/-- For a fixed window size and value limit `d ≥ 2`, the bounds are tight in `S`
on the stated range. The factor depends only on `K`, and the additive term is one bit.
These constants work for every such `d`. -/
theorem tightBits_window_fixed (d K : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ K) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (S : {s : ℕ // 2 * d ≤ s ∧ K / 2 * d ≤ s}) l =>
        Admissible.stale d l ∧ NamesBelow S.val K d l)
      (fun S => d * (K / 2) * (S.val - d)) (windowFactor K) 1 :=
  ⟨fun S => (tightBits_window K hk d S.val hd S.property.1 S.property.2).1,
    fun S => (tightBits_window K hk d S.val hd S.property.1 S.property.2).2⟩

end IsolationMonitoring.Optimal.CC.Window
