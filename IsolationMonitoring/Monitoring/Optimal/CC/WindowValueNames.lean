module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowValueCount
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowTags

/-!
# Bits for the names of the live CC versions

Each of `K` keys has `p` positions with one session per position. Each session
writes two different values in two rounds. The possible values of different
positions of one key are disjoint. A read in that session can distinguish its
first and second values. Both versions stay in a window of size at least `2 * p`.

`needsBits_rounds` applies the count of first and second codes to these inputs.
It gives a lower bound for large value limits even at fixed depth.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker History ManyKeys Staleness
open Tags (Good)

namespace ValueCount

variable {d K p R S V : ℕ} {l : List (Arrival ℕ ℕ)} {g : Graph}

/-- A key and a position on that key. -/
abbrev Place (K p : ℕ) := Fin K × Fin p

/-- One session per position. -/
def session (i : Place K p) := Subsets.writer i

/-- Digit zero selects the extra value in each block for the second round. -/
def digit : Option (Fin R) → Fin (R + 1) := (finSuccEquiv R).symm

/-- Each position uses a separate block of values on its key. -/
def name (i : Place K p) (v : Option (Fin R)) : Version :=
  (i.1.val, (finProdFinEquiv (i.2, digit v)).val)

/-- Execute the writes for the positions in `is`. -/
def emit (y : Place K p → Option (Fin R)) (is : List (Place K p)) :=
  is.map fun i => writeAt (session i) (name i (y i))

/-- Write once at every position. -/
def round (y : Place K p → Option (Fin R)) := emit y (Subsets.items K p)

private theorem name_inj {i j : Place K p} {v w : Option (Fin R)}
    (he : name i v = name j w) : i = j ∧ v = w := by
  obtain ⟨hk, hn⟩ := Prod.mk.inj he
  have h : (i.2, digit v) = (j.2, digit w) := finProdFinEquiv.injective (Fin.ext hn)
  exact ⟨Prod.ext (Fin.ext hk) (Prod.mk.inj h).1,
    (finSuccEquiv R).symm.injective (Prod.mk.inj h).2⟩

private theorem written_iff {y : Place K p → Option (Fin R)} {a : Version} :
    (∃ e ∈ round y, e.txn.lastWrite a.1 = some a.2) ↔ ∃ i, a = name i (y i) := by
  constructor
  · rintro ⟨e, he, hw⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    have hm : a ∈ (writeAt (session i) (name i (y i))).txn.writes := Txn.mem_writes.mpr hw
    exact ⟨i, by simpa using hm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨i, Subsets.mem_items i, rfl⟩, Txn.mem_writes.mp (by simp)⟩

private theorem names (y : Place K p → Option (Fin R)) (hk : K * p ≤ S)
    (hv : p * (R + 1) ≤ V) : NamesBelow S K V (round y) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  refine ⟨Subsets.writer_lt i hk, ?_⟩
  intro o ho
  obtain rfl := List.mem_singleton.mp ho
  exact ⟨i.1.isLt, (finProdFinEquiv (i.2, digit (y i))).isLt.trans_le hv⟩

/-- The path test in a session row of the full graph. -/
private def Marked (g : Graph) (s : ℕ) (a : Version) (t : Option ℕ) :=
  Hits g.le (g.sess s) a t

private theorem write_marks {b : Version} {s : ℕ} (h : Good d l g) (hb : b ∉ g.vers) :
    let q := g.push s (g.sess s) {b} g.le
    Marked q s b (some b.1) ∧ ¬ Marked q s b none ∧
    (∀ a : Version, b.1 = a.1 → Marked g s a (some b.1) → Marked q s a none) ∧
    ∀ u, u ≠ s → ∀ a t, Marked q u a t ↔ Marked g u a t := by
  let q := g.push s (g.sess s) {b} g.le
  have hq : Good d (l ++ [writeAt s b]) q := h.write s hb
  have spec (u a t) : Marked q u a t ↔
      Hits q.le (if u = s then g.sess s ∪ {b} else g.sess u) a t := by
    unfold Marked
    rw [show q.sess u = _ from Graph.sess_push _ _ _ _ _ _]
    exact hits_close hq.live.inv hq.live.acyclic
  have hf : ∀ y ∈ g.vers, y ∉ ({b} : Finset Version) :=
    fun y hy e => hb (Finset.mem_singleton.mp e ▸ hy)
  have here (a t) : Marked q s a t ↔ Hits g.le (g.sess s) a t ∨
      (a = b ∨ ∃ y ∈ g.sess s, g.le a y = true) ∧ Tag a t b.1 (b ≠ a) := by
    rw [spec, ite_eq_left rfl]
    exact (hits_new (extends_old h.live.inv) hf).trans (by simp)
  refine ⟨(here _ _).mpr (.inr ⟨.inl rfl, .inl rfl⟩), ?_, ?_, ?_⟩
  · intro hm
    rcases (here _ _).mp hm with ⟨_, _, he, _⟩ | ⟨_, ht⟩
    · exact hb (h.live.inv.le_mem he).1
    · simp [Tag] at ht
  · intro a hk ha
    obtain ⟨y, hy, _, hr⟩ := hits_key.mp ha
    exact (here _ _).mpr (.inr ⟨.inr ⟨y, hy, hr⟩,
      .inr ⟨rfl, hk, fun e => hb (e ▸ (h.live.inv.le_mem hr).1)⟩⟩)
  · intro u hu a t
    rw [spec, ite_eq_right hu]
    exact hits_old fun y hy => hf _ (h.live.inv.sess_mem hy)

private theorem emit_marks (y : Place K p → Option (Fin R)) (is : List (Place K p))
    (hn : is.Nodup) (h : Good d l g) (hf : ∀ i ∈ is, name i (y i) ∉ g.vers) :
    ∃ q, Good d (l ++ emit y is) q ∧
      (∀ i ∈ is, Marked q (session i) (name i (y i)) (some i.1.val) ∧
        ¬ Marked q (session i) (name i (y i)) none ∧
        ∀ a : Version, i.1.val = a.1 → Marked g (session i) a (some i.1.val) →
          Marked q (session i) a none) ∧
      ∀ i ∉ is, ∀ a t, Marked q (session i) a t ↔ Marked g (session i) a t := by
  induction is generalizing l g with
  | nil => exact ⟨g, by simpa [emit] using h, by simp, by simp⟩
  | cons i is ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have hb := hf i List.mem_cons_self
    have hq := h.write (session i) hb
    obtain ⟨q, hq', hm, hu⟩ := ih hn hq (by
      intro j hj he
      rcases Finset.mem_union.mp he with he | he
      · exact hf j (List.mem_cons_of_mem _ hj) he
      · exact hi ((name_inj (Finset.mem_singleton.mp he)).1 ▸ hj))
    obtain ⟨hown, hnew, hold, hother⟩ := write_marks (s := session i) h hb
    have hsid {j : Place K p} (he : j ≠ i) : session j ≠ session i :=
      fun e => he (Subsets.writer_inj e)
    refine ⟨q, by simpa [emit, List.append_assoc] using hq', ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨(hu _ hi _ _).mpr hown, mt (hu _ hi _ _).mp hnew,
          fun a hk ha => (hu _ hi _ _).mpr (hold a hk ha)⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hm _ hj
        exact ⟨h₁, h₂, fun a hk ha => h₃ a hk
          ((hother _ (hsid fun e => hi (e ▸ hj)) _ _).mpr ha)⟩
    · intro j hj a t
      rw [List.mem_cons, not_or] at hj
      exact (hu j hj.2 a t).trans (hother _ (hsid hj.1) _ _)

variable {x : Place K p → Fin R} {y : Place K p → Option (Fin R)}

/-- The first round uses only nonzero digits. -/
def first (x : Place K p → Fin R) := round (fun i => some (x i))

/-- Write one more value in each session. -/
def both (x : Place K p → Fin R) (y : Place K p → Option (Fin R)) := first x ++ round y

private theorem first_marks (x : Place K p → Fin R) (d : ℕ) :
    ∃ g, Good d (first x) g ∧
      ∀ i, Marked g (session i) (name i (some (x i))) (some i.1.val) := by
  have h : Good d [] Graph.empty := ⟨⟨Admissible.writerFirst_nil, fresh_nil _⟩, rfl⟩
  obtain ⟨q, hq, hm, _⟩ := emit_marks (fun i => some (x i)) (Subsets.items K p)
    (List.nodup_dedup _) h (by simp [Graph.empty])
  exact ⟨q, hq, fun i => (hm i (Subsets.mem_items i)).1⟩

private theorem both_marks (h : Fresh x y) (d : ℕ) :
    ∃ g, Good d (both x y) g ∧ ∀ i, ¬ Marked g (session i) (name i (y i)) none ∧
      Marked g (session i) (name i (some (x i))) none := by
  obtain ⟨g, hg, hx⟩ := first_marks x d
  obtain ⟨q, hq, hm, _⟩ := emit_marks y (Subsets.items K p) (List.nodup_dedup _) hg (by
    intro i _ hi
    obtain ⟨j, he⟩ := written_iff.mp ((vers_run hg.run _).mp hi)
    obtain ⟨rfl, he⟩ := name_inj he
    exact h _ he)
  refine ⟨q, hq, fun i => ?_⟩
  obtain ⟨_, h₁, h₂⟩ := hm i (Subsets.mem_items i)
  exact ⟨h₁, h₂ _ rfl (hx i)⟩

private theorem occurs (i : Place K p) (v : Option (Fin R)) :
    (name i v).2 ∈ versions (both x y) i.1.val ↔ v = some (x i) ∨ v = y i := by
  have mem (u : Place K p → Option (Fin R)) :
      (∃ e ∈ round u, e.txn.lastWrite i.1.val = some (name i v).2) ↔ v = u i := by
    refine (written_iff (a := name i v) (y := u)).trans ?_
    constructor
    · rintro ⟨j, he⟩
      obtain ⟨rfl, h⟩ := name_inj he
      exact h
    · exact fun h => ⟨i, h ▸ rfl⟩
  simp only [mem_versions, both, first, List.mem_append, or_and_right, exists_or, mem]

private theorem fresh_read (hd : 2 * p ≤ d) (hg : Good d (both x y) g)
    (i : Place K p) (v : Option (Fin R)) (hv : v = some (x i) ∨ v = y i) :
    Admissible.stale d (both x y ++ [Probes.read (session i) (name i v)]) := by
  let vals (u : Place K p → Option (Fin R)) :=
    Finset.univ.image fun j : Fin p => (name (i.1, j) (u (i.1, j))).2
  have size (u) : (vals u).card ≤ p :=
    Finset.card_image_le.trans (by simp)
  have sub (u : Place K p → Option (Fin R)) (b : ℕ)
      (h : ∃ e ∈ round u, e.txn.lastWrite i.1.val = some b) : b ∈ vals u := by
    obtain ⟨⟨k, j⟩, he⟩ := (written_iff (a := (i.1.val, b))).mp h
    obtain ⟨hk, hb⟩ := Prod.mk.inj he
    obtain rfl : i.1 = k := Fin.ext hk
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hb.symm⟩
  have bound : (versions (both x y) i.1.val).length ≤ d := by
    rw [← List.toFinset_card_of_nodup (versions_nodup hg.adm.1.1 _)]
    let a := fun j => some (x j)
    have hs := (Finset.card_union_le (vals a) (vals y)).trans (Nat.add_le_add (size a) (size y))
    refine (Finset.card_le_card (t := vals a ∪ vals y) ?_).trans (hs.trans (by omega))
    intro b hb
    rw [List.mem_toFinset, mem_versions, both, first] at hb
    simp only [List.mem_append, or_and_right, exists_or] at hb
    exact Finset.mem_union.mpr (hb.imp (sub a b) (sub y b))
  refine stale_append_read_iff.mpr ⟨hg.adm, ?_⟩
  change (name i v).2 ∈ (versions (both x y) i.1.val).take d
  rw [List.take_of_length_le bound]
  exact (occurs i v).mpr hv

/-- Suppose two inputs have fresh second rounds. A value occurs at the same
position in opposite rounds. For `2 * p ≤ d`, the inputs are distinguishable
for CC on `Admissible.stale d`. The proof uses a read in the writer session.
The read succeeds only on the input that writes this value in the second round. -/
theorem separate {z : Place K p → Fin R} {v : Place K p → Option (Fin R)}
    (hd : 2 * p ≤ d) (h : Fresh x y) (h' : Fresh z v)
    (i : Place K p) (hi : y i = some (z i)) :
    Distinguishable .cc (Admissible.stale d) (both x y) (both z v) := by
  obtain ⟨g, hg, hn⟩ := both_marks h d
  obtain ⟨g', hg', hn'⟩ := both_marks h' d
  have ha := fresh_read hd hg i (y i) (.inr rfl)
  have hb := fresh_read hd hg' i (y i) (.inl hi)
  refine ⟨_, ha, hb, ?_⟩
  rw [← monitors_writerFirst _ ha.1, ← monitors_writerFirst _ hb.1,
    verdictAfter_eq_true_iff, verdictAfter_eq_true_iff]
  have left : checker.run (both x y ++ [Probes.read (session i) (name i (y i))]) ≠ none :=
    fun e => (hn i).1 (hits_conflict.mpr ((hg.live.read_failure _ _).mp e))
  have right := (hg'.live.read_failure (session i) (name i (y i))).mpr
    (hits_conflict.mp (by rw [hi]; exact (hn' i).2))
  intro eq
  obtain ⟨q, hq⟩ := eq.mp (Option.ne_none_iff_exists'.mp left)
  exact Option.some_ne_none _ (hq.symm.trans right)

/-- Use two rounds on `K` keys with `p` positions per key and one session per
position. Assume `K * p = 2 * q ≤ B`, `B > 0`, `2 * p ≤ d`, `K * p ≤ S`
and `p * (B ^ 4 + 1) ≤ V`. Take any checker correct for CC on all of
`Admissible.stale d`. Each `b`-bit code for its states on admissible inputs
with `NamesBelow S K V` must satisfy `B ^ q ≤ 2 ^ b`. -/
theorem needsBits_rounds {q B : ℕ} (he : K * p = 2 * q) (hb : K * p ≤ B)
    (hp : 0 < B) (hd : 2 * p ≤ d) (hs : K * p ≤ S) (hv : p * (B ^ 4 + 1) ≤ V)
    {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .cc (Admissible.stale d)) {b : ℕ}
    (hc : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    B ^ q ≤ 2 ^ b := by
  obtain ⟨enc, hinj⟩ := hc
  let f (x : Place K p → Fin (B ^ 4)) := enc (C.run (first x))
  let g (x : Place K p → Fin (B ^ 4)) (y : Place K p → Option (Fin (B ^ 4))) :=
    enc (C.run (both x y))
  have ok (x : Place K p → Fin (B ^ 4)) : Admissible.stale d (first x) ∧
      NamesBelow S K V (first x) := by
    obtain ⟨_, hg, _⟩ := first_marks x d
    exact ⟨hg.adm, names _ hs hv⟩
  have ok' {x : Place K p → Fin (B ^ 4)} {y} (h : Fresh x y) :
      Admissible.stale d (both x y) ∧ NamesBelow S K V (both x y) := by
    obtain ⟨_, hg, _⟩ := both_marks h d
    exact ⟨hg.adm, namesBelow_append.mpr ⟨(ok x).2, names y hs hv⟩⟩
  have hj : Fintype.card (Place K p) = K * p := by simp [Place]
  apply count_rounds (hj.trans he) (hj.trans_le hb) hp f g
  · intro x z y _ _ h
    exact congrArg enc (run_append_of_run_eq (hinj _ _ (ok x) (ok z) h) (round y))
  · intro x z y v h h' i hi hcode
    exact hm.run_ne_of_distinguishable (separate hd h h' i hi)
      (hinj _ _ (ok' h) (ok' h') hcode)

end ValueCount

end IsolationMonitoring.Optimal.CC.Window
