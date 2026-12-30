module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowLower

/-!
# Independent key tags for CC with more values than window positions

Each source version has one writer. For each source and target key, a new session
reads the source and writes the target key. Its next transaction writes a signal
on the signal key of this target. Each reader can read the signal or skip it. The signal lets
the reader see the target without imposing an order on the target writers.

A probe puts the target versions in one reader's frontier below a new writer.
It then tests whether the source reaches that writer. Thus a version outside
the window can still affect a verdict through its key tag.

`Tags.records_tags` locates each choice in the window state. `Tags.sat_probe_iff`
gives the CC verdict after each probe. `needsBits_tags` counts the independent
choices for each reader, source version and target key.

`prefixFrom` also permits a smaller set of links. The first `c` source numbers
can send signals. This needs only `c` distinct values on each target and signal key.
`sat_prefix_iff` tests a link from this set.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History OnlineChecker ManyKeys Staleness
open Txn (writes mem_writes)

namespace Tags

variable {d s u k : ℕ} {l : List (Arrival ℕ ℕ)} {g : Graph} {a x b y z : Version}
  {P : Finset Version}

/-- A successful run on an input with the given staleness bound. -/
structure Good (d : ℕ) (l : List (Arrival ℕ ℕ)) (g : Graph) : Prop where
  /-- Each read is admissible at depth `d`. -/
  adm : Admissible.stale d l
  /-- The graph is the result of the full checker. -/
  run : checker.run l = some g

theorem Good.live (h : Good d l g) : Live l g := ⟨h.adm.1.noLateWriter, h.run⟩

/-- After a successful full run on `Admissible.stale d`, a pair absent from
`g.vers` occurs in no external read and no last write of the input. -/
theorem Good.unused (h : Good d l g) (hb : b ∉ g.vers) : Unused l b := by
  intro a ha
  refine ⟨fun he => hb ?_, fun hw => hb ((vers_run h.run _).mpr ⟨a, ha, hw⟩)⟩
  exact (vers_run h.run _).mpr (readsResolved_ofTrace_iff.mp h.adm.1.readsResolved a ha b he)

theorem Good.write (h : Good d l g) (s : ℕ) (hb : b ∉ g.vers) :
    Good d (l ++ [writeAt s b]) (g.push s (g.sess s) {b} g.le) := by
  have hn := (h.unused hb).adm_write h.live.adm s
  refine ⟨Admissible.stale_iff.mpr ⟨hn.1, hn.2.1,
    fresh_concat.mpr ⟨h.adm.2, by simp⟩⟩, ?_⟩
  rw [run_concat_of_some h.run]
  have e : (writeAt s b).sid = s := rfl
  simp [Graph.step, Graph.parents, infer, e]
  rfl

private theorem Good.copy (h : Good d l g) (hs : g.sess s = ∅) (hb : b ∉ g.vers)
    (ha : a.2 ∈ (versions l a.1).take d) :
    Good d (l ++ [readWriteAt s a b]) (g.push s (g.past a) {b} g.le) := by
  have hva := (vers_run h.run a).mpr (mem_versions.mp (List.mem_of_mem_take ha))
  have hn := (h.unused hb).adm_readWrite h.live.adm s (fun e => hb (e.symm ▸ hva))
  refine ⟨Admissible.stale_iff.mpr ⟨hn.1, hn.2.1, fresh_concat.mpr ⟨h.adm.2, ?_⟩⟩, ?_⟩
  · simpa using ha
  · rw [run_concat_of_some h.run, h.live.first_step (a := readWriteAt s a b) hs
      (reads_readWriteAt _ _ _), writes_readWriteAt]
    rfl

/-- A session tag records a path from the source to some version of the key. -/
def Has (g : Graph) (s : ℕ) (x : Version) (k : ℕ) :=
  Hits g.le (g.sess s) x (some k)

/-- A source writer has no strict predecessor. -/
private def Root (g : Graph) (x : Version) := ∀ y, g.le y x = true → y = x

/-- A signal writer has no strict successor. -/
private def End (g : Graph) (z : Version) := ∀ y, g.le z y = true → y = z

private theorem Root.push (h : Root g x) (hx : x ≠ b) (s : ℕ) (P : Finset Version) :
    Root (g.push s P {b} g.le) x := by
  intro y he
  exact h y (by simpa [Graph.push, addWriter_apply, hx] using he)

private theorem new_end (h : Good d l g) (hz : z ∉ g.vers) (s : ℕ) (P : Finset Version) :
    End (g.push s P {z} g.le) z := by
  intro y he
  simp only [Graph.push, addWriter_iff, Finset.mem_singleton] at he
  exact (he.resolve_left fun e => hz (h.live.inv.le_mem e).1).1

private theorem keep_has {w : List (Arrival ℕ ℕ)} (h : Good d l g)
    (hq : Good d w (g.push s P {b} g.le)) (hb : b ∉ g.vers) (hu : u ≠ s) :
    Has (g.push s P {b} g.le) u x k ↔ Has g u x k := by
  unfold Has
  rw [Graph.sess_push, ite_eq_right hu]
  refine (hits_close hq.live.inv hq.live.acyclic (F := g.sess u)).trans ?_
  exact hits_old (W := {b}) fun y hy he =>
    hb (Finset.mem_singleton.mp he ▸ h.live.inv.sess_mem hy)

private theorem key_write (h : Good d l g) (hb : b ∉ g.vers) (hx : x ≠ b) :
    Hits (addWriter g.le P {b}) (P ∪ {b}) x (some k) ↔ Hits g.le P x (some k) ∨
      (∃ y ∈ P, g.le x y = true) ∧ b.1 = k := by
  have hf : ∀ y ∈ g.vers, y ∉ ({b} : Finset Version) :=
    fun y hy he => hb (Finset.mem_singleton.mp he ▸ hy)
  rw [hits_new (extends_old h.live.inv) hf]
  simp [Tag, hx, @eq_comm ℕ k]

/-- Read a signal in a session and add the inferred paths into that signal. -/
private def hear (g : Graph) (s : ℕ) (z : Version) :=
  let F := g.sess s ∪ g.past z
  g.push s F ∅ (extend g.le F z)

private theorem hear_le (g : Graph) (s : ℕ) (z : Version) :
    (hear g s z).le = extend g.le (g.sess s ∪ g.past z) z := addWriter_empty _ _

private theorem End.hear_end (hz : End g z) (s : ℕ) : End (hear g s z) z := by
  intro y he
  rw [hear_le, extend_apply, Bool.or_eq_true, Bool.and_eq_true] at he
  exact hz _ (he.elim id And.right)

private theorem hear_other (hz : End g z) (hy : y ≠ z) :
    (hear g s z).le x y = true ↔ g.le x y = true := by
  rw [hear_le, extend_apply, Bool.or_eq_true, Bool.and_eq_true]
  exact or_iff_left fun e => hy (hz _ e.2)

private theorem Good.hear_good (h : Good d l g) (hz : End g z)
    (hv : z.2 ∈ (versions l z.1).take d) (s : ℕ) :
    Good d (l ++ [Probes.read s z]) (hear g s z) := by
  have hm := (vers_run h.run z).mpr (mem_versions.mp (List.mem_of_mem_take hv))
  have hn : conflict g.le (g.sess s ∪ g.past z) z = false := by
    rw [Bool.eq_false_iff, ne_eq, conflict, decide_eq_true_eq]
    exact fun ⟨y, _, _, hy, he⟩ => hy (hz _ he)
  refine ⟨stale_append_read_iff.mpr ⟨h.adm, hv⟩, ?_⟩
  rw [run_concat_of_some h.run]
  simp [Graph.step, Graph.parents, infer, hear, hm, hn]
  rfl

private theorem hear_hits {w : List (Arrival ℕ ℕ)}
    (hq : Good d w (hear g s z)) (hz : End g z) (hk : k ≠ z.1) :
    (Has (hear g s z) u x k ↔ Has g u x k ∨ u = s ∧ Hits g.le (g.past z) x (some k)) ∧
    (Hits (hear g s z).le ((hear g s z).past z) x (some k) ↔
      Hits g.le (g.past z) x (some k)) := by
  have keep (F : Finset Version) : Hits (hear g s z).le F x (some k) ↔
      Hits g.le F x (some k) := by
    rw [hits_key, hits_key]
    apply exists_congr
    intro y
    refine and_congr_right fun _ => and_congr_right fun he => ?_
    exact hear_other hz (fun e => hk (he.symm.trans (congrArg Prod.fst e)))
  constructor
  · unfold Has
    rw [show (hear g s z).sess u = _ from Graph.sess_push _ _ _ _ _ _]
    erw [hits_close hq.live.inv hq.live.acyclic, keep]
    by_cases hu : u = s
    · subst u
      simp [hits_key, or_and_right, exists_or]
    · simp [hu]
  · rw [show (hear g s z).past z = _ from Graph.past_push _ _ _ _ _ _]
    erw [hits_close hq.live.inv hq.live.acyclic, keep]
    simp

/-- One transaction for each selected reader of a signal. -/
def reads (z : Version) (ss : List ℕ) := ss.map fun s => Probes.read s z

private theorem Good.signal (h : Good d l g) (hz : End g z)
    (hv : z.2 ∈ (versions l z.1).take d) (ss : List ℕ) :
    ∃ q, Good d (l ++ reads z ss) q ∧ q.vers = g.vers ∧
      (∀ x, x ≠ z → Root g x → Root q x) ∧
      ∀ s x k, k ≠ z.1 →
        (Has q s x k ↔ Has g s x k ∨ s ∈ ss ∧ Hits g.le (g.past z) x (some k)) := by
  induction ss generalizing l g with
  | nil => exact ⟨g, by simpa [reads] using h, rfl, by simp, by simp⟩
  | cons s ss ih =>
    have hm := h.hear_good hz hv s
    have hv' : z.2 ∈ (versions (l ++ [Probes.read s z]) z.1).take d := by
      rw [versions_concat]
      exact hv
    obtain ⟨q, hq, he, hr, ht⟩ := ih hm (hz.hear_end s) hv'
    rw [reads, List.map_cons, List.append_cons]
    refine ⟨q, hq, he.trans (Finset.union_empty _), fun x hx hroot =>
      hr x hx (fun y hy => hroot y ((hear_other hz hx).mp hy)), ?_⟩
    intro u x k hk
    rw [ht u x k hk, (hear_hits hm hz hk).1, (hear_hits (u := u) hm hz hk).2,
      List.mem_cons, or_and_right, or_assoc]

/-- A separate session writes the target, then the signal. -/
def send (s : ℕ) (a b z : Version) (ss : List ℕ) :=
  [readWriteAt s a b, writeAt s z] ++ reads z ss

private theorem Good.send_tags (h : Good (d + 1) l g) (hs : g.sess s = ∅)
    (ha : a.2 ∈ (versions l a.1).take (d + 1)) (har : Root g a)
    (hb : b ∉ g.vers) (hz : z ∉ g.vers) (hne : z ≠ b) (ss : List ℕ) :
    ∃ q, Good (d + 1) (l ++ send s a b z ss) q ∧ q.vers = g.vers ∪ {b} ∪ {z} ∧
      (∀ x, x ≠ b → x ≠ z → Root g x → Root q x) ∧
      ∀ u x k, u ≠ s → x ≠ b → x ≠ z → k ≠ z.1 → k ≠ a.1 →
        (Has q u x k ↔ Has g u x k ∨ u ∈ ss ∧ x = a ∧ b.1 = k) := by
  let p := g.push s (g.past a) {b} g.le
  have hp := h.copy hs hb ha
  have hz' : z ∉ p.vers := by simp [p, Graph.push, hz, hne]
  have hq := hp.write s hz'
  have hv : z.2 ∈ (versions (l ++ [readWriteAt s a b] ++ [writeAt s z]) z.1).take (d + 1) := by
    rw [versions_concat, mem_writes.mp (show z ∈ writes (writeAt s z).txn by simp)]
    simp
  obtain ⟨r, hr, he, hr', ht⟩ := hq.signal (new_end hp hz' _ _) hv ss
  rw [send, ← List.append_assoc, List.append_cons]
  refine ⟨r, hr, he, fun x hx hy hroot => hr' x hy
    ((hroot.push hx _ _).push hy _ _), ?_⟩
  intro u x k hu hx hx' hk hk'
  rw [ht u x k hk, keep_has hp hq hz' hu, keep_has h hp hb hu]
  refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
  rw [Graph.past_push]
  simp only [Finset.mem_singleton_self, ite_true]
  erw [hits_close hq.live.inv hq.live.acyclic, key_write hp hz' hx']
  rw [or_iff_left (fun e => hk e.2.symm), Graph.sess_push, ite_eq_left rfl]
  erw [hits_close hp.live.inv hp.live.acyclic, key_write h hb hx]
  have hva := (vers_run h.run a).mpr (mem_versions.mp (List.mem_of_mem_take ha))
  have he : g.past a = {a} := by
    ext y
    rw [Finset.mem_singleton]
    exact ⟨fun hy => har _ (h.live.inv.past_le hy),
      fun e => e.symm ▸ h.live.inv.past_self hva⟩
  have hxiff : g.le x a = true ↔ x = a :=
    ⟨har _, fun e => e.symm ▸ h.live.inv.refl hva⟩
  simp [hits_key, he, Ne.symm hk', hxiff]

/-! ### A probe of one session tag -/

/-- A new target writer, a read by the chosen session and two transactions
in a fresh session that test the order of the source and the new writer. -/
def test (S u : ℕ) (x b c : Version) :=
  [writeAt S b, Probes.read u b, readWriteAt (S + 1) b c, Probes.read (S + 1) x]

/-- Assume a successful full run on `Admissible.stale (d + 1)`. The source `x`
has room for one more write. The new versions `c` and `b` use its key and a
different key, respectively. The sessions from `S` on are fresh. The probe
of session `u < S` is admissible and fails CC exactly for a present tag. -/
theorem Good.test_tag {S : ℕ} {c : Version} (h : Good (d + 1) l g)
    (hs : ∀ a ∈ l, a.sid < S) (hu : u < S) (hb : b ∉ g.vers) (hc : c ∉ g.vers)
    (hx : x.2 ∈ (versions l x.1).take d) (hk : c.1 = x.1) (hne : x.1 ≠ b.1) :
    Admissible.stale (d + 1) (l ++ test S u x b c) ∧
      (ofTrace (l ++ test S u x b c) ⊨ .cc ↔ ¬ Has g u x b.1) := by
  have hcb : c ≠ b := fun e => hne (hk.symm.trans (congrArg Prod.fst e))
  have hcx : c ≠ x := by
    rintro rfl
    exact hc ((vers_run h.run _).mpr (mem_versions.mp (List.mem_of_mem_take hx)))
  have he := h.live.empty_session (s := S) fun a ha => (hs a ha).ne
  let p := g.push S (g.sess S) {b} g.le
  have hp := h.write S hb
  have hv : b.2 ∈ (versions (l ++ [writeAt S b]) b.1).take (d + 1) := by
    rw [versions_concat, mem_writes.mp (show b ∈ writes (writeAt S b).txn by simp)]
    simp
  have hi : Independent p b := by
    refine ⟨by simp [p, Graph.push], new_end h hb S _, fun y hy => ?_⟩
    simp [p, Graph.push, he, addWriter_apply] at hy
    exact hy.resolve_left fun he => hb (h.live.inv.le_mem he).2
  let q := hear p u b
  have hq := hp.hear_good hi.above hv u
  have hc' : c ∉ q.vers := by simp [q, hear, Graph.push, p, hc, hcb]
  have ht : q.sess (S + 1) = ∅ := by
    apply hq.live.empty_session
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | rfl) | rfl
    · exact (Nat.lt_succ_of_lt (hs a ha)).ne
    · exact Nat.ne_of_lt (Nat.lt_succ_self S)
    · exact (Nat.lt_succ_of_lt hu).ne
  have hp' := hq.copy ht hc' (a := b) (by rw [versions_concat]; exact hv)
  have hw : Admissible.stale (d + 1) (l ++ test S u x b c) := by
    rw [test, List.append_cons, List.append_cons, List.append_cons]
    refine stale_append_read_iff.mpr ⟨hp'.adm, ?_⟩
    have hb' : (writeAt S b).txn.lastWrite x.1 = none := by
      simp [writeAt, Txn.lastWrite, Txn.bufAux, hne]
    have hc'' := mem_writes.mp (show c ∈ writes (readWriteAt (S + 1) b c).txn by simp)
    rw [hk] at hc''
    rw [versions_concat, versions_concat, versions_concat, hc'', hb']
    simpa [Probes.read, Txn.lastWrite, Txn.bufAux] using (Or.inr hx : x.2 = c.2 ∨ _)
  have hxb : p.le x b ≠ true := fun he => hne (congrArg Prod.fst (hi.below x he))
  have hoff : q.le x b = true ↔ Has g u x b.1 := by
    rw [← keep_has h hp hb hu.ne]
    change (hear p u b).le x b = true ↔ Has p u x _
    rw [hear_le, extend_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      or_iff_right hxb, and_iff_left (hp.live.inv.refl hi.mem), hi.past hp.live.inv,
      Has, hits_key]
    simp [hxb, or_and_right, exists_or]
  have fail : checker.run (l ++ test S u x b c) = none ↔ Has g u x b.1 := by
    rw [test, List.append_cons, List.append_cons]
    exact (hq.live.order_probe ht (hq.unused hc') hk hcx hcb).trans hoff
  refine ⟨hw, ?_⟩
  rw [← monitors_writerFirst _ hw.1, verdictAfter_eq_true_iff, ← fail]
  cases checker.run (l ++ test S u x b c) <;> simp
  · rfl
  · exact ⟨_, rfl⟩

/-! ### The family of inputs -/

/-- One of the first `m` keys and one of its `w` source values. -/
abbrev Source (m w : ℕ) := Fin m × Fin w

/-- A source and one of the next `m` keys. -/
abbrev Link (m w : ℕ) := Source m w × Fin m

/-- Reserve one session for each source and one for each of the first `c * m` links. -/
def reserve (m w c : ℕ) := m * w + c * m

/-- The number of writer sessions. Each source and each link has its own session. -/
def writers (m w : ℕ) := reserve m w (m * w)

variable {m w n : ℕ} {i j : Source m w} {t v : Link m w}

/-- The number of a pair in row order. -/
def pack {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  finProdFinEquiv (i, j)

private theorem pack_inj {a b : ℕ} {i i' : Fin a} {j j' : Fin b}
    (h : (pack i j).val = (pack i' j').val) : i = i' ∧ j = j' :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h))

/-- A source version. -/
def source (i : Source m w) : Version := (i.1.val, i.2.val)

/-- The session for a source. -/
def number (i : Source m w) := pack i.1 i.2

/-- The number of a link in the group of senders. -/
def linkId (t : Link m w) := pack (number t.1) t.2

/-- The session that sends a signal. -/
def sender (t : Link m w) := m * w + (linkId t).val

/-- The target version of a link. -/
def target (t : Link m w) : Version := (m + t.2.val, (number t.1).val)

/-- The signal version of a link. -/
def signal (t : Link m w) : Version := (2 * m + t.2.val, (number t.1).val)

/-- Select reader sessions after the reserved writer indices. -/
def selectedFrom (c : ℕ) (R : Link m w × Fin n → Bool) (t : Link m w) :=
  ((List.finRange n).filter fun r => R (t, r)).map fun r => reserve m w c + r.val

/-- The selected reader sessions for this link. -/
def selected (R : Link m w × Fin n → Bool) (t : Link m w) :=
  selectedFrom (m * w) R t

/-- The initial source writes. -/
def start (is : List (Source m w)) :=
  is.map fun i => writeAt (number i).val (source i)

/-- The two writes and selected reads when the first `c` sources can send signals. -/
def blockFrom (c : ℕ) (R : Link m w × Fin n → Bool) (t : Link m w) :=
  send (sender t) (source t.1) (target t) (signal t) (selectedFrom c R t)

/-- The target write, signal write and selected reads. -/
def block (R : Link m w × Fin n → Bool) (t : Link m w) :=
  blockFrom (m * w) R t

/-- Start all sources. Send the signals in `ts` with reader indices from `reserve m w c`. -/
def prefixFrom (c : ℕ) (R : Link m w × Fin n → Bool) (ts : List (Link m w)) :=
  start (Subsets.items m w) ++ ts.flatMap (blockFrom c R)

/-- A prefix through the links in `ts`. -/
def prefixFor (R : Link m w × Fin n → Bool) (ts : List (Link m w)) :=
  prefixFrom (m * w) R ts

/-- All links, with one occurrence of each link. -/
def links (m w : ℕ) := ((Subsets.items m w) ×ˢ (List.finRange m)).dedup

/-- The measured input. The window has size `w + 1`. The family reserves `n` reader sessions.
A reader occurs only if it reads a signal. Each link gives each reader one bit. -/
def input (R : Link m w × Fin n → Bool) := prefixFor R (links m w)

/-- Probe a link with the reader indices of `prefixFrom`. -/
def probeFrom (c : ℕ) (t : Link m w) (r : Fin n) :=
  test (reserve m w c + n) (reserve m w c + r.val) (source t.1)
    ((target t).1, m * w) ((source t.1).1, w)

/-- The fresh target uses a value above all signal values. The fresh source write
uses the last position of the source window. -/
def probe (t : Link m w) (r : Fin n) := probeFrom (m * w) t r

private theorem source_inj : Function.Injective (source (m := m) (w := w)) := by
  intro i j h
  exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

private theorem number_inj (h : (number i).val = (number j).val) : i = j :=
  Prod.ext (pack_inj h).1 (pack_inj h).2

private theorem value_inj (h : (linkId t).val = (linkId v).val) : t = v :=
  Prod.ext (number_inj (congrArg Fin.val (pack_inj h).1)) (pack_inj h).2

variable {c : ℕ}

private theorem sender_lt (ht : (number t.1).val < c) : sender t < reserve m w c := by
  have he := Nat.mul_le_mul_right m ht
  rw [Nat.succ_mul] at he
  change m * w + (t.2.val + m * (number t.1).val) < m * w + c * m
  rw [Nat.mul_comm m (number t.1).val]
  omega

private theorem xy (i : Source m w) (t : Link m w) : (source i).1 ≠ (target t).1 := by
  simp only [source, target]
  omega

private theorem xz (i : Source m w) (t : Link m w) : (source i).1 ≠ (signal t).1 := by
  simp only [source, signal]
  omega

private theorem yz (t v : Link m w) : (target t).1 ≠ (signal v).1 := by
  simp only [target, signal]
  omega

private theorem mem_selected {R : Link m w × Fin n → Bool} {s : ℕ} :
    s ∈ selectedFrom c R t ↔ ∃ r : Fin n, R (t, r) = true ∧ reserve m w c + r.val = s := by
  simp [selectedFrom]

theorem mem_link (t : Link m w) : t ∈ links m w := by
  obtain ⟨i, j⟩ := t
  simp [links, List.mem_product, Subsets.mem_items]

variable {R : Link m w × Fin n → Bool} {ts : List (Link m w)}

private theorem events {a : Arrival ℕ ℕ} (ha : a ∈ prefixFrom c R ts) :
    (∃ i : Source m w, a = writeAt (number i).val (source i)) ∨
    ∃ t ∈ ts, a = readWriteAt (sender t) (source t.1) (target t) ∨
      a = writeAt (sender t) (signal t) ∨
      ∃ r : Fin n, a = Probes.read (reserve m w c + r.val) (signal t) := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact Or.inl ⟨i, rfl⟩
  obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp ha
  refine Or.inr ⟨t, ht, ?_⟩
  simp only [blockFrom, send, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (he | he) | hm
  · exact Or.inl he
  · exact Or.inr (.inl he)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  obtain ⟨r, _, rfl⟩ := mem_selected.mp hs
  exact Or.inr (.inr ⟨r, rfl⟩)

private theorem available (h : Good (w + 1) (prefixFrom c R ts) g) (ht : t ∉ ts)
    (hc : (number t.1).val < c) :
    g.sess (sender t) = ∅ := by
  apply h.live.empty_session
  intro a ha
  rcases events ha with ⟨i, rfl⟩ | ⟨v, hv, rfl | rfl | ⟨r, rfl⟩⟩
  · exact ((number i).isLt.trans_le (Nat.le_add_right _ _)).ne
  · exact fun e => ht ((value_inj (Nat.add_left_cancel (show sender v = sender t from e))) ▸ hv)
  · exact fun e => ht ((value_inj (Nat.add_left_cancel (show sender v = sender t from e))) ▸ hv)
  · exact ((sender_lt hc).trans_le (Nat.le_add_right _ r.val)).ne'

private theorem versions_cases (h : Good (w + 1) (prefixFrom c R ts) g) (hx : x ∈ g.vers) :
    (∃ i : Source m w, x = source i) ∨ ∃ t ∈ ts, x = target t ∨ x = signal t := by
  obtain ⟨a, ha, he⟩ := (vers_run h.run x).mp hx
  have hw : x ∈ writes a.txn := mem_writes.mpr he
  rcases events ha with ⟨i, rfl⟩ | ⟨v, hv, rfl | rfl | ⟨r, rfl⟩⟩
  · exact Or.inl ⟨i, by simpa using hw⟩
  · exact Or.inr ⟨v, hv, .inl (by simpa using hw)⟩
  · exact Or.inr ⟨v, hv, .inr (by simpa using hw)⟩
  · simp at hw

private theorem absent (h : Good (w + 1) (prefixFrom c R ts) g) (ht : t ∉ ts) :
    target t ∉ g.vers ∧ signal t ∉ g.vers := by
  constructor
  · intro hm
    rcases versions_cases h hm with ⟨i, he⟩ | ⟨v, hv, he | he⟩
    · exact xy i t (congrArg Prod.fst he.symm)
    · have e : t = v := Prod.ext (number_inj (Prod.mk.inj he).2)
        (Fin.ext (Nat.add_left_cancel (Prod.mk.inj he).1))
      exact ht (e.symm ▸ hv)
    · exact yz t v (congrArg Prod.fst he)
  · intro hm
    rcases versions_cases h hm with ⟨i, he⟩ | ⟨v, hv, he | he⟩
    · exact xz i t (congrArg Prod.fst he.symm)
    · exact yz v t (congrArg Prod.fst he.symm)
    · have e : t = v := Prod.ext (number_inj (Prod.mk.inj he).2)
        (Fin.ext (Nat.add_left_cancel (Prod.mk.inj he).1))
      exact ht (e.symm ▸ hv)

/-- On a differentiated trace, let all versions of the source key have values
below `w`. If the trace contains the source, it is among the last `w` versions. -/
theorem source_fresh (hd : (ofTrace l).Differentiated) (i : Source m w)
    (hv : ∀ v ∈ versions l i.1.val, v < w) (hi : i.2.val ∈ versions l i.1.val) :
    (source i).2 ∈ (versions l (source i).1).take w := by
  have bound : (versions l i.1.val).length ≤ w := by
    rw [← List.toFinset_card_of_nodup (versions_nodup hd i.1.val)]
    refine (Finset.card_le_card (t := Finset.range w) ?_).trans (Finset.card_range w).le
    exact fun v hm => Finset.mem_range.mpr (hv v (List.mem_toFinset.mp hm))
  rwa [source, List.take_of_length_le bound]

private theorem prefix_source_fresh (h : Good (w + 1) (prefixFrom c R ts) g) (i : Source m w) :
    (source i).2 ∈ (versions (prefixFrom c R ts) (source i).1).take w := by
  apply source_fresh h.adm.1.1
  · intro v hv
    have he := (vers_run h.run (i.1.val, v)).mpr (mem_versions.mp hv)
    rcases versions_cases h he with ⟨j, hj⟩ | ⟨t, _, ht | ht⟩
    · exact (show v = j.2.val from (Prod.mk.inj hj).2) ▸ j.2.isLt
    · exact (xy i t (Prod.mk.inj ht).1).elim
    · exact (xz i t (Prod.mk.inj ht).1).elim
  change (source i).2 ∈ versions _ (source i).1
  refine mem_versions.mpr ⟨writeAt (number i).val (source i),
    List.mem_append_left _ (List.mem_map.mpr ⟨i, Subsets.mem_items i, rfl⟩), mem_writes.mp ?_⟩
  simp

private theorem initial (is : List (Source m w)) (hn : is.Nodup) :
    ∃ g, Good (w + 1) (start is) g ∧ ∀ x, Root g x := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty, ⟨⟨Admissible.writerFirst_nil, fresh_nil _⟩, rfl⟩, ?_⟩
    simp [Root, Order.apply_iff, Graph.empty]
  | append_singleton is i ih =>
    have hi := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    obtain ⟨g, h, hr⟩ := ih (List.nodup_append'.mp hn).1
    have he := h.live.empty_session (s := (number i).val) (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact fun e => hi (number_inj (i := j) (j := i) e ▸ hj))
    have hf : source i ∉ g.vers := by
      intro hm
      obtain ⟨a, ha, hw⟩ := (vers_run h.run _).mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hmem : source i ∈ writes (writeAt (number j).val (source j)).txn := mem_writes.mpr hw
      have hji : i = j := source_inj (by simpa using hmem)
      exact hi (hji.symm ▸ hj)
    rw [start, List.map_append]
    refine ⟨_, h.write _ hf, fun x y hy => ?_⟩
    simp [Graph.push, addWriter_apply, he] at hy
    rcases hy with hy | ⟨rfl, rfl⟩
    · exact hr x y hy
    · rfl

private theorem chosen (R : Link m w × Fin n → Bool) (t : Link m w) (r : Fin n) :
    reserve m w c + r.val ∈ selectedFrom c R t ↔ R (t, r) = true := by
  rw [mem_selected]
  constructor
  · rintro ⟨r', hr', he⟩
    obtain rfl := Fin.ext (Nat.add_left_cancel he)
    exact hr'
  · exact fun hr => ⟨r, hr, rfl⟩

private theorem same_link :
    source t.1 = source v.1 ∧ (target v).1 = (target t).1 ↔ t = v := by
  constructor
  · rintro ⟨hi, hj⟩
    exact Prod.ext (source_inj hi) (Fin.ext (Nat.add_left_cancel hj.symm))
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- At the end of any list of different links, each reader has exactly the
selected tags for those links. Later signals preserve all earlier choices. -/
private theorem record (R : Link m w × Fin n → Bool) (hn : ts.Nodup)
    (hc : ∀ t ∈ ts, (number t.1).val < c) :
    ∃ g, Good (w + 1) (prefixFrom c R ts) g ∧ (∀ i : Source m w, Root g (source i)) ∧
      ∀ (v : Link m w) (r : Fin n), Has g (reserve m w c + r.val) (source v.1) (target v).1 ↔
        v ∈ ts ∧ R (v, r) = true := by
  induction ts using List.reverseRecOn with
  | nil =>
    obtain ⟨g, hg, hr⟩ := initial (Subsets.items m w) (List.nodup_dedup _)
    refine ⟨g, by simpa [prefixFrom] using hg, fun _ => hr _, ?_⟩
    intro v r
    have he := hg.live.empty_session (s := reserve m w c + r.val) (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      change (number i).val ≠ reserve m w c + r.val
      unfold reserve
      omega)
    simp [Has, Hits, he]
  | append_singleton ts t ih =>
    have ht := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    obtain ⟨g, h, hr, htags⟩ := ih (List.nodup_append'.mp hn).1
      (fun v hv => hc v (List.mem_append_left _ hv))
    have htc := hc t (by simp)
    obtain ⟨hb, hz⟩ := absent h ht
    obtain ⟨q, hq, _, hr', htags'⟩ := h.send_tags (available h ht htc)
      (List.take_subset_take_left _ (Nat.le_succ w) (prefix_source_fresh h t.1)) (hr t.1)
      hb hz (fun e => yz t t (congrArg Prod.fst e.symm)) (selectedFrom c R t)
    have hxb (i : Source m w) : source i ≠ target t := fun e => xy i t (congrArg Prod.fst e)
    have hxz (i : Source m w) : source i ≠ signal t := fun e => xz i t (congrArg Prod.fst e)
    rw [prefixFrom, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    refine ⟨q, hq, fun i => hr' _ (hxb i) (hxz i) (hr i), ?_⟩
    intro v r
    have hu := ((sender_lt htc).trans_le (Nat.le_add_right _ r.val)).ne'
    rw [htags' _ _ _ hu (hxb _) (hxz _) (yz v t) (xy t.1 v).symm, htags v r,
      chosen, same_link, List.mem_append, List.mem_singleton, or_and_right]
    by_cases he : v = t
    · subst v
      simp
    · simp [he]

/-- A prefix with links from the first `c` sources uses values below `V` if
both `w` and `c` are at most `V`. The sessions start with the reserved writers. -/
theorem names_prefix {V : ℕ} (R : Link m w × Fin n → Bool)
    (hc : ∀ t ∈ ts, (number t.1).val < c) (hw : w ≤ V) (hv : c ≤ V) :
    NamesBelow (reserve m w c + n) (3 * m) V (prefixFrom c R ts) := by
  intro a ha
  rcases events ha with ⟨i, rfl⟩ | ⟨t, ht, he | he | ⟨r, he⟩⟩
  · refine ⟨?_, ?_⟩
    · change (number i).val < reserve m w c + n
      unfold reserve
      omega
    · simp [writeAt, source, Op.key, Op.val]
      omega
  · subst a
    have := hc _ ht
    refine ⟨(sender_lt this).trans_le (Nat.le_add_right _ _), ?_⟩
    simp [readWriteAt, source, target, Op.key, Op.val]
    omega
  · subst a
    have := hc _ ht
    refine ⟨(sender_lt this).trans_le (Nat.le_add_right _ _), ?_⟩
    simp [writeAt, signal, Op.key, Op.val]
    omega
  · subst a
    have := hc _ ht
    refine ⟨Nat.add_lt_add_left r.isLt _, ?_⟩
    simp [Probes.read, signal, Op.key, Op.val]
    omega

/-- For `w ≥ 1`, the window checker with size `w + 1` accepts each input of the
family. The row of each reader records exactly its choices of source and target. -/
theorem records_tags (R : Link m w × Fin n → Bool) (hw : 1 ≤ w) :
    ∃ σ : State, (windowChecker (w + 1)).run (input R) = some σ ∧
      ∀ (t : Link m w) (r : Fin n),
        (.inl (writers m w + r.val), source t.1, some (target t).1) ∈ σ.paths ↔
          R (t, r) = true := by
  obtain ⟨g, hg, _, ht⟩ := record R (ts := links m w) (List.nodup_dedup _)
    (fun t _ => (number t.1).isLt)
  have h := sim_run (by omega) hg.adm
  rw [hg.run] at h
  unfold input
  change Sim _ (prefixFor R (links m w)) (some g)
    ((windowChecker _).run (prefixFor R (links m w))) at h
  cases hs : (windowChecker (w + 1)).run (prefixFor R (links m w)) with
  | none => rw [hs] at h; exact False.elim h
  | some σ =>
    rw [hs, Sim] at h
    refine ⟨σ, rfl, fun t r => ?_⟩
    have hv : source t.1 ∈ σ.cells.image Prod.fst :=
      h.1.mem.mpr (List.take_subset_take_left _ (Nat.le_succ w) (prefix_source_fresh hg t.1))
    rw [h.2, keep, and_iff_right rfl, and_iff_right hv]
    exact (ht t r).trans (and_iff_right (mem_link t))

/-- A list of distinct links from the first `c` sources gives a prefix with
arrival staleness `w + 1`. -/
theorem stale_prefix (R : Link m w × Fin n → Bool) (hn : ts.Nodup)
    (hc : ∀ t ∈ ts, (number t.1).val < c) : Admissible.stale (w + 1) (prefixFrom c R ts) := by
  obtain ⟨_, hg, _⟩ := record R hn hc
  exact hg.adm

/-- For distinct links from the first `c ≤ m * w` sources, a probe of any included
link is admissible. CC holds exactly when the selected reader skipped that link. -/
theorem sat_prefix_iff (R : Link m w × Fin n → Bool) (hn : ts.Nodup)
    (hc : ∀ t ∈ ts, (number t.1).val < c) (hv : c ≤ m * w) (hmem : t ∈ ts) (r : Fin n) :
    Admissible.stale (w + 1) (prefixFrom c R ts ++ probeFrom c t r) ∧
      (ofTrace (prefixFrom c R ts ++ probeFrom c t r) ⊨ .cc ↔ R (t, r) = false) := by
  obtain ⟨g, hg, _, ht⟩ := record R hn hc
  have hm : 1 ≤ m := by have := t.2.isLt; omega
  have hn := names_prefix R hc (by simpa using Nat.mul_le_mul_right w hm) hv
  have hb : ((target t).1, m * w) ∉ g.vers := by
    intro hm
    obtain ⟨a, ha, he⟩ := (vers_run hg.run _).mp hm
    exact Nat.lt_irrefl _ (hn.of_lastWrite ha he).2
  have hc : ((source t.1).1, w) ∉ g.vers := by
    intro hm
    rcases versions_cases hg hm with ⟨i, hi⟩ | ⟨v, _, he | he⟩
    · exact Nat.ne_of_lt i.2.isLt (Prod.mk.inj hi).2.symm
    · exact xy t.1 v (Prod.mk.inj he).1
    · exact xz t.1 v (Prod.mk.inj he).1
  have h := hg.test_tag (fun a ha => (hn a ha).1) (Nat.add_lt_add_left r.isLt _)
    hb hc (prefix_source_fresh hg t.1) rfl (xy t.1 t)
  exact ⟨h.1, h.2.trans (by rw [ht, and_iff_right hmem, Bool.eq_false_iff])⟩

/-- All probes are admissible at window size `w + 1`. CC holds after the probe
exactly when the selected reader skipped this link. -/
theorem sat_probe_iff (R : Link m w × Fin n → Bool) (t : Link m w) (r : Fin n) :
    Admissible.stale (w + 1) (input R ++ probe t r) ∧
      (ofTrace (input R ++ probe t r) ⊨ .cc ↔ R (t, r) = false) :=
  sat_prefix_iff R (List.nodup_dedup _) (fun v _ => (number v.1).isLt) le_rfl (mem_link t) r

private theorem distinguishable (R R' : Link m w × Fin n → Bool) (he : R ≠ R') :
    Distinguishable .cc (Admissible.stale (w + 1)) (input R) (input R') := by
  obtain ⟨⟨t, r⟩, hr⟩ := Function.ne_iff.mp he
  obtain ⟨ha, hs⟩ := sat_probe_iff R t r
  obtain ⟨ha', hs'⟩ := sat_probe_iff R' t r
  refine ⟨probe t r, ha, ha', ?_⟩
  rw [hs, hs']
  cases h : R (t, r) <;> cases h' : R' (t, r) <;> simp_all

/-- With `m` source keys, `m` target keys and `m` signal keys, each of the `n` readers
has one bit for each of the `m * w * m` links. The measured inputs have at most
`m * w` values. The lower bound covers all checkers correct for CC on
`Admissible.stale (w + 1)`, including the probes outside the name limits. -/
theorem needsBits_links (m w n : ℕ) (hm : 1 ≤ m) :
    NeedsBits .cc (Admissible.stale (w + 1))
      (fun l => Admissible.stale (w + 1) l ∧ NamesBelow (writers m w + n) (3 * m) (m * w) l)
      (m * w * m * n) := by
  refine NeedsBits.of_distinguishable_card (input (m := m) (w := w) (n := n))
    (fun R => ⟨?_, ?_⟩) distinguishable ?_
  · exact stale_prefix R (ts := links m w) (List.nodup_dedup _) (fun t _ => (number t.1).isLt)
  · exact names_prefix R (ts := links m w) (fun t _ => (number t.1).isLt)
      (by simpa using Nat.mul_le_mul_right w hm) le_rfl
  · simp [Link, Source]

end Tags

/-- The number of sessions that write sources, targets and signals. -/
def tagWriters (d K : ℕ) := Tags.writers (K / 3) (d - 1)

/-- The number of independent choices of a source, a target key and a reader. -/
def tagBits (d K S : ℕ) :=
  K / 3 * (d - 1) * (K / 3) * (S - tagWriters d K)

/-- Let `K ≥ 3`, `d ≥ 2`, `(K / 3) * (d - 1) ≤ V` and `tagWriters d K ≤ S`.
Each checker correct for CC on all of `Admissible.stale d` needs at least
`tagBits d K S` bits on the admissible inputs with `NamesBelow S K V`.
The continuation can use sessions and values outside the limits on the prefixes. -/
theorem needsBits_tags (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hv : K / 3 * (d - 1) ≤ V) (hs : tagWriters d K ≤ S) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (tagBits d K S) := by
  have hn := Tags.needsBits_links (K / 3) (d - 1) (S - tagWriters d K) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ d by omega)] at hn
  exact hn.mono fun _ h => ⟨h.1, h.2.mono (Nat.add_sub_of_le hs).le (by omega) hv⟩

end IsolationMonitoring.Optimal.CC.Window
