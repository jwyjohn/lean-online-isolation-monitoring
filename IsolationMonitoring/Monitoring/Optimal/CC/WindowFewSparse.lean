module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewCuts
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLive

/-!
# Paths through the writers of one key

One layout names the live writers. A separate layout for each key places all
its writers in session order. For each pair of chains, use three codes of prefix
lengths. They give paths in CC saturation, strict paths in CC saturation and
the complement of causal paths in the reverse direction.

For `B > 0`, `V ≤ S*B` and `L ≤ B*2^h`, `exists_key` gives the marks through
one key for a full graph with its invariant and acyclic CC saturation.
Assume `NamesBelow S K V l`, `Fits d K V S σ` and a placed layout of the live writers.
Restrict both sources and version rows to occupied positions for which the history
selects a writer. Include every session row below `S`. The codes need
only the occupied positions and membership in the causal past of each session.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys Relation

variable {K V S d B L h : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State} {g : Graph}

/-- Two codes for CC saturation, one for the complement of a causal path and
a set of occupied positions with their membership in the causal past of sessions. -/
abbrev KeyCode (S B h : ℕ) :=
  (Bool → Packed S B h) × Packed S B h × Set ((Fin (2*S) × Fin B) × Option (Fin S))

/-- Test for a link from `p` to some position `z` in the table that `strict` selects.
For session `s`, require the bit `(z,some s)`. For a version row at `q`, require
`(z,none)` and no link from `q` to `z` in the third table. For the code in
`exists_key`, these tests give the path marks. -/
def Recorded (a : Layout K d S L) (c : KeyCode S B h) (p : Slot d K)
    (r : Address d K S) (strict : Bool) : Prop :=
  ∃ z, Linked a (c.1 strict) (p.1.val,p.2.val) z ∧
    match r with
    | .inl s => (z,some s) ∈ c.2.2
    | .inr q => (z,none) ∈ c.2.2 ∧ ¬ Linked a c.2.1 (q.1.val,q.2.val) z

private def ToWriter (l : List (Arrival ℕ ℕ)) (strict : Bool) (u z : TxnId) :=
  ReflTransGen (satRel (ofTrace l)) u z ∧ (strict = true → u ≠ z)

private theorem to_ordered (hc : Acyclic (satRel (ofTrace l))) (strict : Bool) :
    Ordered l (ToWriter l strict) := by
  rintro t u z v ht ⟨hp,hn⟩ hv
  have hr : ReflTransGen (satRel (ofTrace l)) t z ∧ (strict = true → t ≠ z) := by
    rcases ht with rfl | ht
    · exact ⟨hp,hn⟩
    · have he : satRel (ofTrace l) t u := Or.inl (Or.inl ht)
      refine ⟨hp.head he,fun _ e => ?_⟩
      subst t
      exact hc.irrefl z ((TransGen.single he).trans_left hp)
  rcases hv with rfl | hv
  · exact hr
  · have he : satRel (ofTrace l) z v := Or.inl (Or.inl hv)
    refine ⟨hr.1.tail he,fun _ e => ?_⟩
    subst v
    exact hc.irrefl t (TransGen.tail' hr.1 he)

private theorem back_ordered (l : List (Arrival ℕ ℕ)) :
    Ordered l (fun u z => ¬ ReflTransGen (ofTrace l).toAbs.rel z u) := by
  intro t u z v ht hn hv hp
  apply hn
  have h : ReflTransGen (ofTrace l).toAbs.rel z t := by
    rcases hv with rfl | hv
    · exact hp
    · exact hp.head (Or.inl hv)
  rcases ht with rfl | ht
  · exact h
  · exact h.tail (Or.inl ht)

/-- Suppose the full graph has invariant `Inv` and acyclic CC saturation.
Let the history meet `NamesBelow S K V` and let the state satisfy `Fits d K V S`.
Use a layout of length `L` that satisfies `Placed` for the live writers. Assume
`B > 0`, `V ≤ S*B` and `L ≤ B*2^h`. Restrict both sources and version rows to
occupied positions for which the history selects a writer. Include every session
row below `S`.
For each key `k < K`, one `KeyCode` gives the full graph marks for `some k` on
these entries and the conflict marks for sources on key `k`. -/
theorem exists_key (hg : Inv (ofTrace l) g) (hc : Acyclic (satRel (ofTrace l)))
    (hn : NamesBelow S K V l) (hf : Fits d K V S σ)
    {a : Layout K d S L} (ha : Placed l (LiveWriter l σ) a)
    (hb : 0 < B) (hV : V ≤ S*B) (hl : L ≤ B*2^h) (k : Fin K) :
    ∃ c : KeyCode S B h, ∀ (p : Slot d K) (r : Address d K S) (t : Option (Fin K)) x j,
      k = t.getD p.1 → version V σ p = some x → index V σ r = some j →
      (∃ u, Writer (ofTrace l) x u) →
      (∀ y, j = Sum.inr y → ∃ v, Writer (ofTrace l) y v) →
      (Hits g.le (frontier g j) x (t.map Fin.val) ↔ Recorded a c p r t.isNone) := by
  let H := ofTrace l
  let W (x : Version) (z : TxnId) := x.1 = 0 ∧ Writer H (k.val,x.2) z
  have bounds {x z} (e : W x z) : z ∈ H ∧ z.sid < S ∧ x.1 < 1 ∧ x.2 < V := by
    obtain ⟨c,hm,he,ht⟩ := exists_arrival_of_mem_ofTrace (mem_of_writer? e.2)
    have hw := lastWrite_of_writer? e.2
    rw [ht] at hw
    exact ⟨mem_of_writer? e.2,he ▸ (hn c hm).1,by rw [e.1]; omega,(hn.of_lastWrite hm hw).2⟩
  have uniq {x z u} (e : W x z) (e' : W x u) : z = u := writer_unique e.2 e'.2
  obtain ⟨b,hb'⟩ := place bounds uniq hb (show 1*V ≤ S*B by simpa using hV)
  have into (s) := exists_packed ha hb' (to_ordered hc s) hl
  obtain ⟨back,hback⟩ := exists_packed ha hb' (back_ordered l) hl
  let seen (z : TxnId) (s : ℕ) :=
    ∃ v, (v ∈ H ∧ v.sid = s) ∧ ReflTransGen H.toAbs.rel z v
  let used : Set ((Fin (2*S) × Fin B) × Option (Fin S)) :=
    {e | ∃ z, At W b e.1.1 e.1.2 z ∧ ∀ s ∈ e.2, seen z s.val}
  refine ⟨(fun s => (into s).choose,back,used),?_⟩
  intro p r t x j ek hp hj hx hy
  obtain ⟨u,hu⟩ := hx
  have hpx := (live_iff hf hp).mpr hu
  have ht : (t.map Fin.val).getD x.1 = k.val := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hp
    cases t <;> simp [ek]
  have key {z} : (∃ w, Writer H (k.val,w) z) ↔ ∃ i j, At W b i j z := by
    constructor
    · rintro ⟨w,hw⟩
      have e : W (0,w) z := ⟨rfl,hw⟩
      obtain ⟨i,j,hij⟩ := (hb'.used _).mpr ⟨z,e⟩
      exact ⟨i,j,_,hij,e⟩
    · rintro ⟨i,j,y,_,_,hw⟩
      exact ⟨y.2,hw⟩
  have path (i j z) (e : At W b i j z) :=
    (into t.isNone).choose_spec _ _ i j z hpx e
  cases r with
  | inl s =>
    obtain rfl : Sum.inl s.val = j := Option.some.inj hj
    rw [frontier,hits_from hg hc hu (hg.sess _),ht,Option.isNone_map]
    constructor
    · rintro ⟨z,w,hw,he,hd,hs⟩
      obtain ⟨i,j,e⟩ := key.mp ⟨w,hw⟩
      refine ⟨(i,j),(path i j z e).mpr ⟨he,hd⟩,z,e,?_⟩
      intro s' hs'
      obtain rfl : s = s' := Option.some.inj hs'
      exact hs
    · rintro ⟨⟨i,j⟩,he,z,e,hs⟩
      obtain ⟨w,hw⟩ := key.mpr ⟨i,j,e⟩
      obtain ⟨hr,hd⟩ := (path i j z e).mp he
      exact ⟨z,w,hw,hr,hd,hs s rfl⟩
  | inr q =>
    obtain ⟨y,hq,rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨v,hv⟩ := hy y rfl
    have back' (i j z) (e : At W b i j z) :=
      hback _ _ i j z ((live_iff hf hq).mpr hv) e
    rw [frontier,hits_via hg hc hu hv,ht,Option.isNone_map]
    constructor
    · rintro ⟨z,w,hw,he,hd,hs⟩
      obtain ⟨i,j,e⟩ := key.mp ⟨w,hw⟩
      exact ⟨(i,j),(path i j z e).mpr ⟨he,hd⟩,⟨z,e,by simp⟩,
        fun h => (back' i j z e).mp h hs⟩
    · rintro ⟨⟨i,j⟩,he,⟨z,e,_⟩,hs⟩
      obtain ⟨w,hw⟩ := key.mpr ⟨i,j,e⟩
      obtain ⟨hr,hd⟩ := (path i j z e).mp he
      exact ⟨z,w,hw,hr,hd,not_not.mp fun h => hs ((back' i j z e).mpr h)⟩

end IsolationMonitoring.Optimal.CC.Window.Few
