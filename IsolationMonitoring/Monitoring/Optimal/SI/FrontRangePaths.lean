module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSchedule
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactProbes

/-!
# Path tests on the schedules

All SI edges respect the order of the rounds and sessions. Only an extra read can
give an edge between sessions in one round. A valid schedule has no fork or cycle.
The two reads of `Valid.probe` test a path between writers. The first read names
the target. The second read names the parent of the source. An update in place of
the first read tests the group of readers of a key with one version. Both probes
use session `S`. All sessions of the schedule have numbers below `S`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front.Schedule

open History Relation Staleness OnlineChecker

variable {d K S n k v u b : ℕ} {F G : Schedule d K S n} {x y z : TxnId}

/-- A writer lookup returns exactly the assigned transaction. -/
theorem Valid.writer (h : F.Valid) :
    (ofTrace F.trace).writer? k v = some x ↔ k < K ∧ v < F.count k ∧ F.pos k v = x := by
  rw [writer?_eq_some_iff h.noBlind.1.1]
  constructor
  · rintro ⟨hx, hw⟩
    rw [txn hx] at hw
    exact h.last.mp hw
  · rintro ⟨hk,hv,rfl⟩
    have hx : F.pos k v ∈ ofTrace F.trace := mem.mpr (h.bounds hk hv)
    exact ⟨hx, by rw [txn hx]; exact h.last.mpr ⟨hk,hv,rfl⟩⟩

/-- Write-read edges are parent reads and extra reads. -/
theorem Valid.wr (h : F.Valid) :
    (ofTrace F.trace).toAbs.wrK k x y ↔ y ∈ ofTrace F.trace ∧ k < K ∧
      ∃ v, v < F.count k ∧ F.pos k v = x ∧
      ((v+1 < F.count k ∧ F.pos k (v+1) = y) ∨ F.extra y k v = true) := by
  constructor
  · intro he
    have hy := (mem_of_rel (Or.inr he.wr)).2
    obtain ⟨v,hv,hw⟩ := mem_toAbs_reads.mp he
    rw [txn hy] at hv
    obtain ⟨hk,hb,hp⟩ := h.writer.mp hw
    exact ⟨hy,hk,v,hb,hp,(h.ext.mp hv).2.2⟩
  · rintro ⟨hy,hk,v,hv,hp,hr⟩
    apply mem_toAbs_reads.mpr
    rw [txn hy]
    exact ⟨v,h.ext.mpr ⟨hk,hv,hr⟩,h.writer.mpr ⟨hk,hv,hp⟩⟩

/-- A child is the next version on the key. -/
theorem Valid.child (h : F.Valid) : (ofTrace F.trace).toAbs.Child k x y ↔
    k < K ∧ ∃ v, v+1 < F.count k ∧ F.pos k v = x ∧ F.pos k (v+1) = y := by
  constructor
  · intro he
    obtain ⟨hy,hk,v,hv,hp,hr⟩ := h.wr.mp he.wrK
    rcases hr with ⟨hw,hw'⟩ | hr
    · exact ⟨hk,v,hw,hp,hw'⟩
    have hw := he.writes
    rw [toAbs_writes_iff, txn hy] at hw
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
    obtain ⟨_,hw',rfl⟩ := h.last.mp hw
    obtain ⟨ha,hb⟩ := h.reads hk hv hr
    unfold Precedes at ha
    rcases lt_trichotomy v w with a | a | a
    · have := hb (by omega)
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt a) with e | e
      · exact (this.asymm (h.order hk e hw').2).elim
      · exact ⟨hk,v,by omega,hp,congrArg (F.pos k) e⟩
    · subst w
      omega
    · have := (h.order hk a hv).2
      omega
  · rintro ⟨hk,v,hv,rfl,rfl⟩
    have hy : F.pos k (v+1) ∈ ofTrace F.trace := mem.mpr (h.bounds hk hv)
    refine ⟨h.wr.mpr ⟨hy,hk,v,by omega,rfl,Or.inl ⟨hv,rfl⟩⟩, ?_⟩
    rw [toAbs_writes_iff, txn hy]
    exact Txn.writes_of_lastWrite (h.last.mpr ⟨hk,hv,rfl⟩)

/-- Each direct edge is in session order or comes from an extra read. -/
theorem Valid.direct (h : F.Valid) (he : (ofTrace F.trace).toAbs.rel x y) :
    (x.sid = y.sid ∧ x.idx < y.idx) ∨
      ∃ k v, k < K ∧ v < F.count k ∧ F.pos k v = x ∧ F.extra y k v = true := by
  rcases he with hs | hw
  · exact Or.inl ⟨hs.1, hs.2.1⟩
  obtain ⟨k,he⟩ := AbsHistory.wr_iff.mp hw
  obtain ⟨_,hk,v,hv,rfl,⟨hw',rfl⟩ | hr⟩ := h.wr.mp he
  · exact Or.inl (h.order hk (Nat.lt_succ_self _) hw')
  · exact Or.inr ⟨k,v,hk,hv,rfl,hr⟩

/-- In a valid schedule an anti-dependency leads from an extra read of a key
below `K` to the writer of its next version in a later round. -/
theorem Valid.anti (h : F.Valid) (he : (ofTrace F.trace).toAbs.anti y z) :
    y.idx < z.idx ∧ ∃ k v, k < K ∧ v+1 < F.count k ∧
      F.extra y k v = true ∧ F.pos k (v+1) = z := by
  obtain ⟨k,x,hw,hc,hne⟩ := he
  obtain ⟨hk,v,hv,rfl,rfl⟩ := h.child.mp hc
  obtain ⟨_,_,w,hw',hp,hr⟩ := h.wr.mp hw
  obtain rfl := h.pos_inj hk hw' (by omega) hp
  have hr := hr.resolve_left (fun he => hne he.2)
  exact ⟨(h.reads hk hw' hr).2 hv,k,w,hk,hv,hr,rfl⟩

/-- Each SI edge goes to a later round or is an extra read in the same round
by a session with a larger number. -/
theorem Valid.edge (h : F.Valid) (he : graph F.trace x y) :
    x.idx < y.idx ∨ (x.idx = y.idx ∧ x.sid < y.sid ∧
      ∃ k v, k < K ∧ v < F.count k ∧ F.pos k v = x ∧ F.extra y k v = true) := by
  have before {a b} (hr : (ofTrace F.trace).toAbs.rel a b) : Precedes a b := by
    rcases h.direct hr with hs | ⟨_,_,hk,hv,rfl,ht⟩
    · exact Or.inl hs.2
    · exact (h.reads hk hv ht).1
  rcases he with hr | ⟨b,hr,ha⟩
  · rcases before hr with ht | ⟨ht,hs⟩
    · exact Or.inl ht
    · exact Or.inr ⟨ht,hs,(h.direct hr).resolve_left (fun h => hs.ne h.1)⟩
  · have := (h.anti ha).1
    rcases before hr with ht | ⟨ht,_⟩ <;> exact Or.inl (by omega)

/-- In a schedule an edge goes to a later round or follows an extra read within
the round to a larger session number. -/
def Edge (F : Schedule d K S n) (x y : TxnId) : Prop :=
  x.idx < y.idx ∨ (x.idx = y.idx ∧ x.sid < y.sid ∧
    ∃ k v, k < K ∧ v < F.count k ∧ F.pos k v = x ∧ F.extra y k v = true)

/-- If all edges satisfy the schedule condition, each nonempty path respects
the order by round and session. -/
theorem Edge.path {R : TxnId → TxnId → Prop} (edge : ∀ {a b}, R a b → Edge F a b)
    (hp : TransGen R x y) : Precedes x y := by
  induction hp with
  | single e =>
    rcases edge e with a | ⟨a,b,_⟩
    · exact Or.inl a
    · exact Or.inr ⟨a,b⟩
  | tail _ e ih =>
    rcases edge e with a | ⟨a,b,_⟩ <;> unfold Precedes at * <;> omega

/-- Every valid schedule satisfies SI. -/
theorem Valid.sat (h : F.Valid) : ofTrace F.trace ⊨ .si := by
  apply h.noBlind.sat_si_iff.mpr
  constructor
  · intro k a b c hb hc
    obtain ⟨hk,v,hv,rfl,rfl⟩ := h.child.mp hb
    obtain ⟨_,w,hw,hp,rfl⟩ := h.child.mp hc
    obtain rfl := h.pos_inj hk (by omega) (by omega) hp
    rfl
  · exact ⟨fun x e => by simpa [Precedes] using Edge.path (F := F) h.edge e⟩

/-- If no extra read has a successor and each extra read reads a writer of round
zero, a path from a positive round stays in its session. -/
theorem Valid.local_path (h : F.Valid)
    (ha : ∀ t k v, F.extra t k v = true → F.count k ≤ v+1 ∧ (F.pos k v).idx = 0)
    (hx : 0 < x.idx) (hp : TransGen (graph F.trace) x y) :
    x.sid = y.sid ∧ x.idx < y.idx := by
  have step {x y} (hx : 0 < x.idx) (he : graph F.trace x y) :
      x.sid = y.sid ∧ x.idx < y.idx := by
    rcases he with hr | ⟨_,_,hb⟩
    · rcases h.direct hr with hs | ⟨k,v,_,_,rfl,ht⟩
      · exact hs
      · exact (hx.ne' (ha _ _ _ ht).2).elim
    · obtain ⟨_,k,v,_,hv,ht,_⟩ := h.anti hb
      exact (hv.not_ge (ha _ _ _ ht).1).elim
  induction hp with
  | single he => exact step hx he
  | tail _ he ih =>
    have := step (hx.trans ih.2) he
    exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

private theorem Valid.inv (h : F.Valid) : ∃ σ, Inv d F.trace σ := by
  have hi := run_spec h.noBlind h.within.1.2
  cases he : (checker ℕ ℕ d).run F.trace with
  | none => rw [he] at hi; exact (hi h.sat).elim
  | some σ => rw [he] at hi; exact ⟨σ, hi⟩

/-- In a valid schedule each version of a key below `K` has a lag in the window.
The writer at that lag has the position specified by the schedule. -/
theorem Valid.version (h : F.Valid) (hk : k < K) (hv : v < F.count k) :
    ∃ i, ((versions F.trace k).take d)[i]? = some v ∧ Writer F.trace k i (F.pos k v) := by
  have hw := h.writer.mpr ⟨hk,hv,rfl⟩
  have hm : v ∈ versions F.trace k :=
    mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hw⟩))
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  rw [List.take_of_length_le (length_versions_le h.noBlind.1.1 F.names _)]
  exact ⟨i,hi,v,hi,hw⟩

private theorem Valid.source (h : F.Valid) (hc : Chains F.trace) (hk : k < K)
    (hv : v+1 < F.count k) : ∃ i, ((versions F.trace k).take d)[i+1]? = some v ∧
      Writer F.trace k i (F.pos k (v+1)) := by
  obtain ⟨i,hi,hw⟩ := h.version hk (show v < F.count k by omega)
  obtain ⟨j,rfl,hj⟩ := (hc hw).mp (h.child.mpr ⟨hk,v,hv,rfl,rfl⟩)
  exact ⟨j,hi,hj⟩

/-- In session `S`, read the target and then the parent of the source.
The extension belongs to `Admissible.updateStale d`. It satisfies SI exactly
when there is no path of length zero or more from the source to the target. -/
theorem Valid.probe (h : F.Valid) (hk : k < K) (hv : v+1 < F.count k)
    (hu : u < K) (hb : b < F.count u) :
    let w := [OnlineChecker.Probe.readProbe S u b, OnlineChecker.Probe.readProbe S k v]
    Admissible.updateStale d (F.trace ++ w) ∧
      (ofTrace (F.trace ++ w) ⊨ .si ↔
        ¬ ReflTransGen (graph F.trace) (F.pos k (v+1)) (F.pos u b)) := by
  obtain ⟨σ,hi⟩ := h.inv
  obtain ⟨i,ha,hx⟩ := h.source hi.chains hk hv
  obtain ⟨j,hb,hy⟩ := h.version hu hb
  obtain ⟨had,he⟩ := hi.read_version h.within.1 (fun c hc => (F.names c hc).1.ne) hb ha
  refine ⟨had, he.trans (not_congr ?_)⟩
  have hr : (Role.version u j).valid d = true := decide_eq_true (get_version hb).1
  rw [hi.covers hx (List.getElem?_eq_some_iff.mp ha).1 hr]
  exact ⟨fun ⟨_,hp,hw⟩ => Writer.unique hw hy ▸ hp, fun hp => ⟨_,hp,hy⟩⟩

/-- Inputs that no common admissible continuation separates give the same path
answer for each source and target in both schedules. -/
theorem Valid.agree (h : F.Valid) (g : G.Valid)
    (hn : ¬ Distinguishable .si (Admissible.updateStale d) F.trace G.trace)
    (hk : k < K) (hv : v+1 < F.count k) (hv' : v+1 < G.count k)
    (hu : u < K) (hb : b < F.count u) (hb' : b < G.count u) :
    ReflTransGen (graph F.trace) (F.pos k (v+1)) (F.pos u b) ↔
      ReflTransGen (graph G.trace) (G.pos k (v+1)) (G.pos u b) := by
  obtain ⟨ha,he⟩ := h.probe hk hv hu hb
  obtain ⟨ha',he'⟩ := g.probe hk hv' hu hb'
  exact not_iff_not.mp (he.symm.trans ((not_not.mp fun e => hn ⟨_,ha,ha',e⟩).trans he'))

/-- On a key with a single version, the writer has lag zero. -/
theorem Valid.only (h : F.Valid) (hu : u < K) (hc : F.count u = 1) :
    Writer F.trace u 0 (F.pos u 0) ∧ ((versions F.trace u).take d)[0]? = some 0 ∧
      1 ∉ versions F.trace u := by
  have all {v} (hv : v ∈ versions F.trace u) : v = 0 := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
      (writer?_ofTrace_isSome_iff.mpr (mem_versions.mp hv))
    have := (h.writer.mp hw).2.1
    omega
  obtain ⟨j,hj,hw⟩ := h.version hu (show 0 < F.count u by omega)
  obtain ⟨w,⟨b,hb,ht⟩⟩ := hw.newer (Nat.zero_le _)
  obtain rfl := all (List.mem_of_getElem? hb)
  have he := (h.writer.mp ht).2.2
  rw [List.take_of_length_le (length_versions_le h.noBlind.1.1 F.names _)]
  exact ⟨⟨0,hb,he.symm ▸ ht⟩, hb, fun hv => Nat.one_ne_zero (all hv)⟩

/-- In session `S`, update a key with one version and read the parent on another key.
The extension belongs to `Admissible.updateStale d`. It satisfies SI exactly when
the source has no path to the reader group of the updated key. -/
theorem Valid.group_probe (h : F.Valid) (hk : k < K) (hv : v+1 < F.count k)
    (hu : u < K) (hc : F.count u = 1) :
    let w := [OnlineChecker.Probe.updateProbe S u 0 1,
      OnlineChecker.Probe.readProbe S k v]
    Admissible.updateStale d (F.trace ++ w) ∧
      (ofTrace (F.trace ++ w) ⊨ .si ↔
        ¬ _root_.IsolationMonitoring.Reach (graph F.trace) (F.pos k (v+1))
          (Group F.trace (.readers u))) := by
  obtain ⟨σ,hi⟩ := h.inv
  obtain ⟨i,ha,hx⟩ := h.source hi.chains hk hv
  obtain ⟨_,hb,hz⟩ := h.only hu hc
  have hne : k ≠ u := by rintro rfl; omega
  obtain ⟨had,he⟩ := hi.read_group h.within.1 (fun c h => (F.names c h).1.ne) hb hz hne ha
  exact ⟨had,he.trans (not_congr (hi.covers hx
    (List.getElem?_eq_some_iff.mp ha).1 (r := .readers u) rfl))⟩

end IsolationMonitoring.SI.Front.Schedule
