module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePaths
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowExactProbes

/-!
# Serializability of schedules with one transaction per session and round

Each edge of the SER graph of a valid schedule respects the order of rounds
and sessions. Each anti-dependency goes to a later round. Thus every valid
schedule satisfies SER. Two reads in an unused session test a path from
the child of one version to the writer of another version.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Staleness Relation OnlineChecker Admissible SI.Front

variable {d K S n k v u b : ℕ} {F G : Schedule d K S n} {x y : TxnId}

/-- Let a valid schedule have an anti-dependency from `x` to `y`.
Then `x` has an extra read of version `v` of some key `k < K`.
In a later round, `y` writes version `v+1` of that key. -/
theorem schedule_anti (h : F.Valid) (he : (ofTrace F.trace).toAbs.anti x y) :
    x.idx < y.idx ∧ ∃ k v, k < K ∧ v+1 < F.count k ∧
      F.extra x k v = true ∧ F.pos k (v+1) = y := by
  obtain ⟨k,_,hw,hc,hne⟩ := he
  obtain ⟨hk,v,hv,rfl,rfl⟩ := h.child.mp hc
  obtain ⟨_,_,w,hw',hp,hr⟩ := h.wr.mp hw
  obtain rfl := h.pos_inj hk hw' (by omega) hp
  have hr := hr.resolve_left (fun he => hne he.2)
  exact ⟨(h.reads hk hw' hr).2 hv,k,w,hk,hv,hr,rfl⟩

/-- Each SER edge in a valid schedule goes to a later round or to an extra read
in the same round by a session with a larger number. -/
theorem schedule_edge (h : F.Valid) (he : (ofTrace F.trace).toAbs.serGraph x y) :
    x.idx < y.idx ∨ (x.idx = y.idx ∧ x.sid < y.sid ∧
      ∃ k v, k < K ∧ v < F.count k ∧ F.pos k v = x ∧ F.extra y k v = true) := by
  rcases he with hr | ha
  · exact h.edge (Or.inl hr)
  · exact Or.inl (schedule_anti h ha).1

/-- A nonempty SER path in a valid schedule respects the order of rounds and sessions. -/
theorem schedule_path (h : F.Valid)
    (hp : TransGen (ofTrace F.trace).toAbs.serGraph x y) : Schedule.Precedes x y := by
  induction hp with
  | single e =>
    rcases schedule_edge h e with a | ⟨a,b,_⟩
    · exact Or.inl a
    · exact Or.inr ⟨a,b⟩
  | tail _ e ih =>
    rcases schedule_edge h e with a | ⟨a,b,_⟩ <;> unfold Schedule.Precedes at * <;> omega

/-- The trace of each valid schedule satisfies SER. -/
theorem sat_schedule (h : F.Valid) : ofTrace F.trace ⊨ .ser := by
  apply h.noBlind.sat_ser_iff.mpr
  exact ⟨fun x e => by simpa [Schedule.Precedes] using schedule_path h e⟩

/-- An input in `updateStale d` that satisfies SER has an accepted port state. -/
theorem accepted_of_sat {l : List (Arrival ℕ ℕ)} (hl : updateStale d l)
    (hs : ofTrace l ⊨ .ser) : ∃ c, Accepted l c :=
  Accepted.of_sat hl.1.resolvedUpdate hs

/-- Every version of a valid schedule is in the window of its key. -/
theorem schedule_retained (h : F.Valid) (hk : k < K) (hv : v < F.count k) :
    v ∈ (versions F.trace k).take d := by
  rw [List.take_of_length_le (length_versions_le h.noBlind.1.1 F.names k)]
  exact mem_versions.mpr (writer?_ofTrace_isSome_iff.mp
    (Option.isSome_iff_exists.mpr ⟨_,h.writer.mpr ⟨hk,hv,rfl⟩⟩))

/-- For a version in a valid schedule, the target port contains exactly the
writer of the next version, if it exists. -/
theorem schedule_target (h : F.Valid) (hk : k < K) (hv : v < F.count k) :
    Target (ofTrace F.trace) (k,v) x ↔ v+1 < F.count k ∧ F.pos k (v+1) = x := by
  have hw := h.writer.mpr ⟨hk,hv,rfl⟩
  constructor
  · intro ht
    obtain ⟨_,_,hb,hp,he⟩ := h.child.mp (ht.child hw)
    obtain rfl := h.pos_inj hk (Nat.lt_of_succ_lt hb) hv hp
    exact ⟨hb,he⟩
  · rintro ⟨hb,he⟩
    have hc := h.child.mpr ⟨hk,v,hb,rfl,he⟩
    obtain ⟨w,hr,hw'⟩ := mem_toAbs_reads.mp hc.1
    obtain rfl : v = w :=
      Option.some.inj ((lastWrite_of_writer? hw).symm.trans (lastWrite_of_writer? hw'))
    exact ⟨⟨Option.isSome_iff_exists.mpr ⟨_,hw⟩,hr⟩,hc.2⟩

private theorem schedule_probe (h : F.Valid) (hk : k < K) (hv : v+1 < F.count k)
    (hu : u < K) (hb : b < F.count u) :
    let w := [Probes.read S (u,b), Probes.read S (k,v)]
    updateStale d (F.trace ++ w) ∧ (ofTrace (F.trace ++ w) ⊨ .ser ↔
      ¬ ReflTransGen (ofTrace F.trace).toAbs.serGraph (F.pos k (v+1)) (F.pos u b)) := by
  obtain ⟨c,hc⟩ := accepted_of_sat h.within.1 (sat_schedule h)
  have ht := schedule_target (v := v) (x := F.pos k (v+1)) h hk (by omega)
  have hp := writer_probe (t := (k,v)) (x := (u,b)) (s := S) hc h.within.1.2
    (schedule_retained h hk (Nat.lt_of_succ_lt hv)) (schedule_retained h hu hb)
    (fun a ha => (F.names a ha).1.ne)
  refine ⟨hp.1,hp.2.trans (Bool.eq_false_iff.trans (not_congr ?_))⟩
  rw [hc.model.reach]
  constructor
  · rintro ⟨x,y,hx,hy,p⟩
    obtain ⟨_,rfl⟩ := (schedule_target h hk (Nat.lt_of_succ_lt hv)).mp hx
    obtain ⟨_,_,rfl⟩ := h.writer.mp (show (ofTrace F.trace).writer? u b = some y from hy)
    exact p
  · exact fun p => ⟨_,_,ht.mpr ⟨hv,rfl⟩,h.writer.mpr ⟨hu,hb,rfl⟩,p⟩

/-- Suppose no common continuation in `updateStale d` separates two valid schedules at SER.
Assume both schedules contain version `v+1` of key `k < K` and version `b` of key `u < K`.
They agree on reachability from the writer of `(k,v+1)` to the writer of `(u,b)`
in the SER graph, including paths of length zero. -/
theorem schedule_agree (h : F.Valid) (g : G.Valid)
    (hn : ¬ Distinguishable .ser (updateStale d) F.trace G.trace)
    (hk : k < K) (hv : v+1 < F.count k) (hv' : v+1 < G.count k)
    (hu : u < K) (hb : b < F.count u) (hb' : b < G.count u) :
    ReflTransGen (ofTrace F.trace).toAbs.serGraph (F.pos k (v+1)) (F.pos u b) ↔
      ReflTransGen (ofTrace G.trace).toAbs.serGraph (G.pos k (v+1)) (G.pos u b) := by
  obtain ⟨ha,he⟩ := schedule_probe h hk hv hu hb
  obtain ⟨ha',he'⟩ := schedule_probe g hk hv' hu hb'
  exact not_iff_not.mp (he.symm.trans ((not_not.mp fun e => hn ⟨_,ha,ha',e⟩).trans he'))

end IsolationMonitoring.Optimal.SER.Window
