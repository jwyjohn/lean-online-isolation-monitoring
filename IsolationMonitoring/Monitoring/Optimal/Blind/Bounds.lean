module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Bits
public import IsolationMonitoring.Monitoring.Optimal.Blind.Joint
public import IsolationMonitoring.Monitoring.Optimal.Blind.Slots
public import IsolationMonitoring.Monitoring.Optimal.Blind.Values
public import IsolationMonitoring.Monitoring.Optimal.LowerBoundKeys
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeAll

/-!
# Comparison of bit bounds for SI and SER with blind overwrites

Let `D = min d V` and suppose `D ≥ 2`. For positive key and session limits,
the cost `K*D*clog₂(V+1)` of the names in a window is at most 353 times any
code size for a correct checker. The factor is 73 for `D = 2`.
The two blind rows give the result at depth two.

`bounds` combines this result with the bounds for updates, individual values,
rows and joint writes. It compares their maximum with the code for the five tables.
Both sides count states on `stale d` with the name limits. Correctness applies on
all of `stale d`.

`joint_gap` excludes every constant multiple of the update growth, with any
additive constant, at each fixed depth from two. It uses twice as many keys as
values and any fixed positive session limit.

`writerFirst_bits` gives a factorial count for the stronger requirement of
correctness on all writer-first inputs. For SI and SER, `checker_bits` applies this
bound to `Blind.checker I`.
The measured prefixes use only the latest version. The probes can read older versions.

For SI and SER, `needsBits_slots` gives a linear bound in `V` at every depth from two
with four keys and a single session for the counted inputs. The probes use session 1.
`slots_gap` excludes every affine function of the ceiling logarithm of `V+1`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open OnlineChecker SI.Front

variable {d K V S b : ℕ} {I : Level} {C : OnlineChecker ℕ ℕ}

private theorem levels (hi : .si ≤ I) : I = .si ∨ I = .ser := by
  cases I <;> simp_all [Level.le_def,Level.rank]

private theorem updates {D : ℕ} (hd : D ≤ d) (hc : C.Monitors I (Admissible.stale d))
    (hb : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    C.Monitors I (Admissible.updateStale D) ∧ C.UsesBits (SI.Within D K V S) b := by
  have h (l : List (Arrival ℕ ℕ)) (hl : Admissible.updateStale D l) : Admissible.stale d l :=
    ⟨hl.1.writerFirst,hl.2.mono hd⟩
  exact ⟨hc.mono h,hb.mono fun l hl => ⟨h l hl.1,hl.2⟩⟩

private theorem cost_two (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V)
    (hs : 1 ≤ S) (hc : C.Monitors I (Admissible.stale d))
    (hb : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    K*2 * Nat.clog 2 (V+1) ≤ 73*b := by
  obtain ⟨hc',hb'⟩ := updates hd hc hb
  have h₁ : C.UsesBits (SI.Within 2 K V 1) b :=
    hb'.mono fun _ hl => ⟨hl.1, hl.2.mono hs le_rfl le_rfl⟩
  have few : fewBits 2 K 1 ≤ b := by
    rcases levels hi with rfl | rfl
    · exact needsBits_few _ _ _ _ le_rfl hv le_rfl hk C hc' b h₁
    · exact SER.Window.needsBits_few _ _ _ _ le_rfl hv le_rfl hk C hc' b h₁
  have cost := (few_cost (d := 2) le_rfl le_rfl hk).trans (Nat.mul_le_mul_left 69 few)
  let a := V-2
  have ha : a+2 ≤ V := by unfold a; omega
  have hr := rows_card ((show Level.ra ≤ .si by decide).trans hi) hd hs ha C hc hb
  have log : K * Nat.log 2 (a+1) ≤ 2*b + K * Nat.clog 2 (K+1) := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    rw [Nat.mul_comm K, Nat.pow_mul, Nat.pow_add, Nat.mul_comm 2 b, Nat.pow_mul 2 b,
      Nat.pow_two, Nat.mul_comm K, Nat.pow_mul 2 (Nat.clog 2 (K+1))]
    refine (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero a)) _).trans
      (hr.trans ?_)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _)
  have he : Nat.clog 2 (V+1) ≤ Nat.clog 2 (2+1) + (Nat.log 2 (a+1)+1) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    exact (show V+1 ≤ (2+1)*(a+2) by unfold a; omega).trans
      (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
        (Nat.lt_pow_succ_log_self Nat.one_lt_two (a+1)))
  have hm := Nat.mul_le_mul_left (K*2) he
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_right_comm K 2 (Nat.log _ _)] at hm
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_right_comm K 2 (Nat.clog 2 (K+1))] at cost
  omega

/-- Let `D = min d V ≥ 2` and let the session and key limits be positive.
For every SI or SER checker correct on all of `stale d`, each code of `b` bits
there with `NamesBelow S K V` satisfies this inequality. The rows use session 0.
With two positions, the row probe uses session 0. With more positions, it uses
session 1. At depth two the bounds for few sessions also use probes in session 1. -/
theorem window_le_bits (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V)
    (hs : 1 ≤ S) (hc : C.Monitors I (Admissible.stale d))
    (hb : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    K * min d V * Nat.clog 2 (V+1) ≤ (if min d V = 2 then 73 else 353)*b := by
  split
  next h => rw [h]; exact cost_two hi hd hk hv hs hc hb
  next h =>
    obtain ⟨hc',hb'⟩ := updates (min_le_left d V) hc hb
    have hD : 3 ≤ min d V := by omega
    rcases levels hi with rfl | rfl
    · exact SI.Front.window_le_bits hD (min_le_right d V) hs C hc' hb'
    · exact SER.Window.window_le_bits hD (min_le_right d V) hs C hc' hb'

/-- Count the choices for `K/2` targets. Each source key has `min d V - 1` versions.
Use up to `V` disjoint groups of sources, one per target value. -/
def jointBits (d K V : ℕ) :=
  let a := K/2 * (min d V - 1)
  let n := min V a
  Nat.clog 2 ((a/n + 1)^(K/2*n))

/-- The maximum of the bounds for updates, joint writes, one key, rows and window names. -/
def lower (d K V S : ℕ) :=
  let D := min d V
  let c := if D = 2 then 73 else 353
  max (allDepthLower d K V S) (max (jointBits d K V) (max ((Nat.clog 2 V + 1)/2)
    (max ((Nat.clog 2 ((V-2+1)^K) - Nat.clog 2 ((K+1)^K) + 1)/2)
      ((K*D*Nat.clog 2 (V+1) + (c-1))/c))))

/-- For `d,V ≥ 2` and positive session and key limits, the checker monitors SI or SER on
all of `stale d`. It uses at most `upper d K V S` bits there with `NamesBelow S K V`.
Each checker correct on the full set for the same level needs at least `lower d K V S`
bits on this class. The added families use session 0. Their probes use session 0 for
the two rows and sessions 1, 2 and 3 for joint writes. -/
theorem bounds (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S) :
    (checker I).Monitors I (Admissible.stale d) ∧
    (checker I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (upper d K V S) ∧
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (lower d K V S) := by
  refine ⟨monitors hi d, usesBits_upper I d K V S, fun C hc b hb => ?_⟩
  have hr := (show Level.ra ≤ .si by decide).trans hi
  refine max_le ?_ (max_le ?_ (max_le (needsBits_values hr hd hk hs C hc b hb)
    (max_le (needsBits_rows hr hd hs (show V-2+2 ≤ V by omega) C hc b hb) ?_)))
  · obtain ⟨hc',hb'⟩ := updates le_rfl hc hb
    let p : RangeLimits := ⟨(S,K,V),hs,hk,hv⟩
    rcases levels hi with rfl | rfl
    · exact (SI.Front.monitors_tightBits_all d).2.2 p C hc' b hb'
    · exact (SER.Window.monitors_tightBits_all d).2.2 p C hc' b hb'
  · let a := K/2 * (min d V - 1)
    by_cases h : K = 1
    · simp [jointBits,h]
    have hn : 0 < min V a := lt_min (by omega) (Nat.mul_pos (by omega) (by omega))
    exact needsBits_joint ((show Level.cc ≤ .si by decide).trans hi)
      (show 2*(K/2) ≤ K by omega) (show min d V - 1 + 1 ≤ d by omega)
      (by omega) hn (min_le_left _ _) (Nat.mul_div_le a _) hs C hc b hb
  · have h := window_le_bits hi hd hk hv hs hc hb
    split at h <;> split <;> omega

private theorem linear_gap (u v : ℕ) :
    ∃ N, 2 ≤ N ∧ ∀ V ≥ N, u * (Nat.clog 2 V + 2) + v < V := by
  let a := 2*(4*u+v+1)
  refine ⟨max 2 (2^a),le_max_left _ _,fun V hv => ?_⟩
  let y := Nat.clog 2 V
  let n := (y-1)/2
  have hy : a ≤ y := by
    have h := Nat.clog_mono_right 2 ((le_max_right _ _).trans hv)
    rwa [Nat.clog_pow _ _ Nat.one_lt_two] at h
  have h₁ : u * (y+2) + v ≤ (n+1)*(n+1) := by
    have hn : 4*u+v ≤ n+1 := by unfold n; unfold a at hy; omega
    apply le_trans _ (Nat.mul_le_mul_right _ hn)
    have h := Nat.mul_le_mul_left u (show y+2 ≤ 4*(n+1) by unfold n; omega)
    rw [← Nat.mul_assoc,Nat.mul_comm u 4] at h
    have h' := Nat.mul_le_mul_left v (show 1 ≤ n+1 by omega)
    rw [Nat.mul_one] at h'
    rw [Nat.add_mul]
    exact Nat.add_le_add h h'
  have h₂ : (n+1)*(n+1) ≤ 2^(2*n) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
  exact (h₁.trans h₂).trans_lt (Nat.pow_lt_of_lt_clog (by
    change 2*n < y
    unfold n
    unfold a at hy
    omega))

private theorem joint_growth (hd : 2 ≤ d) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    allDepthGrowth d (2*V) V S ≤ 12*d*S*V*(Nat.clog 2 V + 2) := by
  let L := Nat.clog 2 V + 2
  let D := min d V
  let B := 2*V*(d*S)*L
  have log : Nat.clog 2 (2*V+1) ≤ L := by
    apply Nat.clog_le_of_le_pow
    unfold L
    rw [Nat.pow_add]
    have := Nat.le_pow_clog Nat.one_lt_two V
    omega
  have hn : (if d = 2 then Nat.clog 2 (Nat.clog 2 V+3) else Nat.clog 2 (V+1)) ≤ L := by
    have hh : Nat.clog 2 V ≤ V := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    split <;> exact (Nat.clog_mono_right 2 (by omega)).trans log
  have hD : D ≤ d*S := (min_le_left d V).trans
    (by simpa using Nat.mul_le_mul_left d hs)
  have hS : S ≤ d*S := by simpa using Nat.mul_le_mul_right S (show 1 ≤ d by omega)
  have hm : 2*V*(d*S) ≤ B := by
    simpa using Nat.mul_le_mul_left (2*V*(d*S)) (show 1 ≤ L by unfold L; omega)
  have h₁ : 2*V*D * Nat.clog 2 (2*V+1) ≤ B :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) log
  have h₂ : 2*V*D * min (2*V) S ≤ B := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _))).trans hm
  have h₃ : 2*V*S * Nat.log 2 (2*V/S+1) ≤ B :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) ((Nat.log_le_clog _ _).trans
      ((Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.div_le_self _ _))).trans log))
  have h₄ : S*(2*V+Nat.log 2 D) ≤ B+B := by
    have hh := (Nat.log_le_self 2 D).trans (min_le_right d V)
    have he := (Nat.mul_le_mul_left (2*V) hS).trans hm
    rw [Nat.mul_add,Nat.mul_comm S (2*V)]
    exact Nat.add_le_add he ((Nat.mul_le_mul_left S (show Nat.log 2 D ≤ 2*V by omega)).trans
      ((Nat.mul_comm _ _).le.trans he))
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul_left (2*V) hD) hn
  rw [allDepthGrowth,ite_eq_right (show ¬ d ≤ 1 by omega),growth,pathCost,nameCost]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    h₁ h₂) h₃) h₄) h₅) (le_of_eq ?_)
  unfold B L
  ring

/-- Fix any depth from two, positive session limit and constants `c,c'`.
For all sufficiently large `V`, use `2*V` keys. At any level from CC through SER,
no checker correct on all of `stale d` has a code of the stated size there with
`NamesBelow S (2*V) V`. The writes use session 0. The probes use sessions 1, 2 and 3. -/
theorem joint_gap (hd : 2 ≤ d) (hs : 1 ≤ S) (c c' : ℕ) :
    ∃ N, 2 ≤ N ∧ ∀ V ≥ N, ∀ I : Level, .cc ≤ I →
      ∀ C : OnlineChecker ℕ ℕ, C.Monitors I (Admissible.stale d) →
        ¬ C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S (2*V) V l)
          (c * allDepthGrowth d (2*V) V S + c') := by
  obtain ⟨N,hn,hN⟩ := linear_gap (12*c*d*S) c'
  refine ⟨N,hn,fun V hv I hi C hc hb => ?_⟩
  have hV := hn.trans hv
  have h := needsBits_joint (m := V) (w := 1) (n := V) (q := 1) hi le_rfl hd
    (by omega) (by omega) le_rfl le_rfl hs C hc _ hb
  rw [Nat.clog_pow _ _ Nat.one_lt_two] at h
  refine (Nat.mul_lt_mul_of_pos_left (hN V hv) (show 0 < V by omega)).not_ge (h.trans ?_)
  have he : c' ≤ V*c' := by simpa using Nat.mul_le_mul_right c' (show 1 ≤ V by omega)
  exact (Nat.add_le_add (Nat.mul_le_mul_left c (joint_growth hd hs hV)) he).trans
    (le_of_eq (by ring))

open Staleness LowerBound LowerBound.Rounds

private theorem chain_fresh (π : Fin K → Equiv.Perm (Fin V)) (hk : 1 ≤ K) (n : ℕ) :
    Fresh 1 (chain π n) := by
  have step (j : ℕ) : chain π (j+1) = chain π j ++ [⟨0,write π (j%K) (j/K)⟩] := by
    simp [chain,List.range_succ]
  have last (k r : ℕ) (h : k < K) (j : ℕ) (hl : k+K*r < j) (hr : j ≤ k+K*(r+1)) :
      value π k r ∈ (versions (chain π j) k).take 1 := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [step,versions_concat]
      by_cases he : j%K = k
      · have hj := Nat.mod_add_div j K
        rw [he] at hj
        have eq : j/K = r := by
          rcases lt_trichotomy (j/K) r with lt | e | gt
          · have hm := Nat.mul_le_mul_left K lt
            rw [Nat.mul_succ] at hm
            omega
          · exact e
          · have hm := Nat.mul_le_mul_left K gt
            change K*(r+1) ≤ K*(j/K) at hm
            omega
        rw [he,eq]
        cases r <;> simp [write,Txn.lastWrite,Txn.bufAux]
      · have hn : k+K*r ≠ j := by
          intro e
          exact he (by rw [← e]; simp [Nat.mod_eq_of_lt h])
        have hw : (write π (j%K) (j/K)).lastWrite k = none := by
          cases j/K <;> simp [write,Txn.lastWrite,Txn.bufAux,Ne.symm he]
        simpa only [hw,Option.toList_none,List.nil_append] using ih (by omega) (by omega)
  induction n with
  | zero => exact fresh_nil _
  | succ n ih =>
    rw [step,fresh_concat]
    refine ⟨ih,?_⟩
    have he := Nat.mod_add_div n K
    cases h : n/K with
    | zero => simp [write,Txn.extReads,Txn.extReadsAux]
    | succ r =>
      rw [h,Nat.mul_succ] at he
      simpa [write,Txn.extReads,Txn.extReadsAux] using
        last (n%K) r (Nat.mod_lt _ hk) n (by omega) (by rw [Nat.mul_succ]; omega)

/-- For CC through SER, let a checker monitor all writer-first inputs.
Even on `stale d` with `NamesBelow S K V` for positive `d,K,S`, its codes need at least
`clog₂ ((V!)^K)` bits. Session 0 reads only the latest values. The distinguishing
reads in session 1 can use any of the `V` versions. -/
theorem writerFirst_bits (hi : .cc ≤ I) (hd : 1 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) :
    NeedsBits I Admissible.writerFirst (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (Nat.clog 2 ((Nat.factorial V)^K)) := by
  intro C hc b hb
  have hm : C.Monitors I (Admissible.updateStale V) := hc.mono fun _ hl => hl.1.writerFirst
  have h := hm.card_le_two_pow_of_distinguishable
    (fun π : Fin K → Equiv.Perm (Fin V) => chain π (V*K))
    (fun π => by
      have he := within_chain π hk hs le_rfl
      exact ⟨⟨he.1.1.writerFirst,(chain_fresh π hk _).mono hd⟩,he.2⟩)
    (fun _ _ h => by
      simpa [snapshots,Rounds.input,readers] using
        distinguishable_windows hi h (m := 0) Fin.elim0 Fin.elim0) hb
  exact Nat.clog_le_of_le_pow (by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_perm] using h)

/-- The checker for SI or SER needs at least `clog₂ ((V!)^K)` bits on `stale d`
with `NamesBelow S K V` if `d,K,S` are positive. The prefixes use session 0.
The proof uses correctness on writer-first probes in session 1 of arbitrary depth. -/
theorem checker_bits (hi : .si ≤ I) (hd : 1 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S)
    (hb : (checker I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    Nat.clog 2 ((Nat.factorial V)^K) ≤ b :=
  writerFirst_bits ((show Level.cc ≤ .si by decide).trans hi) hd hk hs
    (checker I) (monitors_writerFirst hi) b hb

/-- For SI or SER at depth at least two and positive `V,S` with at least four keys,
every checker correct on all of `stale d` needs at least `V-1` bits on that set with
`NamesBelow S K V`. Session 0 writes the counted prefixes. Probes in session 1
use four keys and can use values outside the limits. -/
theorem needsBits_slots (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 4 ≤ K)
    (hv : 1 ≤ V) (hs : 1 ≤ S) :
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (V-1) := by
  intro C hc b hb
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  have card : Fintype.card (Fin (V-1) → Bool) = 2^(V-1) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [← card]
  refine hc.card_le_two_pow_of_distinguishable Slots.input ?_ ?_ hb
  · intro f
    obtain ⟨ha,hn,_⟩ := Slots.input_spec f
    exact ⟨ha.mono (by omega),hn.mono hs hk (by omega)⟩
  · exact fun _ _ he => Slots.distinguishable hi hd he

/-- Fix `d ≥ 2`, `K ≥ 4`, `S ≥ 1` and natural constants `c,c'`. For all sufficiently
large `V`, no checker correct on all of `stale d` for SI or SER can use
`c * Nat.clog 2 (V+1) + c'` bits there with `NamesBelow S K V`. The counted inputs
use session 0. The probes use session 1. -/
theorem slots_gap (hd : 2 ≤ d) (hk : 4 ≤ K) (hs : 1 ≤ S) (c c' : ℕ) :
    ∃ N, 2 ≤ N ∧ ∀ V ≥ N, ∀ I : Level, .si ≤ I →
      ∀ C : OnlineChecker ℕ ℕ, C.Monitors I (Admissible.stale d) →
        ¬ C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
          (c * Nat.clog 2 (V+1) + c') := by
  obtain ⟨N,hn,hN⟩ := linear_gap c (c'+2)
  refine ⟨N,hn,fun V hv I hi C hc hb => ?_⟩
  have h := needsBits_slots hi hd hk (show 1 ≤ V by omega) hs C hc _ hb
  have ht := hN (V+1) (by omega)
  rw [Nat.mul_add] at ht
  omega

end IsolationMonitoring.Optimal.Blind
