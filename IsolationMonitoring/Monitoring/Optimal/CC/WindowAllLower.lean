module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllCode
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRoundBits
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllBandBits
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllTargetBits
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowOptimal
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowValues
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountColumns

/-!
# A joint lower bound and the effective depth

On inputs in `Admissible.stale d` with `NamesBelow S K V`, the effective depth
is `min d V` when both limits are at least two. The window states agree at
these two depths. Lower bounds transfer because a checker on the larger promise
must be correct on the smaller promise.

`needsBits_lower` gives one lower bound for all positive key and session limits
and all `d,V ≥ 2`. It combines the bounds for few sessions, prefix lengths,
saved subsets, key tags and the choices of a read in each session.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open OnlineChecker Few

variable {d K V S b : ℕ}

/-- Inputs with arrival staleness at most `d` and names below `S,K,V`. -/
abbrev Within (d K V S : ℕ) (l : List (Arrival ℕ ℕ)) :=
  Admissible.stale d l ∧ NamesBelow S K V l

/-- For `d,V ≥ 2`, each input in `Within d K V S` is admissible at depth
`min d V`. The window checker reaches the same state at both depths. -/
theorem effective (hd : 2 ≤ d) (hv : 2 ≤ V) {l : List (Arrival ℕ ℕ)}
    (hl : Within d K V S l) :
    Admissible.stale (min d V) l ∧ (windowChecker d).run l = (windowChecker (min d V)).run l := by
  rcases le_total d V with h | h
  · rw [min_eq_left h]
    exact ⟨hl.1,rfl⟩
  rw [min_eq_right h]
  have ha : Admissible.stale V l := ⟨hl.1.1,hl.1.2.of_length_versions_le
    (SI.Front.length_versions_le hl.1.1.1 hl.2)⟩
  exact ⟨ha,(run_retaining hd hl.1 (hl.2.mono le_rfl le_rfl h)).symm.trans
    (run_retaining hv ha hl.2)⟩

/-- For `d,V ≥ 2`, a code of `b` bits at depth `min d V` on the bounded class
gives a code of the same size at depth `d` with the same name limits. -/
theorem usesBits_effective (hd : 2 ≤ d) (hv : 2 ≤ V)
    (h : (windowChecker (min d V)).UsesBits (Within (min d V) K V S) b) :
    (windowChecker d).UsesBits (Within d K V S) b :=
  usesBits_of_window (d := min d V) id (fun _ hl => (effective hd hv hl).2)
    (h.mono fun _ hl => ⟨(effective hd hv hl).1,hl.2⟩)

/-- Bits from the prefix choices of the readers. Use at most half the sessions
and one quarter of the keys for the writers. -/
def readerBits (K V S : ℕ) :=
  let m := min (S/2) (K/4)
  m*(S-m)*Nat.log 2 (min V (K/4)+1)

/-- Bits from `D-1` rounds in each block of `5*m` keys. Use `m` writers and
`m` readers. Each writer sends `min m (V/D)` signals in each round. -/
def roundBits (D K V S : ℕ) :=
  let m := min (S/2) (K/5)
  let q := min m (V/D)
  (K/(5*m))*(D-1)*(m*m)*Nat.log 2 (q+1)

/-- Bits from subsets of the second key of each pair. Use as many pairs
as fit within both the session and key limits. -/
def subsetBits (D K S : ℕ) :=
  D * min (K/2) (S/D) * (S-D)

/-- Bits from `a/m` rounds with `m` writers and `m` readers on `K/2` key pairs.
The `a` sources fit in half of the first `D-1` positions of each source key. -/
def bandBits (D K S : ℕ) :=
  let a := K/2*((D-1)/2)
  let m := min (S/2) a
  a/m*(m*m)

/-- Use `m` writers and `m` readers with `B*m` targets. Fit the rounds
into both the available values and the source positions. Each writer
selects a prefix of readers for each target in every round. -/
def targetBits (D K V S : ℕ) :=
  let m := min (S/2) (K/4)
  let B := K/4/m
  let w := min (V/m) (B*(D-1))
  w*(m*(B*m))*Nat.log 2 (m+1)

/-- Use the value bound when the number of sessions is at least twice
the writer count and `3 ≤ K`. Otherwise use just the key tags. -/
def tagBound (D K V S : ℕ) :=
  if 3 ≤ K ∧ 2*valueWriters D K V ≤ S then valueBits D K V S else valueTags D K V S

/-- Take the maximum of the bounds for few sessions, prefix lengths, subsets,
tags and a choice per session at the effective depth `D`. -/
def lowerAt (D K V S : ℕ) :=
  max (rangeBits D K V (min S K))
    (max (readerBits K V S) (max (subsetBits D K S)
      (max (roundBits D K V S) (max (bandBits D K S)
        (max (targetBits D K V S) (max (tagBound D K V S) ((S-1)*Nat.log 2 D)))))))

/-- The joint lower bound at depth `min d V`. -/
def lowerBits (d K V S : ℕ) := lowerAt (min d V) K V S

private theorem readers (hd : 2 ≤ d) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (readerBits K V S) := by
  by_cases hk : 4 ≤ K
  · exact needsBits_cuts d K V S (min (S/2) (K/4)) (S-min (S/2) (K/4))
      (min V (K/4)) hd (by omega) (by omega) (by omega) (by omega)
  · intro C _ b _
    simp [readerBits,show K/4 = 0 by omega]

private theorem periods (hd : 2 ≤ d) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (roundBits d K V S) := by
  let m := min (S/2) (K/5)
  by_cases hm : m = 0
  · intro C _ b _
    simp [roundBits,← show m = min (S/2) (K/5) from rfl,hm]
  have hp := Nat.div_pos hv (by omega)
  exact needsBits_roundCuts d K V S (K/(5*m)) (d-1) m (min m (V/d))
    (by omega) (by omega) (min_le_left _ _)
    ((Nat.mul_le_mul (by omega : d-1 ≤ d) (min_le_right m (V/d))).trans
      (Nat.mul_div_le V d)) (Nat.div_mul_le_self _ _) (by unfold m; omega)

private theorem bands (hd : 2 ≤ d) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (bandBits d K S) := by
  let a := K/2*((d-1)/2)
  let m := min (S/2) a
  exact needsBits_bands d K V S (a/m) m (K/2) ((d-1)/2) (Nat.div_mul_le_self _ _)
    (by omega) (by omega) (by omega) (by unfold m; omega)

private theorem targets (hd : 2 ≤ d) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (targetBits d K V S) := by
  let m := min (S/2) (K/4)
  let B := K/4/m
  have hk : B*m ≤ K/4 := Nat.div_mul_le_self _ _
  have hw := (Nat.mul_le_mul_right m (min_le_left (V/m) (B*(d-1)))).trans
    (Nat.div_mul_le_self _ _)
  exact needsBits_targets d K V S B (min (V/m) (B*(d-1))) m (d-1)
    (by omega) (by omega) (min_le_right _ _) (by omega) (max_le (by omega) hw)
    (by unfold m; omega)

private theorem subsets (hd : 2 ≤ d) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (subsetBits d K S) := by
  let m := min (K/2) (S/d)
  have hm : 2*m ≤ K := by unfold m; omega
  have hs : (2*m)/2*d ≤ S :=
    (Nat.mul_le_mul_right d (show 2*m/2 ≤ S/d by unfold m; omega)).trans (Nat.div_mul_le_self _ _)
  have h := (needsBits_subsets d (2*m) V S hd hv hs).mono
    (P := Within d K V S) (fun _ hl => ⟨hl.1,hl.2.mono le_rfl hm le_rfl⟩)
  rwa [show 2*m/2 = m by omega] at h

private theorem tags (hd : 2 ≤ d) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (tagBound d K V S) := by
  unfold tagBound
  split
  next h => exact needsBits_values _ _ _ _ hd h.1 hv h.2
  next =>
    by_cases hs : valueWriters d K V ≤ S
    · exact needsBits_valueTags _ _ _ _ hd hv hs
    · intro C _ b _
      simp [valueTags,Nat.sub_eq_zero_of_le (le_of_not_ge hs)]

/-- For `d,V ≥ 2` and positive `K,S`, each checker correct for CC on all of
`Admissible.stale d` needs at least `lowerBits d K V S` bits on `Within d K V S`.
The name limits apply to the measured prefixes. Probes can use other names. -/
theorem needsBits_lower (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (lowerBits d K V S) := by
  let D := min d V
  have hD : 2 ≤ D := le_min hd hv
  have hV : D ≤ V := min_le_right _ _
  intro C hc b hb
  have hm : C.Monitors .cc (Admissible.stale D) :=
    hc.mono fun _ h => h.mono (min_le_left _ _)
  have hu : C.UsesBits (Within D K V S) b :=
    hb.mono fun _ h => ⟨h.1.mono (min_le_left _ _),h.2⟩
  refine max_le ?_ (max_le (readers hD hV C hm b hu) (max_le (subsets hD hV C hm b hu)
    (max_le (periods hD hV C hm b hu) (max_le (bands hD hV C hm b hu)
      (max_le (targets hD hV C hm b hu)
        (max_le (tags hD hV C hm b hu) (Window.needsBits _ _ _ _ hk hV C hm b hu)))))))
  exact needsBits_range D K V (min S K) hD hV (le_min hs hk) (min_le_right _ _) C hm b
    (hu.mono fun _ h => ⟨h.1,h.2.mono (min_le_left _ _) le_rfl le_rfl⟩)

end IsolationMonitoring.Optimal.CC.Window.All
