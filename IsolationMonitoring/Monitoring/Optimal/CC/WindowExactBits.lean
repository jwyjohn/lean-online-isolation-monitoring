module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactResult
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewRange
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowOptimal
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowTagBits
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowValues

/-!
# State bounds of the CC query checker

`query_bounds` gives ten comparisons at fixed depth. Each field of `Query.Bounds`
specifies its own range of name limits. The upper bounds count the states that
`queryChecker d` reaches on inputs in `Admissible.stale d` within those limits.
The lower bounds apply to every checker correct for CC on all of `Admissible.stale d`.
The code can be much smaller than the stored tree. The bounds do not limit the
time or work space of a step.

`query_guarantees` combines the bounds with correctness and relative exactness
at each depth. Relative exactness compares only inputs with the same admissible
continuations.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

/-- Ten tight bounds for the query checker at depth `d`. Each field counts states on
the indicated classes of `Admissible.stale d`. Each lower bound covers all checkers
correct for CC on that entire domain. The last nine fields require `2 ≤ d`. -/
structure Query.Bounds (d : ℕ) : Prop where
  /-- For `1 ≤ K` and `d ≤ V`, vary the session limit. The factor is `rowBits d K`
  and the additive term is `extraBits d K V`. -/
  tightBits (K V : ℕ) (hk : 1 ≤ K) (hv : d ≤ V) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun S l => Admissible.stale d l ∧ NamesBelow S K V l)
      (fun S => (S - 1) * Nat.log 2 d) (rowBits d K) (extraBits d K V)
  /-- For `2 ≤ d`, `2 ≤ K`, `V = d`, `2*d ≤ S` and `K/2*d ≤ S`, the factor is
  `windowFactor K` and the additive term is one bit. -/
  tightBits_window_fixed (K : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ K) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (S : {s : ℕ // 2 * d ≤ s ∧ K / 2 * d ≤ s}) l =>
        Admissible.stale d l ∧ NamesBelow S.val K d l)
      (fun S => d * (K / 2) * (S.val - d)) (windowFactor K) 1
  /-- For `2 ≤ d`, `2 ≤ K`, `V = d`, `2*d ≤ S` and `K/2*d ≤ S`, the factor is 33
  and the additive term is one bit. Both limits `K` and `S` can vary. -/
  tightBits_keys_fixed (hd : 2 ≤ d) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 * d ≤ p.2 ∧ p.1 / 2 * d ≤ p.2}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2 p.val.1 d l)
      (fun p => d * (p.val.1 / 2) * (p.val.2 - d)) 33 1
  /-- For `2 ≤ d`, `3 ≤ K`, `V = K/3*d` and `2 * tagWriters d K ≤ S`, use `tagBits`
  with factor 430 and one extra bit. -/
  tightBits_tags_fixed (hd : 2 ≤ d) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ // 3 ≤ p.1 ∧ 2 * tagWriters d p.1 ≤ p.2}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2 p.val.1 (p.val.1 / 3 * d) l)
      (fun p => tagBits d p.val.1 p.val.2) 430 1
  /-- For `3 ≤ K`, `2 ≤ d ≤ V` and `2 * valueWriters d K V ≤ S`, use `valueBits`
  with factor 521 and no additive term. -/
  tightBits_values_fixed (hd : 2 ≤ d) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : ValueLimits d) l => Admissible.stale d l ∧ NamesBelow p.S p.K p.V l)
      (fun p => valueBits d p.K p.V p.S) 521 0
  /-- For `1 ≤ S ≤ K` and `V = d ≥ 2`, use `Few.fewBits` with factor 1332 and no additive term. -/
  tightBits_few (hd : 2 ≤ d) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2 p.val.1 d l)
      (fun p => Few.fewBits d p.val.1 p.val.2) 1332 0
  /-- For `M ≥ 1`, `1 ≤ S ≤ K` and `2 ≤ d ≤ V ≤ M*d`, use `Few.fewBits` with
  factor `M * (1332 + 18 * Nat.clog 2 M)` and no additive term. -/
  tightBits_ratio (M : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ M) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 ∧ d ≤ p.2.1 ∧ p.2.1 ≤ M*d}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => Few.fewBits d p.val.1 p.val.2.2) (M * (1332 + 18 * Nat.clog 2 M)) 0
  /-- For `M ≥ 1`, `1 ≤ S ≤ K`, `S ≤ M` and `2 ≤ d ≤ V`, use `Few.rangeBits`
  with factor `952*M` and no additive term. -/
  tightBits_range (M : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ M) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 ∧ p.2.2 ≤ M ∧ d ≤ p.2.1}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => Few.rangeBits d p.val.1 p.val.2.1 p.val.2.2) (952*M) 0
  /-- For `1 ≤ S ≤ K`, `2 ≤ d ≤ V` and `K*S ≤ Nat.clog 2 (V+1)`, use `Few.nameBits`
  with factor 5360 and no additive term. -/
  tightBits_live (hd : 2 ≤ d) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 ∧ d ≤ p.2.1 ∧
          p.1*p.2.2 ≤ Nat.clog 2 (p.2.1+1)}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => Few.nameBits d p.val.1 p.val.2.1) 5360 0
  /-- For positive `K` and `S`, `2 ≤ d ≤ V` and `(S + K*d)*(K+1) ≤ Nat.clog 2 (V+1)`,
  use `Few.nameBits` with factor 402 and no additive term. -/
  tightBits_names (hd : 2 ≤ d) :
    (queryChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.2 ∧ d ≤ p.2.1 ∧
          (p.2.2 + p.1*d)*(p.1+1) ≤ Nat.clog 2 (p.2.1+1)}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => Few.nameBits d p.val.1 p.val.2.1) 402 0

/-- The query checker has the ten bounds of `Query.Bounds d` on their respective
classes. Each comparison uses the original lower bound, factor and additive term. -/
theorem query_bounds (d : ℕ) : Query.Bounds d where
  tightBits K V hk hv := tightBits_query (tightBits d K V hk hv) (fun _ _ h => h.1)
  tightBits_window_fixed K hd hk :=
    tightBits_query (tightBits_window_fixed d K hd hk) (fun _ _ h => h.1)
  tightBits_keys_fixed hd := tightBits_query (tightBits_keys_fixed d hd) (fun _ _ h => h.1)
  tightBits_tags_fixed hd := tightBits_query (tightBits_tags_fixed d hd) (fun _ _ h => h.1)
  tightBits_values_fixed hd := tightBits_query (tightBits_values_fixed d hd) (fun _ _ h => h.1)
  tightBits_few hd := tightBits_query (Few.tightBits_few d hd) (fun _ _ h => h.1)
  tightBits_ratio M hd hm := tightBits_query (Few.tightBits_ratio d M hd hm) (fun _ _ h => h.1)
  tightBits_range M hd hm := tightBits_query (Few.tightBits_range d M hd hm) (fun _ _ h => h.1)
  tightBits_live hd := tightBits_query (Few.tightBits_live d hd) (fun _ _ h => h.1)
  tightBits_names hd := tightBits_query (Few.tightBits_names d hd) (fun _ _ h => h.1)

/-- At each depth the query checker monitors CC on `Admissible.stale d`.
For two inputs there with the same admissible continuations, different states imply
a distinguishing continuation. The ten bounds count reached states on the classes
in `Query.Bounds d`. They do not bound the stored tree size, step time or work space. -/
theorem query_guarantees (d : ℕ) :
    (queryChecker d).Monitors .cc (Admissible.stale d) ∧
    (queryChecker d).ExactRel .cc (Admissible.stale d) (Admissible.stale d) ∧
    Query.Bounds d :=
  ⟨monitors_query d, exactRel_query d, query_bounds d⟩

end IsolationMonitoring.Optimal.CC.Window
