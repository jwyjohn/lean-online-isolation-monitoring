# IsolationMonitoring

`IsolationMonitoring` is a Lean 4 framework for black-box isolation checking of databases.
A black-box checker gets the session index and the operations of each transaction as the client
sees them. It tests whether the history satisfies an isolation level.

An online checker gets one transaction at a time. The framework specifies its verdict on a
given set of inputs. The proofs cover six isolation levels, the memory that a checker needs,
and the work of specific checkers. The reference checkers and the examples are executable.

## Build

The project uses Lean `v4.37.1`, Mathlib `v4.37.1`, and CSLib `v4.37.1`.

```
lake exe cache get
```

```
lake build
```

```
lake test
```

- `lake exe cache get` gets the Mathlib build cache. Do this one time.
- `lake build` builds the framework.
- `lake test` builds the tests. The tests contain the executable checks and the axiom audit.

## Layout

The library is in `IsolationMonitoring/`. The root `IsolationMonitoring.lean` imports each module.

| Directory | Contents |
|---|---|
| `Foundations/` | Relations, orders, restricted transitive closure, graph changes and counting |
| `Model/` | Operations, transactions, histories, abstract histories and streams |
| `Isolation/` | Axioms, levels, hierarchy, saturation, restriction and finite commit orders |
| `Database/` | Stores, serial execution and database systems |
| `Checker/` | Offline and online checkers, conversions and reference checkers |
| `Machine/` | Costs, reruns, query programs and state size |
| `Complexity/` | Size parameters and bounds |
| `Examples/` | Anomaly histories and strictness of the hierarchy |
| `Targets.lean` | Project claims and the names of their proofs |
| `Monitoring/` | Input conditions, traces, bits, prefixes, arrival order, new edges and probes |
| `Monitoring/TwoKeys/` | Space bounds with two keys |
| `Monitoring/NotFinal.lean` | Final verdicts and violating extensions |
| `Monitoring/SingleSession/` | One session, level equivalence and the store checker |
| `Monitoring/OneKey/` | Space bounds from permutations of writes |
| `Monitoring/Incremental/` | Two incremental checkers and their reachability queries |
| `Monitoring/Forget/` | Old values, distinguishability and equal states |
| `Monitoring/Pending/` | Completion of histories, three verdicts and late writers |
| `Monitoring/Staleness/` | Version lists, bounded arrival staleness, a checker and its state size |
| `Monitoring/VectorTime/` | Explicit vector times and changes to old entries |
| `Monitoring/Optimal/` | Admissible inputs, exactness, bit bounds and space lower bounds |
| `Monitoring/Optimal/CC/` | CC checkers for one key, many keys and a window of versions |
| `Monitoring/Optimal/SI/` | One key for SI and SER, many keys and a window of versions for SI |
| `Monitoring/Optimal/SER/` | SER checkers for many keys and a window of versions |

These modules under `Monitoring/Optimal/` give the window bounds.
The suffix `*` selects all modules with the given prefix.

| Modules | Contents |
|---|---|
| `Basic`, `SI/FrontClass`, `SER/WindowClass` | Lower bounds from one `SameFutures` class |
| `CC/WindowCompact`, `CC/WindowKeys` | A code for CC and joint bounds at value limit `d` |
| `CC/WindowTags`, `CC/WindowTagBits` | CC bounds from choices of source, target key and reader |
| `CC/WindowValue*` | CC bounds from tags and value names for each value limit at least `d` |
| `CC/WindowProject*` | The CC checker that projects the state after each successful step |
| `CC/WindowFutures`, `CC/WindowCover` | Counterexamples to `ExactRel` for CC at depth two |
| `SI/FrontCount*` | SI codes and bounds in the session, key, window and value limits |
| `SI/FrontRange*` | SI schedules, chains of writers and bounds for value names |
| `SI/FrontRangePair*`, `SI/FrontRangeCover` | SI checker with bit tests and bounds at depth two |
| `SER/WindowCount*` | Expansion of inputs, comparison with SI and joint bounds for SER |

`IsolationMonitoringTest.lean` imports the executable checks and the axiom audit from
`IsolationMonitoringTest/`. Module docstrings describe the main results.

## From paper concepts to Lean names

Project names are relative to `IsolationMonitoring`. The name `Cslib.Algorithms.Lean.TimeM` is
absolute.

Both `writerFirst` and `noLateWriter` require a differentiated, internally consistent history.
In the input conditions, a read is an external read. An arrival overwrites a key when it writes
the key and an earlier arrival wrote it.

For the space bounds, `I` is the level and `A` is the set of admissible inputs.
The bounds count states on a class `P` or on each class `P n` of a family.

| Concept | Lean name |
|---|---|
| Read or write operation | `Op` |
| Transaction | `Txn` |
| Transaction identifier (session, position) | `TxnId` |
| History (a list of sessions) | `History` |
| Session order `so` | `History.so` |
| Abstract history: session order, written keys and ordered reads with writers | `AbsHistory` |
| Abstract history of a history | `History.toAbs` |
| Write-read relation `wr` | `AbsHistory.wr`, `AbsHistory.wrK` |
| Unique last write of each key and value across transactions | `History.Differentiated` |
| Each external read has a matching last write in the history | `History.ReadsResolved` |
| Internal consistency | `Txn.IntConsistent`, `History.IntConsistent` |
| Prefix of a history | `H₁ ≤ H₂` |
| Arrival of one transaction | `Arrival`, `History.ofTrace` |
| Batch, stream | `Batch`, `Stream` |
| Self-contained stream | `Stream.SelfContained` |
| Clean input with natural keys and values | `Targets.Clean` |
| Writers present at each prefix | `Admissible.prefixResolved` |
| Each read has an earlier writer | `Admissible.writerFirst` |
| Each read has an earlier writer or no writer in the input | `Admissible.noLateWriter` |
| `writerFirst` and each overwrite reads the key | `Admissible.noBlindOverwrite` |
| `noLateWriter`, each overwrite reads an earlier version of its key | `Admissible.resolvedUpdate` |
| Values of the last writes to a key per arrival, newest first | `Staleness.versions` |
| No duplicates in `versions` for a differentiated history | `Staleness.versions_nodup` |
| A match in the first `d` entries gives the same match at `i < d` | `Staleness.get_version` |
| Each read uses one of the last `d` earlier versions of its key | `Staleness.Fresh d` |
| `writerFirst` and `Staleness.Fresh d` | `Admissible.stale d` |
| `noBlindOverwrite` and `Staleness.Fresh d` | `Admissible.updateStale d` |
| No satisfying extension, or both kinds of extension | `Pending.Doomed`, `Pending.Open` |
| Value that no satisfying continuation can read externally | `Forget.Dead` |
| Axiom schema of Biswas and Enea | `AxiomHolds`, `Premise` |
| Isolation level | `Level` (`rc`, `ra`, `cc`, `pc`, `si`, `ser`) |
| Commit order | `IsCommitOrder` |
| History satisfies level | `H ⊨ I` (`History.Sat`) |
| Saturated graph for RC, RA, CC | `AbsHistory.saturation` |
| Key-value store | `Store`, `Txn.exec` |
| Serial schedule | `History.SerialOrder`, `History.Serializable` |
| Database system | `Database`, `Database.Provides` |
| Offline checker | `OfflineChecker`, `OfflineChecker.Decides` |
| Online checker | `OnlineChecker`, `OnlineChecker.Monitors` |
| Rerun construction | `OfflineChecker.rerun`, `OfflineAlg.rerun` |
| Time cost | `Cslib.Algorithms.Lean.TimeM`, `foldlT` |
| Online algorithm with costs | `OnlineAlg` |
| Incremental reachability | `ReachQuery`, `ReachProg`, `ReachImpl` |
| Number of reachability tests plus the number of edge insertions | `Incremental.totalQueries` |
| Number of changes to old vector time entries | `VectorTime.totalChanges` |
| Distinguishable inputs | `OnlineChecker.Distinguishable` |
| Different states on `P` imply distinguishable inputs for `I` on `A` | `OnlineChecker.Exact` |
| The two inputs admit exactly the same continuations under `A` | `OnlineChecker.SameFutures` |
| `Exact` for pairs in `P` with the same admissible continuations | `OnlineChecker.ExactRel` |
| Bit bound for an injective code of the states reached on `P` | `OnlineChecker.UsesBits` |
| Each checker correct for `I` on `A` needs at least `b` bits on `P` | `OnlineChecker.NeedsBits` |
| Lower bound `L n` and code of `c * L n + c'` bits on each `P n` | `OnlineChecker.TightBits` |
| Sum of the numbers of distinct keys that each arrival writes | `Optimal.numVersions` |
| Session indices below `S`, keys below `K` and values below `V` | `Optimal.NamesBelow S K V` |
| `NamesBelow n n n` and at most `n` versions | `Optimal.Bounded n` |
| `updateStale d` and `NamesBelow S K V` | `SI.Within d K V S` |
| Lower bound from a set in one `SameFutures` class | `OnlineChecker.ExactRel.needsBits` |
| CC checker that keeps all versions until rejection | `Optimal.CC.Window.retainingChecker` |
| Values, frontier membership and writer order | `Optimal.CC.Window.CompactCode` |
| Bits for CC when all versions fit in the window | `Optimal.CC.Window.compactBits` |
| Session slots for writers in the CC tag construction | `Optimal.CC.Window.tagWriters` |
| One bit per source, target key and reader slot | `Optimal.CC.Window.tagBits` |
| Restriction of a larger CC window to depth `d` | `Optimal.CC.Window.narrow` |
| Writer slots for CC with a value limit | `Optimal.CC.Window.valueWriters` |
| One bit per active source, target key and reader slot | `Optimal.CC.Window.valueTags` |
| CC bounds from tags for intermediate value limits | `Optimal.CC.Window.tightBits_between` |
| Count for two rounds of value names | `Optimal.CC.Window.ValueCount.count_rounds` |
| Lower bound from two rounds of writes | `Optimal.CC.Window.ValueCount.needsBits_rounds` |
| Larger of the CC tag and name lower bounds | `Optimal.CC.Window.valueBits` |
| Sum of the CC tag and name costs | `Optimal.CC.Window.valueRate` |
| Comparison of the sum with the lower bound | `Optimal.CC.Window.valueBits_scale` |
| CC bounds for each value limit at least `d` | `Optimal.CC.Window.tightBits_values` |
| Triples of name limits for fixed depth `d` | `Optimal.CC.Window.ValueLimits` |
| CC bounds on these triples | `Optimal.CC.Window.tightBits_values_fixed` |
| Sources whose key tags the projection keeps | `Optimal.CC.Window.Projection.retained` |
| Restriction of key tags to a set of sources | `Optimal.CC.Window.Projection.trim` |
| Projection of the CC window state | `Optimal.CC.Window.project` |
| CC checker that projects the state after each step | `Optimal.CC.Window.projectChecker` |
| Correctness of the projected CC checker | `Optimal.CC.Window.monitors_project` |
| Transfer of CC bit bounds to the projected checker | `Optimal.CC.Window.usesBits_project` |
| `ExactRel` at depths zero and one | `Optimal.CC.Window.exactRel_project_small` |
| Failure of `ExactRel` at depth two | `Optimal.CC.Window.not_exactRel_project_two` |
| Source position with key below `K` and lag below `d - 1` | `SI.Front.Source d K` |
| Optional triple of a source, a key and a set of keys | `SI.Front.SessionCode` |
| SI code with a shared table of ranks and one code per session | `SI.Front.CountCode` |
| Bits for the shared tables of the SI code | `SI.Front.tableBits` |
| Bits for one session in the SI code | `SI.Front.sessionBits` |
| Shared tables plus one session in bits | `SI.Front.countExtra` |
| Rate in the session lower bound for `updateStale d` | `SI.Front.sessionRate` |
| SI code with columns and session codes or a rejection | `SI.Front.FullCode` |
| Bits for the code with all versions in the window | `SI.Front.fullBits` |
| Maximum of the session, path and order bounds | `SI.Front.jointBits` |
| Multiplier `M * (Nat.clog 2 M + 1)` for `V - 1 ≤ M * (d - 1)` | `SI.Front.valueFactor` |
| One transaction per session per round | `SI.Front.Schedule` |
| Lower bound from the order of writes in one session | `SI.Front.needsBits_times` |
| Lower bound from the times of reads in each session | `SI.Front.needsBits_groups` |
| Lower bound from blocks of keys that share sessions | `SI.Front.needsBits_blocks` |
| Maximum of these bounds and the order bound for versions | `SI.Front.fewBits` |
| Code with chains of writers and its size in bits | `SI.Front.ChainCode`, `SI.Front.chainBits` |
| SI bounds for `2 ≤ d ≤ V` and `1 ≤ S ≤ K` | `SI.Front.needsBits_few`, `SI.Front.usesBits_few` |
| Limits on sessions, keys, values and the cost of one value | `SI.Front.FewLimits` |
| SI bounds for the front checker on these limits | `SI.Front.tightBits_few` |
| Count for two successive codes of a table | `SI.Front.two_codes` |
| SI lower bound from value names | `SI.Front.letterBits`, `SI.Front.needsBits_letters` |
| Larger of the name bound and the bound for few sessions | `SI.Front.rangeBits` |
| SI bounds for `3 ≤ d`, `1 ≤ S ≤ K` and `2 ≤ V` | `SI.Front.tightBits_range` |
| SI checker with bit tests at depth two | `SI.Front.Pair.pairChecker` |
| Relation to the front checker and correctness | `SI.Front.Pair.run`, `SI.Front.Pair.monitors` |
| Codes for tags and lags | `SI.Front.Pair.usesBits`, `SI.Front.Pair.usesBits_few` |
| Lower bound from the value tags at depth two | `SI.Front.Pair.tagBits` |
| Combined SI lower bound at depth two | `SI.Front.Pair.lowerBits` |
| SI bounds for the checker with bit tests | `SI.Front.Pair.tightBits_pair` |
| Repeat selected reads in a new transaction after each arrival | `Optimal.SER.Window.expand` |
| On `updateStale d`, SI after expansion iff SER before it | `Optimal.SER.Window.sat_expand_iff` |
| SER state count at most the SI front count on `SI.Within` | `Optimal.SER.Window.ncard_le_front` |
| Transfer of SI front code bounds to SER on `SI.Within` | `Optimal.SER.Window.usesBits_of_front` |
| Counts of operations, transactions, session slots and distinct keys | `Params`, `History.params` |
| One constant `c` gives `f p ≤ c * (g p + 1)` for every `p` | `BoundedBy f g` |

## Main theorems

| Statement | Lean name |
|---|---|
| Test for acyclicity after the addition of one edge | `acyclic_sup_edge_iff` |
| Acyclicity is equivalent to a strict total extension | `acyclic_iff_exists_strictTotalOrder` |
| Correct finite graph tests | `FinRel.reachable_iff`, `FinRel.acyclicB_iff` |
| SER ⇒ SI ⇒ PC ⇒ CC ⇒ RA ⇒ RC | `History.Sat.mono` |
| Each implication of the hierarchy is strict | `Examples.level_strict`, `Examples.sat_imp_iff_le` |
| Acyclicity of saturation characterizes RC, RA and CC | `History.sat_iff_acyclic` |
| Prefixes of differentiated histories preserve satisfaction | `History.Sat.of_le` |
| Permutations suffice for the search for a commit order | `History.sat_iff_exists_perm` |
| For a differentiated history: serializable ⇔ well-formed and SER | `History.serializable_iff` |
| The serial database provides SER | `serialDb_provides_ser` |
| Search decides all six levels | `Reference.search_decides` |
| Saturation decides RC, RA and CC | `Reference.saturation_decides` |
| Satisfaction is decidable if key and value equality is decidable | instance `Decidable (H ⊨ I)` |
| Reruns preserve correctness | `OfflineChecker.Decides.rerun_monitors` |
| Correct online and offline checkers agree | `OnlineChecker.Monitors.verdictAfter_eq_of_decides` |
| Rerun time sums offline times on nonempty prefixes | `OfflineAlg.rerun_totalTime` |
| Correct queries agree from equal relations | `ReachImpl.run_eq`, `ReachImpl.numQueries_eq` |
| Distinguishable inputs force state bits | `OnlineChecker.Monitors.le_bits_of_distinguishable` |
| In the real numbers, `BoundedBy f g` ⇔ `f =O[⊤] (g + 1)` | `boundedBy_iff_isBigO` |

A history is well-formed if each transaction is internally consistent and each external read has a
matching last write. The agreement of an online and an offline checker is for the same level. The
trace must be admissible for the online checker, and its history for the offline checker.

## Proved claims

`Monitoring/TwoKeys/LowerBound.lean` proves both space claims on `Targets.Clean`.

| Levels | Claim | Proof |
|---|---|---|
| RC, RA, CC | `Targets.spaceLowerBound_weak` | `TwoKeys.spaceLowerBound_weak_holds` |
| PC, SI, SER | `Targets.spaceLowerBound_strong` | `TwoKeys.spaceLowerBound_strong_holds` |

`Targets.SpaceLowerBound I A` gives, for each `N`, a family of `2 ^ N` inputs. Each input
has at most `c * (N + 1)` operations for a common constant `c`. Each pair of different inputs
has a common suffix that puts both extended inputs in `A` and gives opposite verdicts for `I`.
For a checker correct on `A`, the states on the family need at least `N` bits
(`Targets.SpaceLowerBound.le_bits`). Its state type is infinite
(`Targets.SpaceLowerBound.not_finite`).

## Results on online monitoring

The first column gives the namespace under `IsolationMonitoring`. In the table, **general**
means any key and value types with decidable equality. **Natural** means that both types are
`ℕ`. The weak levels are RC, RA and CC. The levels from RA to SER are RA, CC, PC, SI and SER.
The results apply to all six levels unless the row specifies a level.

* A differentiated history has at most one transaction with a given last write of a key and
  value. A well-formed history has internally consistent transactions and a writer for each
  external read. A clean input (`Targets.Clean`) has both properties and natural types.
* `Admissible.prefixResolved` requires differentiation, internal consistency and a writer
  for each external read at every prefix. A writer-first input (`Admissible.writerFirst`)
  also requires each writer to arrive strictly before its reader.
* `UsesBits P b` bounds the bits for a code of the states reached on inputs in `P`.
  The set on which the checker must be correct can be larger or smaller than `P`.
* `TwoKeys.Small` restricts writer-first inputs to keys and sessions 0 and 1 and at most
  two operations per transaction. `OneKey` restricts writer-first inputs to key 0
  and sessions 0 and 1. `OneKey.OneSession` further restricts the session to 0.
* `SingleSession.OneSessionAnyKeys` requires a writer-first input with at most one session index
  among the arrivals. `SingleSession.BoundedInput K V` requires each key to be below `K` and each
  value below `V`.

<table>
<thead>
<tr><th>Topic and types</th><th>Main theorems</th><th>Result</th></tr>
</thead>
<tbody>
<tr>
<td>TwoKeys<br>Natural</td>
<td><code>exists_family</code><br><code>spaceLowerBound_small</code></td>
<td>For each N, the family has 2<sup>N</sup> pairwise distinguishable inputs in
<code>Small</code> with at most 2(N + 1) operations each.
This proves the space lower bound on <code>Small</code>.</td>
</tr>
<tr>
<td>TwoKeys<br>Natural</td>
<td><code>le_bits_family</code><br><code>usesBits_family</code></td>
<td>Correctness on a set that contains <code>Small</code> requires at least N bits for
the states on <code>family N</code>. For any checker, N bits suffice on this family.</td>
</tr>
<tr>
<td>TwoKeys<br>Natural</td>
<td><code>le_bits_bounded</code><br><code>exists_finite_monitors_bounded</code></td>
<td>Restrict <code>Small</code> to at most N + 2 arrivals and values at most N.
Each checker correct on this set needs at least N bits for its states on the set.
A correct finite checker exists on the set.</td>
</tr>
<tr>
<td>TwoKeys<br>Natural</td>
<td><code>not_usesBits_ops_le</code><br><code>not_finite_clean</code></td>
<td>For a checker correct on a set that contains <code>Small</code>, no fixed bit count
suffices on all inputs with at most m operations for m ≥ 2 and unrestricted values.
Each checker correct on clean inputs has infinitely many states.</td>
</tr>
<tr>
<td>NotFinal<br>Natural</td>
<td><code>exists_violating_extension</code><br>
<code>exists_violating_extension_writerFirst</code><br>
<code>exists_violating_extension_prefixResolved</code></td>
<td>Each clean, writer-first or <code>prefixResolved</code> input has a suffix of three
arrivals that preserves the respective input condition and violates all six levels.</td>
</tr>
<tr>
<td>NotFinal<br>General</td>
<td><code>exists_violating_extension_of_infinite</code></td>
<td>With a nonempty key type and infinitely many values, each internally consistent input
in <code>Admissible.selfContained</code> has a three-arrival extension that preserves both
conditions and violates all six levels.</td>
</tr>
<tr>
<td>NotFinal<br>Natural</td>
<td><code>violation_final_and_satisfaction_not_final</code><br>
<code>verdict_final_iff_false</code></td>
<td>A violation persists on clean extensions, and each clean input has a violating clean
extension. On a clean input, the verdict of a checker correct on clean inputs stays the same
on all clean extensions exactly when it is false.</td>
</tr>
<tr>
<td>SingleSession<br>General</td>
<td><code>sat_iff_sat</code><br><code>sat_iff_execAll</code><br>
<code>storeChecker_monitors_of_wellFormed</code></td>
<td>On any input with one session, the levels from RA to SER agree.
If its history is differentiated and well-formed, these levels hold exactly when execution
in arrival order from the empty store succeeds. The store checker is correct on this domain
for each of these levels.</td>
</tr>
<tr>
<td>SingleSession<br>Natural</td>
<td><code>spaceLowerBound_iff</code><br><code>dichotomy_keys</code></td>
<td>For writer-first inputs with key 0 and session 0, the space lower bound holds exactly
at RC. On <code>OneSessionAnyKeys</code> it holds at every level, and with keys restricted
to any fixed positive initial range it holds exactly at RC.</td>
</tr>
<tr>
<td>SingleSession<br>Natural</td>
<td><code>value_bound_writes</code><br><code>not_usesBits</code></td>
<td>Fix a level from RA to SER. Let a checker be correct at this level on writer-first inputs
with key 0 and session 0 (<code>OneSessionOneKey</code>). A b-bit code on all of
<code>OneOrTwoWrites V</code> requires V ≤ 2<sup>2b</sup>. Each input of this set has one or
two single-write transactions with distinct values below V. With unrestricted values, no fixed
code length suffices on <code>OneSessionOneKey</code> with at most two arrivals and two
operations.</td>
</tr>
<tr>
<td>SingleSession<br>Natural</td>
<td><code>store_memory</code><br><code>exists_checker_same_state</code></td>
<td>From RA to SER, correctness on <code>OneSessionAnyKeys</code> requires at least
<code>K * Nat.log 2 V</code> bits on <code>BoundedInput K V</code>, and the correct store
checker uses at most <code>K * Nat.clog 2 (V + 1) + 1</code> bits there. At each of these
levels, some checker correct on <code>OneSessionAnyKeys</code> reaches the same state on two
members of <code>OneSessionAnyKeys</code> that produce different stores.</td>
</tr>
<tr>
<td>OneKey<br>Natural</td>
<td><code>distinguishable_of_ne</code><br><code>rc_distinguishable_of_ne</code><br>
<code>spaceLowerBound_oneKey</code></td>
<td>Session 0 writes each natural value below N once to key 0, with one write per transaction.
Different permutations of these writes give distinguishable inputs on <code>OneKey</code>.
For RC, they are distinguishable even on <code>OneSession</code>.
The space lower bound holds on <code>OneKey</code> at every level.</td>
</tr>
<tr>
<td>OneKey<br>Natural</td>
<td><code>factorial_le_card_small</code><br><code>exists_finite_monitors_small</code></td>
<td>Restrict <code>OneKey</code> to at most N + 2 arrivals, N + 3 operations and values
at most N. Each correct finite checker on this set needs at least N! states.
A correct finite checker exists on this set.</td>
</tr>
<tr>
<td>OneKey<br>Natural</td>
<td><code>factorial_le_two_pow</code><br><code>rc_factorial_le_two_pow</code><br>
<code>usesBits_u</code></td>
<td>For a checker correct on <code>OneKey</code>, a code of b bits on the permutation
family requires N! ≤ 2<sup>b</sup>. The same bound holds for RC with correctness on
<code>OneSession</code>. For any checker, <code>Nat.clog 2 (N!)</code> bits suffice on
the family.</td>
</tr>
</tbody>
</table>

For the incremental checkers, a query is an edge insertion or a reachability test.
The count excludes local operations such as the search for writers. Let `n` be the transaction
count and `k` the length of the session list, including empty sessions.
A value is dead for an input set if every extension in the set that adds an external read
of that value for its key violates the level.

<table>
<thead>
<tr><th>Topic and types</th><th>Main theorems</th><th>Result</th></tr>
</thead>
<tbody>
<tr>
<td>Incremental<br>General</td>
<td><code>checker_monitors</code><br><code>lastWriterChecker_monitors</code><br>
<code>checker_verdictAfter_eq_saturation</code><br>
<code>lastWriterChecker_verdictAfter_eq</code></td>
<td>With correct reachability, the full rule and the last-writer rule are correct on
<code>prefixResolved</code> inputs at each weak level. The full rule agrees with reference
saturation on each prefix. The last-writer rule gives the same verdict as the full rule.</td>
</tr>
<tr>
<td>Incremental<br>Natural</td>
<td><code>checker_monitors_iff</code><br><code>lastWriterChecker_monitors_iff</code><br>
<code>checker_not_monitors_clean</code><br><code>lastWriterChecker_not_monitors_clean</code></td>
<td>With correct reachability, each checker is correct on writer-first inputs exactly at
the weak levels. Each checker can fail on clean inputs at every weak level.</td>
</tr>
<tr>
<td>Incremental<br>General</td>
<td><code>totalQueries_checker</code><br><code>totalQueries_rc_le</code></td>
<td>For a weak level on a <code>prefixResolved</code> input, full-rule queries plus nonempty
sessions equal n plus the number of write-read pairs plus twice the number of inferred pairs.
For RC with at most r external reads per transaction, the count is at most n(r² + 1).</td>
</tr>
<tr>
<td>Incremental<br>General</td>
<td><code>length_newEdges_lastWriter_le</code><br><code>ncard_reverse_le_readAge</code></td>
<td>On a <code>prefixResolved</code> input, the last-writer rule adds at most (k − 1)r
new inferred edges for an arrival with r external reads, with k measured after the arrival.
At a weak level on a writer-first input, a read gives at most as many reverse edges as
there are intervening writers of the key.</td>
</tr>
<tr>
<td>Incremental<br>Natural</td>
<td><code>no_linear_bound</code><br><code>no_linear_bound_of_size_one</code></td>
<td>At each weak level, no linear function of the operation count bounds full-rule queries
on all writer-first inputs that satisfy the level. For RA and CC this also holds with one
operation per transaction.</td>
</tr>
<tr>
<td>Incremental<br>General</td>
<td><code>time_queryRun_le</code></td>
<td>If each insertion and each reachability test costs at most c, the cost charged to
<code>queryRun</code> is at most c times the query count for any rule and input.</td>
</tr>
<tr>
<td>Forget<br>General</td>
<td><code>sat_reader_iff</code></td>
<td>On a differentiated input, the addition of one transaction with a single read in an
unused session leaves satisfaction unchanged.</td>
</tr>
<tr>
<td>Forget<br>General, natural for clean inputs</td>
<td><code>dead_writerFirst_iff</code><br><code>dead_prefixResolved_iff</code><br>
<code>dead_clean_iff</code></td>
<td>On each of the three input sets, a value with a writer is dead exactly when the current
history violates the level. The input and its extensions must belong to the same set.</td>
</tr>
<tr>
<td>Forget<br>General, natural for clean inputs</td>
<td><code>dead_oneSession_writerFirst_iff</code><br>
<code>dead_oneSession_prefixResolved_iff</code><br><code>dead_oneSession_clean_iff</code></td>
<td>Restrict each of those sets to one session. On a satisfying input, a value with a writer
is dead exactly when the level is at least RA and a later transaction writes the key again.</td>
</tr>
<tr>
<td>Forget<br>General</td>
<td><code>exists_monitors_iff</code><br><code>exists_monitors_state_map_iff</code><br>
<code>exists_monitors_run_eq_iff</code></td>
<td>For any input set, a correct checker can give equal states to all pairs in an equivalence
stable under one arrival exactly when it relates no distinguishable pair. The same test
applies to equality under a state map stable under a step. For one pair of equal length,
indistinguishability alone is necessary and sufficient.</td>
</tr>
<tr>
<td>Forget<br>Natural</td>
<td><code>not_distinguishable_not_transitive</code><br>
<code>not_exists_monitors_join</code></td>
<td>On any set that contains all writer-first inputs and only clean inputs,
indistinguishability fails transitivity. No correct checker can give equal states to all
indistinguishable pairs on such a set.</td>
</tr>
<tr>
<td>Forget<br>General</td>
<td><code>writer_isSome_eq_of_run_eq</code></td>
<td>With infinitely many values and correctness on all differentiated inputs, equal states
after two satisfying differentiated inputs imply that the histories agree on the existence
of a writer for every key and value.</td>
</tr>
</tbody>
</table>

For clean final inputs, a prefix is **doomed** if it has no satisfying clean extension.
It is **open** if it has both a satisfying and a violating clean extension. The empty suffix
is allowed. The completion adds one writer for each missing key and value.

`Fresh d` requires each external read to use one of the last `d` earlier versions of its key
in arrival order. `Admissible.stale d` requires both `Fresh d` and a writer-first input.

`OneKey.writerPrefixes N` contains all orders of the writes of values below `N` to key 0.
Session 0 writes each value once, with one write per transaction. Let `i` and `j` be the
positions of values `x` and `y` in this order. Positions start at zero.

The following definitions use the namespaces `Window` and `Sessions` under `Staleness`.

* `Window.orderProbe` uses `OneKey.rcCont x y` for RC. One transaction in session 0 reads
  `x` and then `y`. For RA through SER it uses `OneKey.raCont x y N`. In `raCont x y c`,
  session 1 reads `x` and writes `c` in one transaction. Its next transaction reads `y`.
  `Window.orderProbeVersions I N` is `N` for RC and `N + 1` for RA through SER.
  `Window.separateReads x y` uses two transactions in session 1, each with one read.
* `Window.twoSessionInputs d V N` restricts `Admissible.stale d` to key 0 and sessions 0 and 1.
  Each value is below `V` and at most `N`. Each input has at most `N + 2` arrivals and
  `N + 3` operations in total.
* `Sessions.threeSessionInputs d` restricts `Admissible.stale d` to key 0, values below `d`
  and sessions 0, 1 and 2. Each input has at most `d + 2` arrivals. Each transaction has
  at most two operations.
* `Sessions.distinguishingPrefixes I d` selects `OneKey.writerPrefixes d` for RC.
  For RA through SER, it uses `OneKey.writerPrefixes (d - 1)` with an optional read at the end.
  This read in session 2 returns any one of the written values.

<table>
<thead>
<tr><th>Topic and types</th><th>Main theorems</th><th>Result</th></tr>
</thead>
<tbody>
<tr>
<td>Pending<br>General</td>
<td><code>exists_sat_extension_iff</code></td>
<td>A history has a differentiated, well-formed extension that satisfies the level exactly
when it is differentiated, internally consistent and its completion satisfies the level.</td>
</tr>
<tr>
<td>Pending<br>Natural</td>
<td><code>open_clean_iff</code><br><code>doomed_clean_iff</code></td>
<td>A prefix is open exactly when its history is differentiated and internally consistent
and its completion satisfies the level. All other prefixes are doomed.</td>
</tr>
<tr>
<td>Pending<br>Natural</td>
<td><code>simpleChecker_monitors</code><br><code>exactChecker_exact</code><br>
<code>simpleChecker_not_exact</code></td>
<td>For clean final inputs the simple checker gives a correct three-valued verdict at every
prefix. The exact checker also reports each doomed prefix immediately. The simple checker
can defer this report.</td>
</tr>
<tr>
<td>Pending<br>Natural</td>
<td><code>lateRead_open</code><br><code>lateRead_pending</code><br>
<code>hiddenRa_satisfied</code><br><code>hiddenRa_doomed</code></td>
<td>The prefix <code>lateRead</code> is open. Each correct three-valued checker for clean
final inputs that covers this prefix must return <code>pending</code>.
The history of <code>hiddenRa</code> satisfies all six levels. This prefix is doomed for
clean extensions from RA to SER.</td>
</tr>
<tr>
<td>Pending<br>Natural</td>
<td><code>boundedChecker_monitors</code><br><code>boundedChecker_deadline</code><br>
<code>cleanWithin_zero_iff</code><br><code>writerFirst_iff_lt</code></td>
<td>The bounded checker is correct for clean final inputs where writers arrive at most L
arrivals after their readers. After at least L more arrivals, all external reads of the
original prefix have writers or the checker reports a violation. At L = 0 the final input
set is exactly <code>prefixResolved</code>. A clean input is writer-first exactly when
each matching writer has a smaller arrival index than its reader.</td>
</tr>
<tr>
<td>Staleness<br>General</td>
<td><code>staleChecker_monitors_fresh</code><br><code>staleChecker_monitors</code></td>
<td>At each weak level the checker is correct on differentiated inputs with
<code>Fresh d</code>. This includes every input in <code>Admissible.stale d</code>.</td>
</tr>
<tr>
<td>Staleness<br>General</td>
<td><code>kept_run_le</code><br><code>entries_run_le</code></td>
<td>For every input, let K count the distinct keys and k the session slots. The list
<code>State.kept</code> has at most M = (K d + k)(1 + k K) identifiers, with repetitions.
The lists of versions, last transactions, anchors and reachability pairs have at most
M + M² entries in total.</td>
</tr>
<tr>
<td>Staleness<br>General</td>
<td><code>serialOrder_arrivalIds</code><br><code>trivial_monitors_stale_one</code></td>
<td>On <code>Admissible.stale 1</code>, arrival order is a serial schedule.
The checker that always accepts is correct at every level on this set.</td>
</tr>
<tr>
<td>Staleness<br>General</td>
<td><code>staleChecker_not_usesBits_stale</code><br>
<code>exists_finite_monitors_stale_iff</code></td>
<td>For nonempty key and value types and d ≥ 1, no fixed bit count suffices for the states
of <code>staleChecker</code> on <code>Admissible.stale d</code> with session 0 alone.
With at least two possible keys and infinitely many values, a correct finite checker on
<code>Admissible.stale d</code> exists exactly when d ≤ 1.</td>
</tr>
<tr>
<td>Staleness.Window<br>Natural</td>
<td><code>stale_rcCont_iff</code><br><code>stale_raCont_iff</code><br>
<code>stale_separateReads_iff</code></td>
<td>After a writer prefix of size N, <code>rcCont x y</code> and
<code>separateReads x y</code> each give an input in <code>Admissible.stale d</code>
exactly when N − i ≤ d and N − j ≤ d. For <code>raCont x y c</code>, the exact conditions
are N ≤ c, N − i ≤ d and N + 1 − j ≤ d.</td>
</tr>
<tr>
<td>Staleness.Window<br>Natural</td>
<td><code>sat_orderProbe_iff</code><br><code>pairwise_orderProbe_iff</code><br>
<code>distinguishable_stale_of_cc_le</code></td>
<td>For x ≠ y, the history with <code>orderProbe</code> satisfies I exactly when i &lt; j.
For N ≥ 2, these probes distinguish every pair of different orders on
<code>Admissible.stale d</code> exactly when N ≤ d for RC or N &lt; d for RA through SER.
For CC through SER, separate reads distinguish all orders when N ≤ d.</td>
</tr>
<tr>
<td>Staleness.Window<br>Natural</td>
<td><code>ncard_run_writerPrefixes</code><br><code>usesBits_writerPrefixes_iff</code></td>
<td>Let r = <code>orderProbeVersions I N</code>. For r ≤ d, each checker correct at I on
<code>Admissible.stale d</code> reaches exactly N! states on <code>OneKey.writerPrefixes N</code>.
For r ≤ min(d, V), correctness at I on <code>twoSessionInputs d V N</code> gives a minimum
of <code>Nat.clog 2 (N!)</code> bits on the same prefixes.</td>
</tr>
<tr>
<td>Staleness.Window<br>Natural</td>
<td><code>factorial_le_card_twoSessionInputs</code><br>
<code>factorial_le_card_of_cc_le</code><br>
<code>exists_finite_monitors_twoSessionInputs</code></td>
<td>A correct finite checker exists on <code>twoSessionInputs d V N</code> at each level.
Each such checker needs at least N! states if N ≤ min(d, V) for RC or CC through SER,
or if N &lt; min(d, V) for RA.</td>
</tr>
<tr>
<td>Staleness<br>General</td>
<td><code>infinite_image_stale</code></td>
<td>With at least two keys, infinitely many values and d ≥ 2, each checker correct on
<code>Admissible.stale d</code> reaches infinitely many states on this set.</td>
</tr>
<tr>
<td>Staleness.Sessions<br>Natural</td>
<td><code>ncard_run_distinguishingPrefixes</code></td>
<td>For d ≥ 1, each checker correct at level I on <code>Admissible.stale d</code> reaches
exactly d! states on the finite family <code>distinguishingPrefixes I d</code>.</td>
</tr>
<tr>
<td>Staleness.Sessions<br>Natural</td>
<td><code>factorial_le_card_threeSessionInputs</code><br>
<code>exists_finite_monitors_threeSessionInputs</code></td>
<td>A correct finite checker exists on <code>threeSessionInputs d</code> at each level.
For d ≥ 1, each such checker needs at least d! states.</td>
</tr>
<tr>
<td>Staleness.Sessions<br>Natural</td>
<td><code>usesBits_distinguishingPrefixes_iff</code><br>
<code>factorial_le_two_pow_threeSessionInputs</code></td>
<td>Let d ≥ 1 and let the checker be correct at level I on <code>threeSessionInputs d</code>.
On <code>distinguishingPrefixes I d</code>, b bits suffice exactly when d! ≤ 2<sup>b</sup>.
On the full finite set, a code of b bits also requires d! ≤ 2<sup>b</sup>.</td>
</tr>
<tr>
<td>Staleness.Sessions<br>Natural</td>
<td><code>rc_usesBits_writerPrefixes_iff</code><br>
<code>cc_usesBits_writerPrefixes_iff</code></td>
<td>Restrict <code>threeSessionInputs d</code> to session 0 for RC.
For CC through SER, restrict it to sessions 0 and 1 and one operation per transaction.
For a checker correct on the respective set, b bits suffice on
<code>OneKey.writerPrefixes d</code> exactly when d! ≤ 2<sup>b</sup>.</td>
</tr>
<tr>
<td>VectorTime<br>General</td>
<td><code>transGen_saturation_iff_lt_satTime</code><br>
<code>satTime_le_of_prefix</code></td>
<td>A transaction in the history reaches a target by one or more saturation edges exactly
when its index is below the corresponding session entry of the target. Entries never decrease
on an extension with a differentiated history.</td>
</tr>
<tr>
<td>VectorTime<br>General</td>
<td><code>totalChangesFin_eq</code><br><code>totalChanges_le</code></td>
<td>The executable count equals the total changes to old rows of the explicit vector time
table. For every input the total is at most n²k.</td>
</tr>
<tr>
<td>VectorTime<br>Natural</td>
<td><code>writerFirst_family</code><br><code>params_family</code><br>
<code>family_sat</code><br><code>family_not_sat</code></td>
<td>The family is writer-first. For m ≥ 1 it has 5m operations, 3m transactions, three
sessions and two keys. It satisfies RC, RA and CC for all m. For m ≥ 2 it violates PC,
SI and SER.</td>
</tr>
<tr>
<td>VectorTime<br>Natural</td>
<td><code>totalChanges_family</code><br><code>ncard_allChangedEntries_family</code><br>
<code>not_linear_totalChanges_of_bounded</code></td>
<td>At a weak level and m ≥ 1, the family gives m² + m(m − 1)/2 changes.
They affect 2m − 1 different entries. No linear function of the operation count bounds these
changes on all satisfying writer-first inputs with at most three sessions and two keys.</td>
</tr>
</tbody>
</table>

## Online checkers that reach space lower bounds

For CC, SI and SER, the library gives executable online checkers for one key, many keys and
arrival staleness at most `d`. Each checker has a proof of correctness on a set of admissible
inputs. The space results compare its states or bits with those of each checker correct on
the same set.

- With `Exact`, two inputs in `P` reach different states only if they are `Distinguishable`.
  Some common continuation must put both inputs in `A` and make exactly one history satisfy `I`.
  On any subset of `P`, compare the correct checkers that reach finitely many states there.
  A correct exact checker in this group reaches the fewest states
  (`OnlineChecker.Exact.isLeast_ncard`).
- `ExactRel` requires this implication only for pairs with the same admissible continuations
  (`SameFutures`). The state comparison then applies within each such class.
- With `TightBits`, the checker has a code of `c * L n + c'` bits for its states on each `P n`.
  The lower bound (`NeedsBits`) requires at least `L n` bits there for each checker correct
  for `I` on all of `A`. The factor `c` and the additive term `c'` are constant across the family.

Each upper bound `UsesBits` gives a code that is injective on the states reached on the
specified inputs. A code of `b` bits permits at most `2 ^ b` states there.
Before rejection, the CC and SER window checkers use two finite sets each.
Both SI window checkers use two finite maps. The bounds do not specify a memory layout.

The rows for many keys permit any number of keys. A window limits arrival staleness to `d`.
Theorem names belong to the namespace of the checker. Input sets belong to `Admissible`.
`Pair` denotes the namespace `SI.Front.Pair`.

Look for the modules under `Monitoring/Optimal/` in the directory for the level.
For SER with one key, use the `SI/` directory.
For `Checker`, see also `Model`, `Correct` and `Exact`.
For SER with many keys, `Bits` and `Tight` give the bit bounds.

The window rows use limits `K` on keys, `S` on sessions and `V` on values.
The last column gives the code size in terms of a lower bound in bits.
For CC, `tightBits_keys` and `tightBits_tags` add one bit.
All other formulas in the window rows have zero additive term.
[Window sizes and name limits](#window-sizes-and-name-limits) gives the bounds for each range.

- For CC, let `m = K / 3`, `a = m * (d - 1)` and `W = a + a * m`.
  Let `U = valueWriters d K V = a + min V a * m`.
- For SI and SER, let `R = (S - 1) * SI.Front.sessionRate d K`.
  For `tightBits_ratio` and `tightBits_proportional`, fix `M ≥ 1`.
  Let `F = SI.Front.valueFactor M` and `J = SI.Front.jointBits (min d V) (min K S) S`.
  In `tightBits_ratio`, `min K S = K`. In `tightBits_proportional`, fix `C ≥ 1`.

<table>
<thead>
<tr><th>Level, inputs</th><th>Checker and modules</th><th>Set for <code>monitors</code></th>
<th>Exactness</th><th>Bit bounds</th></tr>
</thead>
<tbody>
<tr>
<td>CC, one key</td>
<td><code>Optimal.CC.OneKey.checker</code><br><code>Checker</code></td>
<td><code>noLateWriter</code></td>
<td><code>exact_noLateWriter</code></td>
<td><code>usesBits</code></td>
</tr>
<tr>
<td>CC, many keys</td>
<td><code>Optimal.CC.ManyKeys.checker</code><br><code>Many*</code></td>
<td><code>noLateWriter</code></td>
<td><code>exact_noLateWriter</code></td>
<td><code>tightBits</code></td>
</tr>
<tr>
<td>CC, window</td>
<td><code>Optimal.CC.Window.windowChecker</code><br><code>Window*</code></td>
<td><code>stale d</code></td>
<td><code>not_exact</code><br><code>not_exactRel_two</code></td>
<td><code>tightBits_values</code> gives <code>521 * L</code> for
<code>3 ≤ K</code>, <code>2 ≤ d ≤ V</code> and <code>2 * U ≤ S</code>.
Here <code>L = valueBits d K V S</code>.<br>
<code>tightBits_between</code> gives <code>66 * L</code> under the same conditions
with <code>V ≤ a</code>. Here <code>L = valueTags d K V S</code>.<br>
<code>tightBits_keys</code> gives <code>33 * L + 1</code> for
<code>2 ≤ d = V</code>, <code>2 ≤ K</code>, <code>2 * d ≤ S</code> and
<code>(K / 2) * d ≤ S</code>. Here <code>L = d * (K / 2) * (S - d)</code>.<br>
<code>tightBits_tags</code> gives <code>430 * L + 1</code> for
<code>2 ≤ d</code>, <code>3 ≤ K</code>, <code>2 * W ≤ S</code>, <code>a ≤ V</code>
and <code>Nat.clog 2 (V + 1) ≤ m * (S - W)</code>. Here <code>L = tagBits d K S</code>.</td>
</tr>
<tr>
<td>SI, one key</td>
<td><code>Optimal.SI.OneKey.checker</code><br><code>Chain*</code></td>
<td><code>noLateWriter</code></td>
<td><code>exact_si</code></td>
<td><code>usesBits</code></td>
</tr>
<tr>
<td>SI, many keys</td>
<td><code>Optimal.SI.Many.siChecker</code><br><code>Many*</code></td>
<td><code>resolvedUpdate</code></td>
<td><code>exact_resolvedUpdate</code></td>
<td><code>tightBits</code></td>
</tr>
<tr>
<td>SI, window</td>
<td><code>SI.Front.checker</code><br><code>SI.Front.Pair.pairChecker</code> at depth two
<br><code>Front*</code></td>
<td><code>updateStale d</code> for the front checker<br>
<code>updateStale 2</code> for <code>Pair.pairChecker</code></td>
<td><code>exactRel</code> for the front checker</td>
<td>For the front checker, <code>tightBits_range</code> gives <code>2160 * L</code> for
<code>3 ≤ d</code>, <code>1 ≤ S ≤ K</code> and <code>2 ≤ V</code>.
Here <code>L = rangeBits d K V S</code>.<br>
<code>tightBits_few</code> gives <code>(1807 + 69 * M) * L</code> for
<code>2 ≤ d</code>, <code>1 ≤ S ≤ K</code>, <code>2 ≤ V</code> and fixed <code>M</code>
with <code>Nat.clog 2 (V + 1) ≤ M * (Nat.clog 2 (D + 1) + Nat.clog 2 (K + 1) + S)</code>.
Here <code>D = min d V</code> and <code>L = fewBits D K S</code>.<br>
<code>tightBits_joint</code> gives <code>61 * L</code> for
<code>2 ≤ d = V</code> and <code>K ≤ S</code>. Here <code>L = jointBits d K S</code>.<br>
For <code>2 ≤ d</code>, <code>2 ≤ V</code> and <code>V - 1 ≤ M * (d - 1)</code>,
<code>tightBits_ratio</code> gives <code>F * 61 * J</code> if <code>K ≤ S</code>.
For the same <code>d</code> and <code>V</code>, <code>tightBits_proportional</code> gives
<code>C ^ 2 * (F * 61) * J</code> if <code>K ≤ C * S</code>.<br>
<code>tightBits_count_large</code> gives <code>4 * R</code> for <code>2 ≤ d ≤ V</code>,
<code>K ≤ S</code> and <code>countExtra d K V ≤ R</code>.<br>
For <code>Pair.pairChecker</code>, <code>Pair.tightBits_pair</code> gives
<code>1880 * L</code> for <code>d = 2</code>, <code>1 ≤ K</code>, <code>1 ≤ S</code>
and <code>2 ≤ V</code>. Here <code>L = Pair.lowerBits K V S</code>.</td>
</tr>
<tr>
<td>SER, one key</td>
<td><code>Optimal.SI.OneKey.checker</code><br><code>Chain*</code></td>
<td><code>noLateWriter</code></td>
<td><code>exact_ser</code></td>
<td><code>usesBits</code></td>
</tr>
<tr>
<td>SER, many keys</td>
<td><code>Optimal.SER.serChecker</code><br><code>Checker</code></td>
<td><code>resolvedUpdate</code></td>
<td><code>exact_resolvedUpdate</code></td>
<td><code>tightBits</code></td>
</tr>
<tr>
<td>SER, window</td>
<td><code>Optimal.SER.Window.checker</code><br><code>Window*</code></td>
<td><code>updateStale d</code></td>
<td><code>exactRel</code></td>
<td><code>tightBits_joint</code> gives <code>61 * L</code> for
<code>2 ≤ d = V</code> and <code>K ≤ S</code>. Here <code>L = SI.Front.jointBits d K S</code>.<br>
For <code>2 ≤ d</code>, <code>2 ≤ V</code> and <code>V - 1 ≤ M * (d - 1)</code>,
<code>tightBits_ratio</code> gives <code>F * 61 * J</code> if <code>K ≤ S</code>.
For the same <code>d</code> and <code>V</code>, <code>tightBits_proportional</code> gives
<code>C ^ 2 * (F * 61) * J</code> if <code>K ≤ C * S</code>.<br>
<code>tightBits_count_large</code> gives <code>4 * R</code> for <code>2 ≤ d ≤ V</code>,
<code>K ≤ S</code> and <code>SI.Front.countExtra d K V ≤ R</code>.</td>
</tr>
</tbody>
</table>

SI and SER agree on every one-key history (`History.sat_si_iff_ser_oneKey`).
The same checker has proofs `monitors_si` and `monitors_ser`. For the SI front checker,
`monitors_updateStale` states `monitors` with the name `Admissible.updateStale`.
`Pair.monitors` proves correctness for the second SI checker on all of `updateStale 2`.

### Limits of these results

- For natural number keys and values, no checker correct on all writer-first inputs is exact
  there (`OnlineChecker.not_exact_writerFirst`).
- For one key, the exactness results and `usesBits` assume infinitely many values.
  On each subset of `noLateWriter`, the checker meets every bit bound that a checker
  correct on `noLateWriter` meets there.
- The one-key checkers and the CC checker for many keys are exact on `noLateWriter`.
  On `writerFirst` they give `monitors_writerFirst` and `exactRel_writerFirst`.
- The SI and SER proofs for many keys require a read from an earlier writer for each
  overwrite. On `noBlindOverwrite` they give `monitors_noBlindOverwrite`,
  `exactRel_noBlindOverwrite` and `tightBits_noBlindOverwrite`.
- `Optimal.SI.Many.writerFirst_counterexample` gives a writer-first input with a blind
  overwrite that violates SI and that the checker accepts.
- For many keys, `tightBits` counts states on admissible inputs in `Optimal.Bounded n`.
  The lower bound is `(n / 2) ^ 2` bits.
- For CC, let `2 ≤ d`, `1 ≤ K`, `2 ≤ V` and `1 ≤ S`. No checker correct on `stale d`
  is exact on the inputs there with `Optimal.NamesBelow S K V` (`not_exact`).
  The CC window checker also fails `ExactRel` on `stale 2` (`not_exactRel_two`).
- `Optimal.CC.Window.projectChecker` applies `project` after each successful step.
  It keeps the window cells and all conflict marks. `Projection.trim` keeps key tags only
  for sources in `Projection.retained`. Each such source has room for another write of its key
  or passes the test for a possible incoming path from the set (`Projection.CanAdd`).
  This is the largest set of live versions with that property.
  A second projection leaves the state unchanged (`project_idem`).
- For `2 ≤ d`, let an accepted prefix and the next arrival together belong to `stale d`.
  Projection before the step leaves the projected result of the step unchanged (`step_project`).
  For every `d`, `run_project` gives the projection of the original run on `stale d`.
  `monitors_project` proves correctness for CC on all of `stale d`.
  On each subset of `stale d`, `usesBits_project` transfers every `UsesBits` bound
  from `windowChecker d` to `projectChecker d`.
- For `d ≤ 1`, `exactRel_project_small` gives `ExactRel` on `stale d`.
  Two inputs in `stale d` with equal version lists for each key admit the same continuations
  (`sameFutures_of_versions`). At depth two, the inputs in `Cover.pair` have this property.
  They reach different projected states, and no common admissible continuation separates them at CC.
  Thus `projectChecker 2` fails `ExactRel` on `stale 2` (`not_exactRel_project_two`).
  Neither CC window checker has a proof of `ExactRel` on `stale d` for every `d`.
- For the SI front checker and the SER window checker, let `Q` be a subset of `updateStale d`.
  Each input in `Q` must admit the same continuations as one fixed input.
  Let a checker correct on `updateStale d` reach finitely many states on `Q`.
  The window checker for that level reaches at most as many states there
  (`ncard_le_sameFutures` for SI and `ncard_le` for SER).
  For SER, `isLeast_ncard` states the minimum when the window checker has finite image on `Q`.
  `ExactRel` gives no comparison across classes and no general minimum on `SI.Within d K V S`.
- The `exactRel` theorems for the SI front checker and the SER window checker use natural
  number keys and values.
  `OnlineChecker.ExactRel.mono` permits name limits on the prefixes.
  For SER, a separating continuation can still use a natural number larger than every
  value in both prefixes. The library gives no such SER theorem with a finite value
  type for both prefixes and continuations.
- For the SI front checker, `exactRel_of_infinite` permits any key type and any infinite value type.
  Both types must have decidable equality.
- In the SI counterexample, keys and values have type `Fin 2` in both prefixes and
  continuations. The SI front checker then fails `ExactRel` at `d = 2` (`not_exactRel_fin_two`).
- For natural number keys and values, a correct exact SI checker on all of `updateStale d`
  exists exactly when `d ≤ 1` (`SI.Front.exists_exact_iff`).

### Window sizes and name limits

The CC window bounds with name limits count states on inputs in `stale d`
with `Optimal.NamesBelow S K V`.
The SI and SER bounds count states on `SI.Within d K V S`. The limits on sessions `S`,
keys `K` and values `V` apply only to the inputs used to count states.
Each lower bound requires correctness on the full admissible set.

All parameters are natural numbers. Division rounds down and subtraction stops at zero.
For positive arguments, `Nat.log 2` rounds down and `Nat.clog 2` rounds up.

#### Lower bounds from equal continuations

Suppose that a checker has `ExactRel` on `P` for level `I` and admissible set `A`.
Let `Q` lie in both `P` and the measured class `P'`, within one `SameFutures` class under `A`.
Let `N` be at most the `Set.ncard` of the states reached on `Q`.
This count is zero for an infinite set.
Then `OnlineChecker.ExactRel.needsBits` gives a lower bound of `Nat.clog 2 N` bits on `P'`
for each checker correct for `I` on `A`.

For the SI front checker and the SER window checker, let `Q` be a subset of `SI.Within d K V S`.
Each input in `Q` must admit the same continuations under `updateStale d` as one fixed input.
Let `N` count the states that the window checker reaches on `Q`.
Then `needsBits_sameFutures` gives a lower bound of `Nat.clog 2 N` bits on all of
`SI.Within d K V S` for each checker correct on `updateStale d` at that level.

The largest state count in one class gives the strongest such bound.
The proof gives no sum across classes. The largest count can be less than the number of
states that the window checker reaches on the whole set.

#### CC

The CC definitions and theorems in this subsection belong to `Optimal.CC.Window`.
For `d ≤ 1`, `usesBits_zero` gives a code of zero bits on all of `stale d`.
The lower bounds for `windowChecker d` apply to each checker correct for CC on all of `stale d`.

**Tags and value names.** Let `m = K / 3` and `a = m * (d - 1)`.
Of the `a` source versions, `active d K V = min V a` can send signals.
The construction reserves `U = valueWriters d K V = a + min V a * m` writer sessions.
Let `T = valueTags d K V S = min V a * m * (S - U)`.

- `needsBits_limited` permits any `m`, `w` and `c` with `3 * m ≤ K`, `w + 1 ≤ d`,
  `w ≤ V`, `c ≤ min V (m * w)` and `m * w + c * m ≤ S`.
  Its lower bound is `c * m * (S - (m * w + c * m))` bits.
- With `m = K / 3`, `w = d - 1` and `c = min V a`, `needsBits_valueTags` gives the lower
  bound `T` for `2 ≤ d ≤ V` and `U ≤ S`.
  Each remaining session can select any subset of the links from active sources to target keys.
- For `d ≤ D`, `run_narrow` gives the state at depth `d` from the state at depth `D`
  on `stale d`. It applies `narrow d` to each successful result and preserves rejection.
  For `d ≤ V`, `usesBits_values` gives a code of `compactBits V K V S` bits.
  For `3 ≤ K`, `2 ≤ d ≤ V ≤ a` and `2 * U ≤ S`, `tightBits_between` gives a code of
  `66 * T` bits and the lower bound `T`.

Two rounds of writes give a lower bound for the cost of value names.
Each key has `p` positions, with one session per position.
Each session writes two different values, one per round.
With `2 * p ≤ d`, a read in that session distinguishes the two rounds.

`ValueCount.needsBits_rounds` applies `ValueCount.count_rounds` to the codes after each round.
Assume `K * p = 2 * q ≤ B`, `0 < B`, `2 * p ≤ d`, `K * p ≤ S` and `p * (B ^ 4 + 1) ≤ V`.
Then each code of `b` bits for a correct checker satisfies `B ^ q ≤ 2 ^ b`.

Let `N = K * d * Nat.clog 2 (V + 1)` be the cost of the names in the window.
For `3 ≤ K`, `2 ≤ d ≤ V` and `2 * U ≤ S`, the following bounds hold.

- `names_le_bits` gives `N ≤ 100 * b` for each code of `b` bits for a correct checker.
  `usesBits_valueTags` gives a code of `421 * T + N` bits for `windowChecker d`.
- `needsBits_values` gives the lower bound `L = valueBits d K V S = max T ((N + 99) / 100)`.
  `tightBits_values` gives this lower bound and a code of `521 * L` bits.
  The factor is independent of all four limits. The additive term is zero.
- For fixed `d ≥ 2`, `tightBits_values_fixed` gives `TightBits` with the same constants.
  `ValueLimits d` contains the triples `K`, `V`, `S` with `3 ≤ K`, `d ≤ V` and `2 * U ≤ S`.

The formula `valueRate d K V S` adds the tag cost `K * min V (K * d) * S` and the name cost `N`.
For `3 ≤ K`, `2 ≤ d` and `2 * U ≤ S`, the next three statements apply even when `V < d`.

- `valueTags_scale` gives `3 * T ≤ K * min V (K * d) * S ≤ 100 * T`.
- `valueBits_scale` gives `valueBits d K V S ≤ valueRate d K V S ≤ 200 * valueBits d K V S`.
- `valueBits_eq_tags` gives `valueBits d K V S = T` if `V ≤ K * d` or
  `Nat.clog 2 (V + 1) ≤ K * S`.

**Subsets and all source versions.** For `V = d`, each key has at most `d` versions.
All its versions fit in the window. `usesBits_compact` gives a code of `compactBits d K d S` bits.

- `needsBits_subsets` gives `L = d * (K / 2) * (S - d)` when `2 ≤ d ≤ V` and
  `(K / 2) * d ≤ S`. For `2 ≤ K` and `2 * d ≤ S`, `subset_scale` gives
  `2 * L ≤ K * d * S ≤ 6 * L`.
- `needsBits_tags` gives `L = tagBits d K S = a * m * (S - W)` when
  `2 ≤ d`, `3 ≤ K`, `a ≤ V` and `W ≤ S`. Here `m = K / 3`, `a = m * (d - 1)` and
  `W = tagWriters d K = a + a * m`. For `2 ≤ d`, `3 ≤ K` and `2 * W ≤ S`,
  `tagBits_scale` gives `9 * L ≤ K ^ 2 * d * S ≤ 100 * L`.

On the ranges of `tightBits_keys` and `tightBits_tags`, the bit counts grow as
`K * d * S` and `K ^ 2 * d * S`, respectively. The checker and its admissible set depend on `d`.

- `tightBits_keys_fixed` fixes `d` and varies `K` and `S` in the range of `tightBits_keys`.
- `tightBits_tags_window` sets `V = m * d`. Both value conditions of `tightBits_tags` then
  hold for `2 ≤ d`, `3 ≤ K` and `2 * W ≤ S`. On this range, `tightBits_tags_fixed` fixes
  `d` and varies `K` and `S`.

Fix `3 ≤ K`, `2 ≤ d` and `2 * W ≤ S`. For `a ≤ V` and `Nat.clog 2 (V + 1) ≤ K * S`,
`valueBits_eq_tagBits` gives `valueBits d K V S = tagBits d K S`.
For each `b`, `exists_needsBits_values` gives some `V ≥ d` for which every correct checker
needs at least `b` bits. Thus the cost can grow without bound with `V` alone.

For `3 ≤ K` and `2 ≤ d ≤ V`, `tightBits_values` needs no upper limit on `V`.
It requires `2 * U ≤ S`. The library gives no uniform comparison for arbitrary session
limits in this range, or for the full range `V < d`.

**One CC checker for all window sizes.** `Optimal.CC.Window.retainingChecker` keeps all
versions until rejection. It monitors CC on `writerFirst` (`monitors_retaining`).
Both `TightBits` families below vary `K`, `d` and `S` with this one checker.
They count states on the same bounded inputs as the corresponding window comparisons.
They compare with each checker correct on all of `writerFirst`.

| Theorem | Range | Lower bound | Upper bound |
|---|---|---|---|
| `tightBits_triples` | `tightBits_keys`, with `V = d` | Subset bound `L` | `33 * L + 1` |
| `tightBits_tag_triples` | `tightBits_tags_window`, `V = m * d` | Tag bound `L` | `230 * L + 1` |

By `run_retaining`, the reached states agree with those of `windowChecker d` in the first
family and `windowChecker V` in the second. In the second family, the checker can keep
versions older than the last `d` versions of a key.

#### SI and SER

The SER proof uses the code of the SI front checker.
After each arrival, `Optimal.SER.Window.expand` inserts a transaction in the same session.
It repeats the external reads of keys that the arrival does not write.
The expansion preserves `SI.Within d K V S` (`Optimal.SER.Window.within_expand`).
On `updateStale d`, the expanded history satisfies SI exactly when the original history
satisfies SER (`Optimal.SER.Window.sat_expand_iff`).

On each `SI.Within d K V S`, the SER window checker reaches at most as many states as
the SI front checker (`Optimal.SER.Window.ncard_le_front`).
Each `UsesBits` bound for the SI front checker there also holds for the SER checker
(`Optimal.SER.Window.usesBits_of_front`). This transfer applies only to upper bounds
for the front checker.

The definitions in this subsection belong to `SI.Front` unless a namespace is given.
The unqualified theorem names below apply in both `SI.Front` and `Optimal.SER.Window`.

**Upper bounds.** The SI code shares a table of ranks across sessions.
For an accepted SER input in `SI.Within d K V S`, the ranks come from the expanded input.
With this table, one session code determines which rows reach that session
(`Optimal.SER.Window.session_code`).

The shared tables take `tableBits d K V` bits in the first code.
Each session takes `sessionBits d K = K + Nat.clog 2 (K * (K * (d - 1)) + 1)` bits.
In the second code, the writer and reader columns take `2 * d + 1` bits per ordered
pair of keys.

| Theorem | Condition | Bits for the reached states |
|---|---|---|
| `usesBits_count` | All limits | `tableBits d K V + S * sessionBits d K` |
| `usesBits_full` | `V ≤ d` | `fullBits d K V S` |
| `usesBits_values` | All limits | `fullBits V K V S` |

Here `fullBits d K V S` is
`K * d * Nat.clog 2 (V + 1) + K * K * (2 * d + 1) + S * sessionBits d K + 1`.

**Lower bounds.** Let `R = (S - 1) * sessionRate d K`, where
`sessionRate d K = max K (Nat.log 2 (K * (d - 1) + 1))`.
For positive `d` and `K`, `SI.Front.sessionRate_bounds` gives
`max K (Nat.log 2 d) ≤ sessionRate d K ≤ K + Nat.log 2 d`.

| Theorem | Conditions | Lower bound in bits |
|---|---|---|
| `needsBits_count` | `2 ≤ d ≤ V`, `K ≤ S` | `R` |
| `needsBits_paths` | `d ≤ V`, `K ≤ S` | `(d - 1) * (K / 2) ^ 2` |
| `needsBits_joint` | `2 ≤ d ≤ V`, `K ≤ S` | `jointBits d K S` |
| `needsBits_values` | `2 ≤ d`, `2 ≤ V`, `K ≤ S` | `jointBits (min d V) K S` |
| `needsBits_min` | `2 ≤ d`, `2 ≤ V` | `jointBits (min d V) (min K S) S` |

`jointBits d K S` is the maximum of `R`, the path bound and the bound
`K * Nat.log 2 (Nat.factorial d)` from orders of versions.
The session and path bounds hold for each level from CC to SER
(`SI.Front.needsBits_count` and `Optimal.SER.Window.needsBits_paths_of_le`).
They require correctness on all of `updateStale d`.

**Comparisons with the session bound.** Fix `2 ≤ d ≤ V` and vary `K ≤ S`.
Let `countExtra d K V = tableBits d K V + sessionBits d K`.

- `tightBits_count` fixes an upper limit `M` on `K`. It gives `3 * R + countExtra d M V`
  bits with no upper limit on `S`.
- `tightBits_count_large` gives `4 * R` bits when `countExtra d K V ≤ R`.
  The additive term is zero. Both `K` and `S` can grow without a fixed upper bound.

**Joint comparisons.** Each family fixes `d` and `V` with `2 ≤ d` and `2 ≤ V`.
Both `K` and `S` can grow without a fixed upper bound. Each additive term is zero.

- `tightBits_joint` takes `V = d` and `K ≤ S`. The lower bound is `jointBits d K S`.
  The factor is 61 for every `d`.
- `tightBits_ratio` fixes `M ≥ 1` with `V - 1 ≤ M * (d - 1)` and takes `K ≤ S`.
  The lower bound is `jointBits (min d V) K S`. The factor is `valueFactor M * 61`,
  where `valueFactor M = M * (Nat.clog 2 M + 1)`.
- `tightBits_proportional` uses the same value condition and fixes `C ≥ 1` with `K ≤ C * S`.
  The lower bound is `jointBits (min d V) (min K S) S`.
  The factor is `C ^ 2 * (valueFactor M * 61)`.

For SER, the library gives no uniform comparison when `K` can exceed every fixed
multiple of `S`. The joint comparisons require a fixed upper bound on the ratio
of `V - 1` to `d - 1`. For `2 ≤ d ≤ V` and `K ≤ S`, `tightBits_count_large` permits
any such ratio if `countExtra d K V ≤ R`. There is no general SER comparison for
unbounded ratios of `V - 1` to `d - 1` when `R < countExtra d K V`.

**Limits on product bounds.** Let `B = K * ((S - 1) * Nat.log 2 d)` and assume
`countExtra d K V < S - 1`. Both results concern the bits on `SI.Within d K V S` for
checkers correct on all of `updateStale d` at the specified level.

- `not_needsBits_product` excludes `B` as a lower bound when `sessionBits d K < K * Nat.log 2 d`.
- `not_needsBits_scaled` excludes even `B / c` when `1 ≤ c`, `8 * c ≤ K` and
  `8 * c ≤ Nat.log 2 d`.

#### SI with few sessions

Unqualified names in this subsection belong to `SI.Front`.
The lower bounds apply to all checkers correct for SI on all of `updateStale d`.
The upper bounds apply to the front checker on `SI.Within d K V S`.

**Schedules.** A `Schedule` has one transaction per session per round.
The schedules vary the order of writes, the times of reads or the paths within blocks of keys.
Each block uses the same sessions. For `2 ≤ d ≤ V` and `1 ≤ S ≤ K`, the schedules and
the orders of versions give four lower bounds.

| Theorem | Source of the bound | Bits in `fewBits d K S` |
|---|---|---|
| `Optimal.LowerBound.needsBits_windows` | Version orders | `K * Nat.log 2 (Nat.factorial d)` |
| `needsBits_times` | Writes in one session | `(d - 1) * (K / 2) * Nat.log 2 (K / 2 + 1)` |
| `needsBits_blocks` | Paths in blocks | `(K / S) * (d - 1) * (S / 2) ^ 2` |
| `needsBits_groups` | Reader groups | `S * (K / 2) * Nat.log 2 (K / (2 * S) + 1)` |

`needsBits_few` gives their maximum, `fewBits d K S`. Let `D = min d V`.
For `2 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`, `needsBits_few_min` gives the lower bound `fewBits D K S`.

**Chains of writers.** Let `0 < L` and `K * d ≤ S * L`.
For inputs with `Optimal.NamesBelow S K V`, `exists_placed` assigns the writers of window cells
to at most `2 * S` chains. Each chain has at most `L` positions.

`ChainCode` records the window values and chain positions.
For each session and reader group, it records one cut per source chain.
A set of positions encodes the cuts for each pair of chains.
On `SI.Within d K V S`, `usesBits_chains` gives a code of `chainBits d K V S L` bits.

- For `2 ≤ d` and `1 ≤ S ≤ K`, `usesBits_few` gives a code of
  `K * d * Nat.clog 2 (V + 1) + 1807 * fewBits d K S` bits for every `V`.
- If also `2 ≤ V`, `usesBits_few_min` gives a code of
  `K * D * Nat.clog 2 (V + 1) + 1807 * fewBits D K S` bits.

**A limit on the cost of one value.** Fix `d ≥ 2` and `M`.
`FewLimits d M` requires `1 ≤ S ≤ K`, `2 ≤ V` and
`Nat.clog 2 (V + 1) ≤ M * (Nat.clog 2 (D + 1) + Nat.clog 2 (K + 1) + S)`.
On all triples in `FewLimits d M`, `tightBits_few` gives the lower bound `fewBits D K S`,
the factor `1807 + 69 * M` and no additive term.
For `M ≥ 1`, the condition on the cost holds for every `2 ≤ V ≤ d`.

#### SI value names at depth three or more

For `3 ≤ d ≤ V` and `1 ≤ S`, the cost of the value names grows as `K * d * log V`.
The proof uses one session to write rows of values before and after a common row.
Two reads in an unused session test the order of a value and the value in the common row.
`SI.Front.two_codes` bounds the number of tables from two successive codes.
`SI.Front.values_card` applies this count to the states of each correct SI checker.

Let `N = K * d * Nat.clog 2 (V + 1)`. In `SI.Front.usesBits_code`, the term for values
is `N` bits. For each code of `b` bits for a correct checker,
`SI.Front.window_le_bits` gives `N ≤ 353 * b`. Thus `SI.Front.needsBits_letters`
gives the lower bound `SI.Front.letterBits d K V = (N + 352) / 353` bits.
This lower bound does not require `S ≤ K`.

For `3 ≤ d`, `1 ≤ S ≤ K` and every `V ≥ 2`, let `D = min d V`.
`SI.Front.rangeBits d K V S` is the maximum of `SI.Front.letterBits D K V`
and `SI.Front.fewBits D K S`. With this lower bound, `SI.Front.tightBits_range`
gives the front checker a factor of 2160 and no additive term.
The factor is independent of all four limits. Neither the ratio of `K` to `S`
nor the ratio of `V - 1` to `d - 1` needs an upper bound here.

For `K < S` and `V ≥ 2`, `SI.Front.tightBits_ratio` applies if `V - 1 ≤ M * (d - 1)`
for fixed `M ≥ 1`. For `d ≤ V`, `SI.Front.tightBits_count_large` permits any value ratio
if `SI.Front.countExtra d K V ≤ R`. The library gives no uniform comparison for
all `K < S` and all `V ≥ 2` together.

#### SI at depth two

`SI.Front.Pair.pairChecker` keeps the lags of the front checker.
For a window with one value it keeps only the length.
For two values it keeps a bit position where they differ and the bit of the newer value.
This tag determines the lag of each admissible read.
On `updateStale 2`, `Pair.run` gives the result of `Pair.pack` on each successful front run.
Both checkers reject the same inputs there.

For `1 ≤ S` and `2 ≤ V`, the cost of the values grows as `K * log log V`.
Let `T = K * 2 * Nat.clog 2 (Nat.clog 2 V + 3)`.
`Pair.needsBits_tags` gives the lower bound
`Pair.tagBits K V = (T + 72) / 73` bits on `SI.Within 2 K V S`.
It applies to each checker correct for SI on all of `updateStale 2`.

- For all limits, `Pair.usesBits` gives a code of
  `Pair.pairBits K V S = T + (S + 3 * K) * K + 1` bits.
  By `Pair.not_needsBits`, no larger lower bound holds for all SI checkers correct on
  `updateStale 2`.
- For `1 ≤ S ≤ K`, `Pair.usesBits_few` gives a code of `T + 1807 * SI.Front.fewBits 2 K S` bits.

`Pair.lowerBits K V S` is the larger of `Pair.tagBits K V` and a bound that depends on `S`.
That bound is `SI.Front.fewBits 2 K S` for `S ≤ K` and `SI.Front.jointBits 2 K S` for `K < S`.
For `1 ≤ K`, `1 ≤ S` and `2 ≤ V`, `Pair.tightBits_pair` gives this combined lower bound
and a code of `1880 * Pair.lowerBits K V S` bits for `Pair.pairChecker`.
The additive term is zero.

The front checker keeps the value names. At depth two, the term for values in
`SI.Front.usesBits_code` is `K * 2 * Nat.clog 2 (V + 1)` bits.
The joint and session comparisons still apply to the front checker.
So does `SI.Front.tightBits_few` on `SI.Front.FewLimits 2 M`.
The library gives no uniform comparison for the front checker over all positive `K` and
`S` and all `V ≥ 2` at this depth.

#### Bounds with fixed limits

For `Optimal.CC.Window.windowChecker`, `SI.Front.checker` and `Optimal.SER.Window.checker`,
`tightBits` varies `S` and fixes `d`, `K` and `V` with `1 ≤ K` and `d ≤ V`.
The lower bound `(S - 1) * Nat.log 2 d` is zero for `S ≤ 1` or `d ≤ 1`.
The factor is `K * d * (K + 1)` for CC and `2 * K` for SI and SER.
Each checker uses its own additive term `extraBits d K V`.

The next three results for the SI front checker and the SER window checker vary `S` and `K`.
They fix `d`, `V` and an upper limit `M` on `K`. Each checker uses its own additive term
`extraBits d M V`.

- `tightBits_keys` permits unbounded `S` when `K ≤ S`, `d ≤ 3` and `d ≤ V`.
  The factor is two and the lower bound is `K * ((S - 1) * Nat.log 2 d)` bits.
- `tightBits_rounds` gives the same bounds when `d ≤ V` and
  `(K - 1) * (S - 1) ≤ K * (d / 2)`. This condition bounds `S` for `2 ≤ K`.
- `tightBits_subsets` permits unbounded `S` when `K ≤ S`, `2 ≤ d` and `2 ≤ V`.
  The factor is `Nat.clog 2 d` and the lower bound is `K * (S - 1)` bits.

## How to add a proof

1. State the claim with the framework vocabulary. If the claim is open, add it to
   `Targets.lean` as a definition of type `Prop`.
2. Add a module for the proof. Add a public import to `IsolationMonitoring.lean` and an
   `import all` line to `IsolationMonitoringTest/Audit.lean`.
3. Test the definitions on small histories with `decide` or with `#guard` in the test library.
4. Run `lake build` and `lake test`. The axiom audit must pass.

The axiom audit examines each declaration, public or private, of each library module that
`IsolationMonitoringTest/Audit.lean` imports, directly or through other modules. It fails in each
of these cases:

- An imported library module lacks a full import (`import all`, direct or indirect).
- A declaration uses an axiom that is not `propext`, `Classical.choice`, or `Quot.sound`.
- The number of declarations is below the lower limit.

The audit cannot examine a module outside its imports. Thus do step 2 for each new module.

## Scope of the model

- All transactions are committed. A serial schedule starts from an empty store.
  An input can supply initial values with explicit writes.
- A transaction can overwrite an intermediate value. A prefix can have unresolved reads.
- The cost model charges the operations that an algorithm specifies. Query counts alone
  give no bound on the time for local computations.
- The size bounds for `staleChecker` count stored identifiers, with repetitions, and list entries.
  Identifiers and values can need more bits as the input grows.
- The vector time counts apply to a table that keeps all rows current after each arrival.
  Each change to an old entry counts once at that arrival. Other representations of
  reachability can use different operations.

## License

The license is the MIT License. See the file `LICENSE`.
