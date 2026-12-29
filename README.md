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
| `Monitoring/Staleness/` | A checker for bounded arrival staleness and its state size |
| `Monitoring/VectorTime/` | Explicit vector times and changes to old entries |
| `Monitoring/Optimal/` | Admissible inputs, exactness, bit bounds and space lower bounds |
| `Monitoring/Optimal/CC/` | CC checkers for one key, many keys and a window of versions |
| `Monitoring/Optimal/SI/` | One key for SI and SER, many keys and a window of versions for SI |
| `Monitoring/Optimal/SER/` | SER checkers for many keys and a window of versions |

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
| Bit bound for a code of the states reached on a specified set | `OnlineChecker.UsesBits` |
| Each checker correct for `I` on `A` needs at least `b` bits on `P` | `OnlineChecker.NeedsBits` |
| Lower bound `L n` and code of `c * L n + c'` bits on each `P n` | `OnlineChecker.TightBits` |
| Sum of the numbers of distinct keys that each arrival writes | `Optimal.numVersions` |
| Session indices below `S`, keys below `K` and values below `V` | `Optimal.NamesBelow S K V` |
| `NamesBelow n n n` and at most `n` versions | `Optimal.Bounded n` |
| `updateStale d` and `NamesBelow S K V` | `SI.Within d K V S` |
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

- With `Exact`, two inputs in `P` reach different states only if some continuation distinguishes
  them. Both extended inputs must belong to `A`, and exactly one history must satisfy `I`.
  On any subset of `P`, compare the correct checkers that reach finitely many states there.
  A correct exact checker in this group reaches the fewest states
  (`OnlineChecker.Exact.isLeast_ncard`).
- `ExactRel` requires this implication only for pairs with the same admissible continuations
  (`SameFutures`). The state comparison then applies within each such class.
- With `TightBits`, the checker has a code of `c * L n + c'` bits for its states on each `P n`.
  Each checker correct for `I` on `A` needs at least `L n` bits there. The factor `c` and the
  additive term `c'` are constant across the family.

The rows for many keys permit any number of keys. A window limits arrival staleness to `d`.
Theorem names belong to the namespace of the checker. Input sets belong to `Admissible`.
Look for the modules under `Monitoring/Optimal/` in the directory for the level.
For SER with one key, use the `SI/` directory.
The suffix `*` selects all modules with the given prefix. For `Checker`, see also `Model`,
`Correct` and `Exact`. For SER with many keys, `Bits` and `Tight` give the bit bounds.

| Level, inputs | Checker | Modules | Set for `monitors` | Exactness | Bit bounds |
|---|---|---|---|---|---|
|CC, one key|`Optimal.CC.OneKey.checker`|`Checker`|`noLateWriter`|`exact_noLateWriter`|`usesBits`|
|CC, many|`Optimal.CC.ManyKeys.checker`|`Many*`|`noLateWriter`|`exact_noLateWriter`|`tightBits`|
|CC, window|`Optimal.CC.Window.windowChecker`|`Window*`|`stale d`|`not_exact`|`tightBits_window`|
|SI, one key|`Optimal.SI.OneKey.checker`|`Chain*`|`noLateWriter`|`exact_si`|`usesBits`|
|SI, many|`Optimal.SI.Many.siChecker`|`Many*`|`resolvedUpdate`|`exact_resolvedUpdate`|`tightBits`|
|SI, window|`SI.Front.checker`|`Front*`|`updateStale d`|`exactRel`|`tightBits`|
|SER, one key|`Optimal.SI.OneKey.checker`|`Chain*`|`noLateWriter`|`exact_ser`|`usesBits`|
|SER, many|`Optimal.SER.serChecker`|`Checker`|`resolvedUpdate`|`exact_resolvedUpdate`|`tightBits`|
|SER, window|`Optimal.SER.Window.checker`|`Window*`|`updateStale d`|`exactRel`|`tightBits`|

SI and SER agree on every one-key history (`History.sat_si_iff_ser_oneKey`).
The same checker has proofs `monitors_si` and `monitors_ser`. For the SI window,
`monitors_updateStale` states `monitors` with the name `Admissible.updateStale`.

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
- `ExactRel` gives no comparison between inputs with different admissible continuations.
  For the SI and SER windows, each input in `Q` must belong to `updateStale d` and admit
  the same continuations as one fixed input. If a correct checker reaches finitely many
  states on `Q`, the window checker reaches the fewest (`ncard_le_sameFutures` for SI,
  `ncard_le` and `isLeast_ncard` for SER). These results give no general minimum on all
  of `SI.Within d K V S`.
- The `exactRel` theorems for the SI and SER windows use natural number keys and values.
  In `Optimal.SER.Window.exactRel`, a separating continuation can use a value larger than
  every value in the two inputs. The library gives no relative exactness result for the
  SER window with a bounded set of values.
- For SI, `exactRel_of_infinite` permits any key type and any infinite value type.
  Both types must have decidable equality.
- With two keys, two values and `d = 2`, the SI window checker fails `ExactRel`
  (`not_exactRel_fin_two`).
- For natural number keys and values, a correct exact SI checker on all of `updateStale d`
  exists exactly when `d ≤ 1` (`SI.Front.exists_exact_iff`).
- A code of `b` bits permits at most `2 ^ b` states on the given inputs.
  The bounds do not specify the memory layout of an implementation.

### Window sizes and name limits

The CC bounds count states on inputs in `stale d` with `Optimal.NamesBelow S K V`.
The SI and SER bounds count states on `SI.Within d K V S`. The limits on sessions `S`,
keys `K` and values `V` apply only to the inputs used to count states.
Each lower bound requires correctness on the full admissible set.

- For CC, `not_exact` excludes exactness for every correct checker when `2 ≤ d`, `1 ≤ K`,
  `2 ≤ V` and `1 ≤ S`. At `d = 2`, the CC window checker also fails `ExactRel` on all of
  `stale 2` (`not_exactRel_two`).
- For CC, `needsBits_subsets` gives a lower bound of `d * (K / 2) * (S - d)` bits when
  `2 ≤ d`, `d ≤ V` and `(K / 2) * d ≤ S`.
- For `2 ≤ K`, `2 ≤ d`, `V = d`, `2 * d ≤ S` and `(K / 2) * d ≤ S`, `tightBits_window` gives
  tight CC bounds in `S` and `d` together. The factor depends only on `K` and the additive
  term is one bit. `tightBits_window_fixed` fixes `d` on the same range.
- For all three windows, `tightBits` varies `S` and fixes `d`, `K` and `V` with `1 ≤ K` and
  `d ≤ V`. The lower bound `(S - 1) * Nat.log 2 d` is zero for `S ≤ 1` or `d ≤ 1`.
  For SI and SER, the factor is `2 * K` and the additive term is `extraBits d K V`.

The next three results for SI and SER vary `S` and `K`. They fix `d`, `V` and an upper
limit `M` on `K`. Each checker uses its own additive term `extraBits d M V`.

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
