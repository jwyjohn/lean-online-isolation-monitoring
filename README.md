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
  The tests use `decide` for staleness predicates. They use `decide +kernel` to evaluate
  checker runs and equalities of states with finite-set fields on closed inputs.

## Layout

The library is in `IsolationMonitoring/`. The root `IsolationMonitoring.lean` imports each module.

| Directory | Contents |
|---|---|
| `Foundations/` | Relations, orders, restricted transitive closure, graph changes and counting |
| `Foundations/Cover.lean` | A small set that meets each large subset of a finite set |
| `Foundations/Projection.lean` | A bound on the number of tables from two successive codes |
| `Foundations/FinsetSort.lean` | Insertion sort of lists and finite sets by structural recursion |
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
| `Monitoring/Staleness/Serial.lean` | Serial execution at depth one and `SI.Front.unitChecker` |
| `Monitoring/VectorTime/` | Explicit vector times and changes to old entries |
| `Monitoring/Optimal/` | Admissible inputs, exactness, bit bounds and space lower bounds |
| `Monitoring/Optimal/CC/` | CC checkers for one key, many keys and a window of versions |
| `Monitoring/Optimal/SI/` | One key for SI and SER, many keys and a window of versions for SI |
| `Monitoring/Optimal/SER/` | SER checkers for many keys and a window of versions |
| `Monitoring/Optimal/Blind/` | Blind overwrites: examples, bounds and checkers for SI and SER |

These modules under `Monitoring/Optimal/` give the window bounds.
The suffix `*` selects all modules with the given prefix.

| Modules | Contents |
|---|---|
| `Basic`, `SI/FrontClass`, `SER/WindowClass` | Lower bounds from one `SameFutures` class |
| `Versions` | The value limit bounds the number of versions per key in a differentiated history |
| `Comparison` | `WithinFactor`; a code from labels of inputs and a correct checker's code |
| `StaleDisjoint` | No continuation in `stale d` separates inputs with disjoint windows |
| `Canonical` | A checker that is not executable; its states are classes of inputs |
| `NoBlindOverwrite` | `Admissible.updateStale` and its conditions at depths zero and one |
| `Bridge` | Read and update probes, written values and equal admissible continuations |
| `LowerBound` | `SI.Within`, `SI.Front.RangeLimits`, zero bits for `d ≤ 1` and lower bounds |
| `CC/WindowCompact`, `CC/WindowKeys` | A code for `V ≤ d` and joint bounds for `V = d` |
| `CC/WindowTags`, `CC/WindowTagBits` | CC bounds from choices of source, target key and reader |
| `CC/WindowValue*` | A code for all limits and CC comparisons from tags and names for `d ≤ V` |
| `CC/WindowFewChains`, `CC/WindowFewCode` | A code with chains of writers for CC |
| `CC/WindowFewProbes`, `CC/WindowFewBounds` | CC bounds from orders, write times and blocks |
| `CC/WindowFewBlind`, `CC/WindowFewLetters`, `CC/WindowFewNames` | Cost of value names for CC |
| `CC/WindowFewDiagonal`, `CC/WindowFewWrites` | Choices of keys that one transaction writes |
| `CC/WindowFewLive*` | A code with chains of live writers and bounds for large value limits |
| `CC/WindowFewCuts`, `CC/WindowFewSparse*` | A code with a separate layout for each key |
| `CC/WindowFewRange` | CC bounds for bounded session limits and all `V ≥ d` |
| `CC/WindowAllCuts`, `CC/WindowAllRanks`, `CC/WindowAllPaths` | One writer order for all keys |
| `CC/WindowAllCode`, `CC/WindowAllEstimate` | A CC code with this order and its bit cost |
| `CC/WindowAllSend`, `CC/WindowAllChoices`, `CC/WindowAllReaders` | Readers select signals |
| `CC/WindowAllRounds`, `CC/WindowAllRoundBits` | Several rounds of such choices in saved rows |
| `CC/WindowAllSignal`, `CC/WindowAllBands`, `CC/WindowAllBandBits` | Shared signal keys |
| `CC/WindowAllTargets`, `CC/WindowAllTargetRows`, `CC/WindowAllTargetBits` | Readers per target |
| `CC/WindowAllOne`, `CC/WindowAllOneCode` | A CC code for one key |
| `CC/WindowAllLower`, `CC/WindowAllGrowth` | One CC lower bound for all limits and a sum of costs |
| `CC/WindowAllCompare`, `CC/WindowAllExtras` | Codes compared with this lower bound |
| `CC/WindowAllOptimal` | One factor for the CC window checker on a union of ranges |
| `CC/WindowAllGroups`, `CC/WindowAllGroupBits`, `CC/WindowAllGroupCost` | Groups of writers |
| `CC/WindowAllPartialTags` | A part of the tags for each source key |
| `CC/WindowAllLayers`, `CC/WindowAllLayerRows`, `CC/WindowAllLayerBits` | Order on one key |
| `CC/WindowAllSpans`, `CC/WindowAllWeights`, `CC/WindowAllLengths` | Edge lengths on one key |
| `CC/WindowAllLayerBounds`, `CC/WindowAllExtended` | One factor on a larger union |
| `CC/WindowProject*` | The CC checker that projects the state after each successful step |
| `CC/WindowFutures`, `CC/WindowCover` | Counterexamples to `ExactRel` for CC at depth two |
| `CC/WindowOrigins`, `CC/WindowShield*` | The CC checker that removes covered key tags |
| `CC/WindowObserve`, `CC/WindowShieldIsolated` | Visible marks and `ExactRel` for isolated keys |
| `CC/WindowShieldLimit`, `CC/WindowShieldComposition` | Limits of the restrictions at depth two |
| `CC/WindowExact*` | CC query checker with exactness, bit bounds and checker comparisons |
| `CC/WindowComparison` | `WithinFactor` for the CC query checker and window checker |
| `SI/FrontComparison`, `SER/WindowComparison` | `WithinFactor` for the SI and SER checkers |
| `SI/FrontCount*` | SI codes and bounds in the session, key, window and value limits |
| `SI/FrontRange*` | SI schedules, chains of writers and bounds for value names |
| `SI/FrontRangeCover`, `SI/FrontRangeProjection` | Imports for covers and table projections |
| `SI/FrontRangePair*` | SI checker with bit tests and bounds at depth two |
| `SI/FrontRangeBand*`, `SI/FrontRangeSession` | Groups of ranks and two records per session |
| `SI/FrontRangeTight`, `SI/FrontRangeOptimal` | SI bounds at depth two or more |
| `SI/FrontRangeGrowth`, `SI/FrontRangeGap` | Path and name costs and a limit of the front checker |
| `SI/FrontRangeSmall`, `SI/FrontRangeSmallFutures` | Imports for depths zero and one |
| `SI/FrontRangeSmallCount`, `SI/FrontRangeAll` | SI counts for `d ≤ 1` and bounds at each depth |
| `SER/WindowCount*` | Expansion of inputs, comparison with SI and joint bounds for SER |
| `SER/WindowRangeCode`, `SER/WindowRangeFew` | Codes and bounds for SER with few sessions |
| `SER/WindowRangeSchedule`, `SER/WindowRangeOrders` | SER tests of paths in schedules |
| `SER/WindowRangeGroups` | SER lower bound from the times of reads |
| `SER/WindowRangeLag`, `SER/WindowRangeLetters`, `SER/WindowRangeValues` | Cost of value names |
| `SER/WindowRangePair*` | SER checker with bit tests and bounds at depth two |
| `SER/WindowRangeTight`, `SER/WindowRangeOptimal` | SER bounds at depth two or more |
| `SER/WindowRangeGrowth`, `SER/WindowRangeGap` | Common bit bounds and the cost of value names |
| `SER/WindowRangeAll` | SER counts at depths zero and one and common bounds at every depth |
| `Blind/Example` | A blind overwrite and a comparison of CC, SI and SER states at depth two |
| `Blind/Values` | Lower bounds from RA through SER and failure of the update bound at depth two |
| `Blind/Joint` | Lower bounds from CC through SER on `Admissible.stale d` from joint writes |
| `Blind/Checker`, `Blind/Tables` | An SI and SER checker with five tables of versions |
| `Blind/Rank`, `Blind/Correct` | Correctness of this checker on all writer-first inputs |
| `Blind/Bits`, `Blind/Bounds` | Two codes for its states and lower bounds for SI and SER |
| `Blind/Order` | Two facts on SI commit orders that the lower bounds use |
| `Blind/Slots` | Inputs with one bit per gap between writers and a probe for all gaps |
| `Blind/Lag`, `Blind/LagBits` | An SI and SER checker with lags and a code linear in `V` |
| `Blind/Wide`, `Blind/Schedule` | SI and SER lower bounds that grow with the keys |
| `Blind/Narrow` | An SI and SER lower bound linear in `V` with three keys |
| `Blind/LagLower` | A lower bound for the states of the checker with lags |
| `Blind/ExactLimit` | Two inputs that show that the checker with lags is not exact |
| `Blind/Canonical` | Factor 362 at SI and SER for the checker of `Canonical` |
| `SI/ChainWindow`, `SI/ChainWindowCorrect` | The one-key SI and SER checker with a window |
| `SI/ChainWindowBits` | A code in bits for the states of this checker |
| `SI/ChainWindowTight` | A lower bound for the key type `Unit` and the comparison |

`IsolationMonitoringTest.lean` imports the executable checks and the axiom audit from
`IsolationMonitoringTest/`. The modules `OptimalCCWindowFew` and `OptimalBlind` test the
constructions for few sessions and blind overwrites. Module docstrings describe the main results.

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
| Sort of a list that the kernel can evaluate | `sortList`, `sortList_eq` |
| Sort of a finite set that the kernel can evaluate | `sortFinset`, `sortFinset_eq` |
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
| Code of `c * b + c'` bits if a correct checker has `b` bits | `OnlineChecker.WithinFactor` |
| `WithinFactor` from `TightBits` | `OnlineChecker.TightBits.withinFactor` |
| Larger `WithinFactor` factors | `OnlineChecker.WithinFactor.mono` |
| Selected `WithinFactor` subfamily | `OnlineChecker.WithinFactor.reindex` |
| `WithinFactor` with the least correct code size | `OnlineChecker.WithinFactor.exists_least` |
| Sum of the numbers of distinct keys that each arrival writes | `Optimal.numVersions` |
| Session indices below `S`, keys below `K` and values below `V` | `Optimal.NamesBelow S K V` |
| At most `V` versions per key with differentiation | `Optimal.NamesBelow.length_versions_le` |
| `NamesBelow n n n` and at most `n` versions | `Optimal.Bounded n` |
| `updateStale d` and `NamesBelow S K V` | `SI.Within d K V S` |
| Lower bound from a set in one `SameFutures` class | `OnlineChecker.ExactRel.needsBits` |
| Original CC window checker | `Optimal.CC.Window.windowChecker`, `Optimal.CC.Window.monitors` |
| CC checker that keeps all versions until rejection | `Optimal.CC.Window.retainingChecker` |
| Values, frontier membership and writer order | `Optimal.CC.Window.CompactCode` |
| Bits for CC when all versions fit in the window | `Optimal.CC.Window.compactBits` |
| CC code with `V` positions per key for `V ≤ d` | `Optimal.CC.Window.usesBits_compact_of_le` |
| CC code of `compactBits V K V S` bits for all limits | `Optimal.CC.Window.usesBits_values_all` |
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
| CC code with chains of writers | `Optimal.CC.Window.Few.usesBits_chains` |
| CC lower bound from write times | `Optimal.CC.Window.Few.needsBits_times` |
| CC lower bound from paths in blocks | `Optimal.CC.Window.Few.needsBits_blocks` |
| Maximum for version orders, write times and paths | `Optimal.CC.Window.Few.fewBits` |
| CC lower bound for `1 ≤ S ≤ K` and `d ≤ V` | `Optimal.CC.Window.Few.needsBits_few` |
| CC comparison for `1 ≤ S ≤ K` and `2 ≤ d = V` | `Optimal.CC.Window.Few.tightBits_few` |
| CC ratio: `d≥2`, `M≥1`, `1≤S≤K`, `d≤V≤M*d` | `Optimal.CC.Window.Few.tightBits_ratio` |
| Cost of value names divided by 134, rounded up | `Optimal.CC.Window.Few.nameBits` |
| CC lower bound for `2 ≤ d ≤ V` and `1 ≤ S` | `Optimal.CC.Window.Few.needsBits_names` |
| CC comparison with factor 402 for large value limits | `Optimal.CC.Window.Few.tightBits_names` |
| CC code with the live writers | `Optimal.CC.Window.Few.usesBits_live` |
| CC comparison with this code | `Optimal.CC.Window.Few.tightBits_live` |
| CC code with a layout for each key | `Optimal.CC.Window.Few.usesBits_sparse` |
| Test for two writes by one transaction | `Optimal.CC.Window.Few.diagonal_probe` |
| CC lower bound from choices of target keys | `Optimal.CC.Window.Few.needsBits_writes` |
| Bits for choices of writers of target values | `Optimal.CC.Window.Few.writeBits` |
| Maximum for few sessions, names and joint writes | `Optimal.CC.Window.Few.rangeBits` |
| CC lower bound for `1 ≤ S ≤ K` and `2 ≤ d ≤ V` | `Optimal.CC.Window.Few.needsBits_range` |
| CC code with factor `952 * S` | `Optimal.CC.Window.Few.usesBits_range` |
| CC comparison for bounded session limits | `Optimal.CC.Window.Few.tightBits_range` |
| Inputs in `stale d` with name limits | `Optimal.CC.Window.All.Within` |
| Equal window states at depths `d` and `min d V` | `Optimal.CC.Window.All.effective` |
| CC lower bound for `d, V ≥ 2` and `K, S ≥ 1` | `Optimal.CC.Window.All.needsBits_lower` |
| Sum of costs within factor 196 of this bound | `Optimal.CC.Window.All.growth_bounds` |
| Union of ranges of the limits | `Optimal.CC.Window.All.Covered` |
| CC comparison with factor 450000 on this union | `Optimal.CC.Window.All.monitors_tightBits` |
| Code and lower bound from the sum on this union | `Optimal.CC.Window.All.growth_spec` |
| CC comparison for `S ≤ 2 * K`, `V ≤ M * K * D` | `Optimal.CC.Window.All.tightBits_scale` |
| CC code with one writer order for all keys | `Optimal.CC.Window.All.usesBits_shared` |
| CC code for one key | `Optimal.CC.Window.All.usesBits_one` |
| CC code for one key with lengths of edges | `Optimal.CC.Window.All.usesBits_lengths` |
| CC lower bound from groups of writers | `Optimal.CC.Window.needsBits_groups` |
| CC lower bound from the order on one key | `Optimal.CC.Window.needsBits_layers` |
| CC lower bound from a part of the tags | `Optimal.CC.Window.All.needsBits_partialTags` |
| Extended CC lower bound | `Optimal.CC.Window.All.extendedLower` |
| CC lower bound with extended terms | `Optimal.CC.Window.All.needsBits_extended` |
| Larger union of ranges of the limits | `Optimal.CC.Window.All.Extended` |
| Index family for the larger union | `Optimal.CC.Window.All.ExtendedLimits` |
| CC comparison with factor 450000 on this union | `Optimal.CC.Window.All.monitors_extended` |
| One-key code on the extended range | `Optimal.CC.Window.All.usesBits_layers` |
| Partial-tag code on the extended range | `Optimal.CC.Window.All.usesBits_partialTags` |
| Extended sum of costs | `Optimal.CC.Window.All.extendedGrowth` |
| Bounds on the extended sum | `Optimal.CC.Window.All.extendedGrowth_bounds` |
| Code and lower bound from the extended sum | `Optimal.CC.Window.All.extendedGrowth_spec` |
| Sources whose key tags the projection keeps | `Optimal.CC.Window.Projection.retained` |
| Restriction of key tags to a set of sources | `Optimal.CC.Window.Projection.trim` |
| Projection of the CC window state | `Optimal.CC.Window.project` |
| CC checker that projects the state after each step | `Optimal.CC.Window.projectChecker` |
| Correctness of the projected CC checker | `Optimal.CC.Window.monitors_project` |
| Transfer of CC bit bounds to the projected checker | `Optimal.CC.Window.usesBits_project` |
| `ExactRel` at depths zero and one | `Optimal.CC.Window.exactRel_project_small` |
| Failure of `ExactRel` at depth two | `Optimal.CC.Window.not_exactRel_project_two` |
| Largest live set with room or a supplier for each member | `Optimal.CC.Window.Shield.origins` |
| Restriction to origins and removal of covered key tags | `Optimal.CC.Window.shield` |
| CC checker that applies both restrictions | `Optimal.CC.Window.shieldChecker` |
| Correctness of this CC checker | `Optimal.CC.Window.monitors_shield` |
| Transfer of CC bit bounds to this checker | `Optimal.CC.Window.usesBits_shield` |
| Equal ordered windows from equal admissible continuations | `Optimal.CC.Window.cells_of_futures` |
| Conflicts and key tags that continuations can test | `Optimal.CC.Window.visible_marks` |
| Location of a difference that no continuation detects | `Optimal.CC.Window.hidden_mark` |
| Isolation of keys with full windows at each successful prefix | `Optimal.CC.Window.IsolatedFull` |
| `ExactRel` on these inputs | `Optimal.CC.Window.exactRel_shield_isolated` |
| `ExactRel` with writes on at most one key | `Optimal.CC.Window.exactRel_shield_one_key` |
| `ExactRel` at depths zero and one | `Optimal.CC.Window.exactRel_shield_small` |
| Failure of `ExactRel` at depth two | `Optimal.CC.Window.not_exactRel_shield_two` |
| Same state equalities as a restriction of the window run | `Optimal.CC.Window.SamePartition` |
| No such checker for `shield 2 ∘ project 2` | `Optimal.CC.Window.not_shield_after_project` |
| No such checker for `project 2 ∘ shield 2` | `Optimal.CC.Window.not_project_after_shield` |
| CC window cells and tree of responses | `Optimal.CC.Window.Query.record` |
| Agreement on finite tests and indistinguishability | `Optimal.CC.Window.Query.tests_iff` |
| The same for equal ordered windows | `Optimal.CC.Window.Query.tests_iff_of_window` |
| Equal answers to requests for the same continuations | `Optimal.CC.Window.Query.agree` |
| Equal answers for equal ordered windows | `Optimal.CC.Window.Query.agree_of_window` |
| CC checker with window cells and a response tree | `Optimal.CC.Window.queryChecker` |
| Query state from the original CC window state | `Optimal.CC.Window.run_query` |
| Correctness of the query checker | `Optimal.CC.Window.monitors_query` |
| `ExactRel` on all of `Admissible.stale d` | `Optimal.CC.Window.exactRel_query` |
| Transfer of CC bit bounds to the query checker | `Optimal.CC.Window.usesBits_query` |
| Transfer of `TightBits` to the query checker | `Optimal.CC.Window.tightBits_query` |
| Ten `TightBits` comparisons for the query checker | `Optimal.CC.Window.Query.Bounds` |
| Proof of the comparisons under their conditions | `Optimal.CC.Window.query_bounds` |
| Correctness, `ExactRel` and the ten comparisons | `Optimal.CC.Window.query_guarantees` |
| Correctness, `ExactRel` and factor 135 | `Optimal.CC.Window.query_guarantees_withinFactor` |
| `WithinFactor` 450000 for the CC window checker | `Optimal.CC.Window.All.withinFactor_all` |
| The same on the larger union of ranges | `Optimal.CC.Window.All.withinFactor_extended` |
| `WithinFactor` 2160 for the SI checker at every depth | `SI.Front.withinFactor_all` |
| `WithinFactor` 2160 for the SER checker at every depth | `Optimal.SER.Window.withinFactor_all` |
| Code from input labels and a correct checker's code | `OnlineChecker.usesBits_add_of_labels` |
| Code from `ExactRel` and labels of continuations | `OnlineChecker.ExactRel.usesBits_add` |
| Equal lists of the last `d` versions of each key | `Optimal.CC.Window.SameWindow` |
| Same continuations from windows and version sets | `Optimal.CC.Window.sameFutures_stale_iff` |
| Equal query states for equal windows | `Optimal.CC.Window.run_query_eq_iff_of_window` |
| Cost of a label of the ordered windows | `Optimal.CC.Window.Query.windowBits` |
| Labels that determine the ordered windows | `Optimal.CC.Window.Query.window_labels` |
| Query code: window cost plus each correct CC code | `Optimal.CC.Window.usesBits_query_window` |
| Window cost at most 134 times each correct CC code | `Optimal.CC.Window.windowBits_le` |
| Query code with factor 135 and one special-case bit | `Optimal.CC.Window.usesBits_query_all` |
| CC checker that skips initial arrivals with all names zero | `Optimal.CC.Window.omitChecker` |
| Its correctness on all writer-first inputs | `Optimal.CC.Window.monitors_omit` |
| Its code of zero bits on `All.Within d 1 1 1` | `Optimal.CC.Window.usesBits_omit` |
| Exactly one bit for the query checker on that class | `Optimal.CC.Window.query_single_bit` |
| CC checker that can omit a first single write | `Optimal.CC.Window.nameChecker` |
| Its correctness on all writer-first inputs | `Optimal.CC.Window.monitors_name` |
| Its code of zero bits on single writes | `Optimal.CC.Window.usesBits_name` |
| Query codes on single writes need `Nat.clog 2 V` bits | `Optimal.CC.Window.single_write_le` |
| Query code within factor two at depth two | `Optimal.CC.Window.usesBits_query_two` |
| Limits outside `All.Covered` for each `K ≥ 51` | `Optimal.CC.Window.outside_two` |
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
| SI few-session bounds | `SI.Front.needsBits_few`, `SI.Front.usesBits_few` |
| Limits on sessions, keys, values and the cost of one value | `SI.Front.FewLimits` |
| SI bounds for the front checker on these limits | `SI.Front.tightBits_few` |
| Count for two successive codes of a table | `SI.Front.two_codes` |
| SI lower bound from value names | `SI.Front.letterBits`, `SI.Front.needsBits_letters` |
| Larger of the name bound and the bound for few sessions | `SI.Front.rangeBits` |
| SI bounds for `3 ≤ d`, `1 ≤ S ≤ K` and `2 ≤ V` | `SI.Front.tightBits_range` |
| SI checker with bit tests at depth two | `SI.Front.Pair.pairChecker` |
| Write and update in session 0 and lists of pairs | `SI.Front.Pair.duo`, `SI.Front.Pair.tails` |
| A small set that meets each large subset | `SI.Front.Pair.hit_all` |
| Relation to the front checker and correctness | `SI.Front.Pair.run`, `SI.Front.Pair.monitors` |
| Codes for tags and lags | `SI.Front.Pair.usesBits`, `SI.Front.Pair.usesBits_few` |
| Lower bound from the value tags at depth two | `SI.Front.Pair.tagBits` |
| Combined lower bound for SI and SER at depth two | `SI.Front.Pair.lowerBits` |
| SI bounds with bit tests on `SI.Front.RangeLimits` | `SI.Front.Pair.tightBits_pair` |
| Bits for the code with groups of ranks | `SI.Front.bandBits`, `SI.Front.usesBits_bands` |
| Lower bound for `3 ≤ d`, `1 ≤ K ≤ S` and `2 ≤ V` | `SI.Front.manyBits` |
| SI bounds with factor 536 in this range | `SI.Front.needsBits_many`, `SI.Front.usesBits_many` |
| Triples `(S, K, V)` with `1 ≤ S`, `1 ≤ K` and `2 ≤ V` | `SI.Front.RangeLimits` |
| Lower bound for SI and SER at depth three or more | `SI.Front.frontLower` |
| SI front bounds on these triples for `3 ≤ d` | `SI.Front.tightBits_all` |
| SI checker and common lower bound for `2 ≤ d` | `SI.Front.rangeChecker`, `SI.Front.lowerBits` |
| Correctness and SI bounds for `2 ≤ d` | `SI.Front.monitors_tightBits` |
| Path cost and cost of value names | `SI.Front.pathCost`, `SI.Front.nameCost` |
| Sum of the costs and bounds on the sum | `SI.Front.growth`, `SI.Front.growth_bounds` |
| SI bounds in terms of this sum for `2 ≤ d` | `SI.Front.growth_spec` |
| Lower bound on SI front code words at positive depth | `SI.Front.front_values_card` |
| SI front limit: `K≥1`, `S≥1`, all `V≥2` at depth two | `SI.Front.not_tightBits_two` |
| Admissible inputs at depth zero | `SI.Front.updateStale_zero_iff` |
| Admissible inputs at depth one | `SI.Front.updateStale_one_iff` |
| Probes for a read and an update | `SI.Front.readProbe`, `SI.Front.updateProbe` |
| Equal sets of versions from equal continuations at positive depth | `SI.Front.written_iff` |
| Equal admissible continuations at depth zero | `SI.Front.sameFutures_zero_iff` |
| Equal admissible continuations at depth one | `SI.Front.sameFutures_one_iff` |
| One state for all levels at `d ≤ 1` | `SI.Front.unitChecker`, `SI.Front.monitors_unit` |
| Correctness of this checker on `Admissible.stale 1` | `Staleness.trivial_monitors_stale_one` |
| Zero as the only bit lower bound at these depths | `SI.Front.needsBits_small_iff` |
| SI front state counts for `d ≤ 1` | `SI.Front.ncard_front_zero`, `SI.Front.ncard_front_one` |
| SI front limit: `K≥1`, `S≥1`, all `V≥2` at depth one | `SI.Front.not_tightBits_one` |
| SI checker at each depth | `SI.Front.allDepthChecker`, `SI.Front.monitors_tightBits_all` |
| Lower bound and formula at each depth | `SI.Front.allDepthLower`, `SI.Front.allDepthGrowth` |
| SI bounds in terms of the formula at each depth | `SI.Front.growth_spec_all` |
| Repeat selected reads in a new transaction after each arrival | `Optimal.SER.Window.expand` |
| On `updateStale d`, SI after expansion iff SER before it | `Optimal.SER.Window.sat_expand_iff` |
| SER state count at most the SI front count on `SI.Within` | `Optimal.SER.Window.ncard_le_front` |
| Transfer of SI front code bounds to SER on `SI.Within` | `Optimal.SER.Window.usesBits_of_front` |
| SER on every valid schedule | `Optimal.SER.Window.sat_schedule` |
| SER lower bound from write times | `Optimal.SER.Window.needsBits_times` |
| SER lower bound from paths in blocks | `Optimal.SER.Window.needsBits_blocks` |
| SER lower bound from reader groups | `Optimal.SER.Window.needsBits_groups` |
| Code with chains of writers for SER | `Optimal.SER.Window.usesBits_chains` |
| SER bounds on `SI.Front.FewLimits d M` | `Optimal.SER.Window.tightBits_few` |
| SER lower bound from value names | `Optimal.SER.Window.needsBits_letters` |
| SER bounds for `3 ≤ d`, `1 ≤ S ≤ K` and `2 ≤ V` | `Optimal.SER.Window.tightBits_range` |
| SER checker with bit tests at depth two | `Optimal.SER.Window.Pair.pairChecker` |
| Pair and extensions for SER | `Optimal.SER.Window.Pair.duo`, `Optimal.SER.Window.Pair.tails` |
| SI front state on the expansion at depth two | `Optimal.SER.Window.Pair.run_front` |
| State with bit tests from the SER window state | `Optimal.SER.Window.Pair.run` |
| Transfer of SI bit bounds for the bit tests to SER | `Optimal.SER.Window.Pair.usesBits_of_pair` |
| SER bounds with bit tests on `SI.Front.RangeLimits` | `Optimal.SER.Window.Pair.tightBits_pair` |
| Code with groups of ranks for SER | `Optimal.SER.Window.usesBits_bands` |
| SER code for `3 ≤ d`, `1 ≤ K ≤ S` and `2 ≤ V` | `Optimal.SER.Window.usesBits_many` |
| SER window bounds on `SI.Front.RangeLimits` for `3 ≤ d` | `Optimal.SER.Window.tightBits_all` |
| SER checker for `2 ≤ d` | `Optimal.SER.Window.rangeChecker` |
| Correctness and SER bounds for `2 ≤ d` | `Optimal.SER.Window.monitors_tightBits` |
| Common SI and SER bounds for `2 ≤ d` | `Optimal.SER.Window.growth_spec_si_ser` |
| SER limit: `K≥1`, `S≥1`, `V≥2`, depth two | `Optimal.SER.Window.not_tightBits_two` |
| Equal SI and SER state counts for `d ≤ 1` | `Optimal.SER.Window.ncard_eq_front_small` |
| SER window state count at depth one | `Optimal.SER.Window.ncard_window_one` |
| SER limit: `K≥1`, `S≥1`, `V≥2`, depth one | `Optimal.SER.Window.not_tightBits_one` |
| SER checker at each depth | `Optimal.SER.Window.allDepthChecker` |
| Correctness and SER bounds at each depth | `Optimal.SER.Window.monitors_tightBits_all` |
| Common SI and SER bounds at each depth | `Optimal.SER.Window.growth_spec_all_si_ser` |
| Blind overwrite at depth two | `Optimal.Blind.reverseOrder`, `Optimal.Blind.reverseOrder_spec` |
| Two inputs after a version expires | `Optimal.Blind.expired`, `Optimal.Blind.expired_spec` |
| One CC window state and two states for SI or SER | `Optimal.Blind.expired_states` |
| Test of a value after two blind writes at RA through SER | `Optimal.Blind.row_probe` |
| Rows and bits at RA through SER | `Optimal.Blind.rows_card`, `Optimal.Blind.needsBits_rows` |
| Value lower bound at RA through SER on `stale d` | `Optimal.Blind.needsBits_values` |
| Failure of the update bound on `stale 2` at RA through SER | `Optimal.Blind.growth_gap` |
| SER after a test of a target that the writer omitted | `Optimal.Blind.sat_diagonal` |
| Target test at CC through SER | `Optimal.Blind.joint_probe_level` |
| Joint writes in one session that satisfy SER | `Optimal.Blind.joint_spec` |
| Lower bound from joint writes at CC through SER | `Optimal.Blind.needsBits_joint` |
| SI and SER checker with five tables of versions | `Optimal.Blind.checker` |
| Meaning of the five tables | `Optimal.Blind.Tracks`, `Optimal.Blind.tracks_run` |
| Correctness on all writer-first inputs | `Optimal.Blind.monitors_writerFirst` |
| Code for its states on all inputs with name limits | `Optimal.Blind.usesBits_names` |
| Smaller of two codes on `stale d` with name limits | `Optimal.Blind.usesBits_upper` |
| Correctness, code and lower bound on `stale d` | `Optimal.Blind.bounds` |
| Failure of the update bound for CC through SER with `K = 2 * V` | `Optimal.Blind.joint_gap` |
| Lower bound for CC through SER on `writerFirst` | `Optimal.Blind.writerFirst_bits` |
| This bound for the SI and SER checker with values | `Optimal.Blind.checker_bits` |
| No writer of the key between the source and a reader that writes | `Optimal.Blind.no_middle` |
| One probe transaction in each gap of an SI commit order | `Optimal.Blind.forced` |
| One bit per gap | `Optimal.Blind.Slots.input`, `Optimal.Blind.Slots.input_spec` |
| Probe at depth two | `Optimal.Blind.Slots.probe`, `Optimal.Blind.Slots.stale_probe` |
| SI or SER holds exactly for equal bit vectors | `Optimal.Blind.Slots.probe_iff` |
| States for bit vectors of equal length at `d ≥ 2` | `Optimal.Blind.Slots.states` |
| SI and SER slot bound: `d≥2`, `K≥4`, `V≥1`, `S≥1` | `Optimal.Blind.needsBits_slots` |
| No logarithmic code in `V` for fixed `K ≥ 4`, `d ≥ 2`, `S ≥ 1` | `Optimal.Blind.slots_gap` |
| Input with three keys | `Optimal.Blind.Narrow.input`, `Optimal.Blind.Narrow.input_spec` |
| Its probe at depth two | `Optimal.Blind.Narrow.probe`, `Optimal.Blind.Narrow.stale_probe` |
| SI or SER holds exactly for equal bit vectors | `Optimal.Blind.Narrow.probe_iff` |
| Bound `V-1`: `d≥2`, `K≥3`, `V≥2`, `S≥2` | `Optimal.Blind.Narrow.needsBits_narrow` |
| SI and SER checker with lags in place of values | `Optimal.Blind.Lag.checker` |
| Its tables as a renaming of the tables with values | `Optimal.Blind.Lag.run_spec` |
| Its correctness on `stale d` | `Optimal.Blind.Lag.monitors` |
| Code for lag states with name limits | `Optimal.Blind.Lag.bits`, `Optimal.Blind.Lag.usesBits` |
| Correctness, linear code and linear lower bound | `Optimal.Blind.Lag.linear_bounds` |
| Lag `V-1` bound: `d≥2`, `K≥4`, `S≥1`, all `V≥2` | `Optimal.Blind.Lag.monitors_tightBits` |
| The same for `d≥2`, `K≥3`, `S≥2` | `Optimal.Blind.Lag.monitors_tightBits_narrow` |
| Wide lower bound: `d≥2`, `K≥4`, `V≥2`, `S≥1` | `Optimal.Blind.needsBits_wide` |
| Wide input and its bounds | `Optimal.Blind.Wide.input`, `Optimal.Blind.Wide.input_spec` |
| Wide probe and its bounds | `Optimal.Blind.Wide.probe`, `Optimal.Blind.Wide.stale_probe` |
| Wide probe condition | `Optimal.Blind.Wide.probe_iff` |
| SI and SER bound from positions in rounds | `Optimal.Blind.needsBits_schedule` |
| Schedule input | `Optimal.Blind.Schedule.input` |
| Schedule input bounds | `Optimal.Blind.Schedule.input_spec` |
| Schedule probe | `Optimal.Blind.Schedule.probe` |
| Schedule probe condition | `Optimal.Blind.Schedule.stale_probe` |
| SI or SER holds exactly for equal positions | `Optimal.Blind.Schedule.probe_iff` |
| Bits for one lag block | `Optimal.Blind.Lag.blockBits` |
| Shorter lag code | `Optimal.Blind.Lag.packedBits`, `Optimal.Blind.Lag.usesBits_packed` |
| This code and the bound `(K - 3) * (V - 1)` | `Optimal.Blind.Lag.wide_bounds` |
| This code within a factor of the bound from rounds | `Optimal.Blind.Lag.schedule_bounds` |
| Lower bound for the checker with lags alone | `Optimal.Blind.Lag.table_bits` |
| Two inputs with different lag states | `Optimal.Blind.ExactLimit.lag_run_ne` |
| No continuation separates them | `Optimal.Blind.ExactLimit.not_distinguishable` |
| The checker with lags is not `ExactRel` | `Optimal.Blind.ExactLimit.not_exactRel` |
| The checker with lags is not `Exact` | `Optimal.Blind.ExactLimit.not_exact` |
| Same continuations and same results on them | `Optimal.Canonical.Rel` |
| Checker with the classes of this relation as states | `Optimal.Canonical.checker` |
| Equal states exactly for related inputs | `Optimal.Canonical.run_eq_iff` |
| Its correctness on `A` | `Optimal.Canonical.monitors` |
| `ExactRel` for it on each class | `Optimal.Canonical.exactRel` |
| A shared state of a correct checker gives a shared state | `Optimal.Canonical.run_eq_of_run_eq` |
| Its code from labels and a correct checker's code | `Optimal.Canonical.usesBits_labels` |
| Factor 362 for it at SI and SER, `K ≥ 4` | `Optimal.Blind.Canonical.withinFactor` |
| The same for `K ≥ 3`, `S ≥ 2` | `Optimal.Blind.Canonical.withinFactor_narrow` |
| On `stale d`, equal lag states and writes give equal states | `Optimal.Blind.Lag.same_writes` |
| One-key chain checker with a window of `d` versions | `Optimal.SI.ChainWindow.checker` |
| On `stale d`, its state restricts the chain state | `Optimal.SI.ChainWindow.run_eq_restrict` |
| Its correctness for SI and SER on `stale d` | `Optimal.SI.ChainWindow.monitors` |
| Numbers of entries of its state on `stale d` | `Optimal.SI.ChainWindow.state_size` |
| Inputs of `stale d`, values below `V`, sessions below `S` | `Optimal.SI.ChainWindow.Within` |
| Its number of bits on this class | `Optimal.SI.ChainWindow.bits` |
| Its states on this class use this number of bits | `Optimal.SI.ChainWindow.usesBits` |
| This number as a multiple of `clog 2 (V + 1)` and a rest | `Optimal.SI.ChainWindow.bits_le` |
| Lower bound `(clog 2 V + 1) / 2`, key type `Unit` | `Optimal.SI.ChainWindow.needsBits_values` |
| `TightBits` over `V` for this checker | `Optimal.SI.ChainWindow.monitors_tightBits` |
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
| Decidable satisfaction from key and value equality | `Decidable (H ⊨ I)` |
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
<code>SI.Front.unitChecker</code> always accepts and is correct at every level on this set.</td>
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
  (`SameFutures`). The comparison applies within each such class. The theorem
  `OnlineChecker.ExactRel.usesBits_add` combines a class label with a correct checker's code
  when equal labels imply `SameFutures`.
- With `TightBits`, the checker has a code of `c * L n + c'` bits for its states on each `P n`.
  The lower bound (`NeedsBits`) requires at least `L n` bits there for each checker correct
  for `I` on all of `A`. The factor `c` and the additive term `c'` are constant across the family.

Each upper bound `UsesBits` gives a code that is injective on the states reached on the
specified inputs. A code of `b` bits permits at most `2 ^ b` states there.
Before rejection, the original CC window checker, the projected checker and the shield
checker each use two finite sets. The CC query checker uses a set of cells and a decision tree.
The original SER window checker uses two finite sets.
The SI front checker and both checkers with bit tests use two finite maps.
The bounds do not specify a memory layout.

The rows for many keys permit any number of keys. A window limits arrival staleness to `d`.
Unqualified theorem names belong to the namespace of the checker.
Unqualified input sets belong to `Admissible`.
In the window rows, `Pair` denotes `SI.Front.Pair` for SI and `Optimal.SER.Window.Pair` for SER.

Look for the modules under `Monitoring/Optimal/` in the directory for the level.
For SER with one key, use the `SI/` directory.
For `Checker`, see also `Model`, `Correct` and `Exact`.
For SER with many keys, `Bits` and `Tight` give the bit bounds.

The window rows use limits `K` on keys, `S` on sessions and `V` on values.
The last column gives the code size. In the window rows, `tightBits_keys` and
`tightBits_tags` for CC add one bit. The other `TightBits` comparisons in these rows add zero bits.
[Window sizes and name limits](#window-sizes-and-name-limits) gives the bounds for each range.

The comparisons with the broadest ranges in this section are these.

- For CC, `query_guarantees_withinFactor` gives the query checker a `WithinFactor`
  comparison with factor 135 and additive term 1 on every `All.Within d K V S`.
  The exact bound is `usesBits_query_all`, with one special-case bit only for
  `2 ≤ d ∧ K = 1 ∧ V = 1 ∧ S = 1`. For `2 ≤ d`, `All.monitors_extended` gives
  `windowChecker d` factor 450000 against `All.extendedLower d K V S` on `All.Extended`.
- For SI and SER on `updateStale d`, `SI.Front.withinFactor_all` and
  `Optimal.SER.Window.withinFactor_all` give `allDepthChecker d` a `WithinFactor`
  comparison with factor 2160 and additive term zero for `1 ≤ K`, `1 ≤ S` and `2 ≤ V`.
- For SI and SER on `stale d`, `Lag.linear_bounds` gives a code of `Lag.bits d K V S` bits
  and a lower bound of `max (lower d K V S) (V - 1)` bits for fixed `d ≥ 2`, `K ≥ 4`,
  `S ≥ 1` and `V ≥ 2`. `Lag.usesBits_packed` gives the shorter code
  `Lag.packedBits d K V S`. For `K ≥ 5` and `V ≥ 4`, `Lag.schedule_bounds` gives a code and
  a lower bound with the factor
  `15 * S * K * d * (13 + 4 * Nat.clog 2 (3 * d + 1))`. No theorem gives one factor
  for all limits to an executable checker. `Blind.Canonical.withinFactor` gives factor
  362 for `K ≥ 4` to a checker that is not executable.
  `Blind.Canonical.withinFactor_narrow` gives it for `K ≥ 3` with `S ≥ 2`.
- For SI and SER with one key of type `Unit` on `stale d` (blind overwrites are
  permitted), `Optimal.SI.ChainWindow.monitors_tightBits` gives the executable checker
  `Optimal.SI.ChainWindow.checker d` a `TightBits` comparison over the value limit `V`,
  for fixed `d ≥ 2` and `S ≥ 1`. The lower bound is `(Nat.clog 2 V + 1) / 2` bits, the
  factor is `2 * (4 * d + 3 * S)`, and the additive term has no `V`.

- For CC, let `m = K / 3`, `a = m * (d - 1)` and `W = a + a * m`.
  Let `U = valueWriters d K V = a + min V a * m`.
  All four CC window rows share the bit bounds on `stale d` with `Optimal.NamesBelow S K V`.
  Each `L` in these rows is a lower bound for every checker correct for CC on all of `stale d`.
  The prefixes `Few` and `All` refer to namespaces in `Optimal.CC.Window`.
- For SI and SER on `updateStale d`, let `L = SI.Front.allDepthLower d K V S`.
  Each family selects its checker from the depth alone.
- In the row "SI and SER, blind overwrites", the level `I` is SI or SER. The bound
  names are relative to `Optimal.Blind`. The bit bounds count states on `stale d` with
  `Optimal.NamesBelow S K V`.
- In the last row, the key type is `Unit`. The bit bounds count states on
  `Optimal.SI.ChainWindow.Within d V S`.

<table>
<thead>
<tr><th>Level, inputs</th><th>Checker and modules</th><th>Admissible set</th>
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
<td>CC, original window</td>
<td><code>Optimal.CC.Window.windowChecker d</code><br><code>Window*</code></td>
<td><code>Admissible.stale d</code><br><code>monitors</code></td>
<td>One state for <code>d ≤ 1</code> (<code>run_small</code>).<br>
<code>not_exactRel_two</code> at depth two.<br>
<code>not_exact</code> applies to all four checkers for <code>2 ≤ d</code>,
<code>1 ≤ K</code>, <code>2 ≤ V</code> and <code>1 ≤ S</code>.</td>
<td rowspan="4">
<code>usesBits_zero</code> gives zero bits for <code>d ≤ 1</code>.<br>
<code>usesBits_values_all</code> gives <code>compactBits V K V S</code> for all limits.<br>
<strong>Few sessions.</strong> Let <code>2 ≤ d ≤ V</code> and <code>1 ≤ S ≤ K</code>.
For the first two bounds let <code>L = Few.fewBits d K S</code>.<br>
<code>Few.tightBits_few</code> gives <code>1332 * L</code> for <code>V = d</code>.<br>
<code>Few.tightBits_ratio</code> gives <code>M * (1332 + 18 * Nat.clog 2 M) * L</code>
for fixed <code>M ≥ 1</code> and <code>V ≤ M * d</code>.<br>
<code>Few.tightBits_range</code> gives <code>952 * M * L</code> for fixed
<code>M ≥ 1</code> and <code>S ≤ M</code>. Here <code>L = Few.rangeBits d K V S</code>.<br>
<strong>Value names.</strong> Let <code>2 ≤ d ≤ V</code>, <code>1 ≤ K</code> and
<code>1 ≤ S</code>. Let <code>L = Few.nameBits d K V</code>.<br>
<code>Few.tightBits_live</code> gives <code>5360 * L</code> for <code>S ≤ K</code>
and <code>K * S ≤ Nat.clog 2 (V + 1)</code>.<br>
<code>Few.tightBits_names</code> gives <code>402 * L</code> for
<code>(S + K * d) * (K + 1) ≤ Nat.clog 2 (V + 1)</code>.<br>
<strong>Many sessions.</strong> <code>tightBits_values</code> gives <code>521 * L</code> for
<code>3 ≤ K</code>, <code>2 ≤ d ≤ V</code> and <code>2 * U ≤ S</code>.
Here <code>L = valueBits d K V S</code>.<br>
<code>tightBits_between</code> gives <code>66 * L</code> under the same conditions
with <code>V ≤ a</code>. Here <code>L = valueTags d K V S</code>.<br>
<code>tightBits_keys</code> gives <code>33 * L + 1</code> for
<code>2 ≤ d = V</code>, <code>2 ≤ K</code>, <code>2 * d ≤ S</code> and
<code>(K / 2) * d ≤ S</code>. Here <code>L = d * (K / 2) * (S - d)</code>.<br>
<code>tightBits_tags</code> gives <code>430 * L + 1</code> for
<code>2 ≤ d</code>, <code>3 ≤ K</code>, <code>2 * W ≤ S</code>, <code>a ≤ V</code>
and <code>Nat.clog 2 (V + 1) ≤ m * (S - W)</code>. Here <code>L = tagBits d K S</code>.<br>
<strong>Union of ranges.</strong> Let <code>2 ≤ d</code>, <code>2 ≤ V</code>,
<code>1 ≤ K</code> and <code>1 ≤ S</code>. Let <code>D = min d V</code> and
<code>L = All.lowerBits d K V S</code>.<br>
<code>All.monitors_tightBits</code> gives <code>450000 * L</code> for
<code>All.Covered D K V S</code>.<br>
<code>All.monitors_extended</code> gives <code>450000 * E</code> for
<code>All.Extended D K V S</code>, with <code>E = All.extendedLower d K V S</code>.<br>
<strong>Bound on the ratio of <code>V</code> to <code>K * D</code>.</strong>
<code>All.tightBits_scale</code> gives <code>max 450000 (115000 * M) * L</code> for fixed
<code>M ≥ 1</code>, <code>S ≤ 2 * K</code> and <code>V ≤ M * K * D</code>.</td>
</tr>
<tr>
<td>CC, projected window</td>
<td><code>Optimal.CC.Window.projectChecker d</code><br><code>WindowProject*</code><br>
<code>usesBits_project</code> transfers the bit bounds.</td>
<td><code>Admissible.stale d</code><br><code>monitors_project</code></td>
<td><code>exactRel_project_small</code> for <code>d ≤ 1</code>.<br>
<code>not_exactRel_project_two</code> at depth two.</td>
</tr>
<tr>
<td>CC, shield</td>
<td><code>Optimal.CC.Window.shieldChecker d</code><br><code>WindowShield*</code><br>
<code>usesBits_shield</code> transfers the bit bounds.</td>
<td><code>Admissible.stale d</code><br><code>monitors_shield</code></td>
<td><code>exactRel_shield_small</code> for <code>d ≤ 1</code>.<br>
<code>exactRel_shield_one_key</code> for writes on at most one key.<br>
<code>exactRel_shield_isolated</code> on <code>IsolatedFull d</code>.<br>
<code>not_exactRel_shield_two</code> on all of <code>stale 2</code>.</td>
</tr>
<tr>
<td>CC, query</td>
<td><code>Optimal.CC.Window.queryChecker d</code><br><code>WindowExact*</code><br>
<code>usesBits_query</code> and <code>tightBits_query</code> transfer the bit bounds.<br>
<code>usesBits_query_all</code> gives <code>135 * b</code> bits, plus one bit only when
<code>2 ≤ d ∧ K = 1 ∧ V = 1 ∧ S = 1</code>, if a checker correct for CC on all of
<code>stale d</code> uses <code>b</code> bits.</td>
<td><code>Admissible.stale d</code><br><code>monitors_query</code></td>
<td><code>exactRel_query</code> gives <code>ExactRel</code> on all of
<code>Admissible.stale d</code> at every depth.</td>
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
<td><code>SI.Front.allDepthChecker d</code><br>
One state for <code>d ≤ 1</code> (<code>SI.Front.unitChecker</code>)<br>
Bit tests for <code>d = 2</code> (<code>Pair.pairChecker</code>)<br>
Front checker for <code>3 ≤ d</code> (<code>SI.Front.checker</code>)<br>
<code>Front*</code></td>
<td><code>Admissible.updateStale d</code></td>
<td><code>exactRel</code> for the front checker. At depth two, the bit-test checker has
correctness from <code>Pair.monitors</code>.</td>
<td><code>Pair.tightBits_pair</code> gives factor <code>1880</code> for <code>d = 2</code>.
<code>SI.Front.tightBits_all</code> gives factor <code>2160</code> for <code>3 ≤ d</code>.
Both have additive term zero and use positive <code>K</code>, positive <code>S</code> and
<code>V ≥ 2</code>.
<code>monitors_tightBits_all</code> gives the selected checker at every depth with
<code>allDepthLower d K V S</code> as the lower bound and factor <code>2160</code>.
<code>growth_spec_all</code> gives the formula form.</td>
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
<td><code>Optimal.SER.Window.allDepthChecker d</code><br>
One state for <code>d ≤ 1</code> (<code>SI.Front.unitChecker</code>)<br>
Bit tests for <code>d = 2</code> (<code>Pair.pairChecker</code>)<br>
Window checker for <code>3 ≤ d</code> (<code>Optimal.SER.Window.checker</code>)<br>
<code>Window*</code></td>
<td><code>Admissible.updateStale d</code></td>
<td><code>exactRel</code> for the original window checker. At depth two, the bit-test checker
has correctness from <code>Pair.monitors</code>.</td>
<td><code>Pair.tightBits_pair</code> gives factor <code>1880</code> for <code>d = 2</code>.
<code>Optimal.SER.Window.tightBits_all</code> gives factor <code>2160</code> for
<code>3 ≤ d</code>. Both have additive term zero and use positive <code>K</code>, positive
<code>S</code> and <code>V ≥ 2</code>.
<code>monitors_tightBits_all</code> gives the selected checker at every depth with
<code>allDepthLower d K V S</code> as the lower bound and factor <code>2160</code>.
<code>growth_spec_all</code> gives the formula form.</td>
</tr>
<tr>
<td>SI and SER, blind overwrites</td>
<td><code>Optimal.Blind.Lag.checker d I</code><br><code>Blind/Lag*</code><br>
<code>Optimal.Blind.checker I</code><br><code>Blind/Checker</code></td>
<td><code>Admissible.stale d</code> for both (<code>Lag.monitors</code>, <code>monitors</code>).<br>
The second also monitors <code>writerFirst</code> (<code>monitors_writerFirst</code>).</td>
<td>For <code>2 ≤ d</code>, both fail <code>Exact</code> on all of <code>stale d</code>
(<code>OnlineChecker.not_exact_stale</code>).</td>
<td>Let <code>2 ≤ d</code>, <code>2 ≤ V</code> and <code>1 ≤ S</code>.<br>
For <code>4 ≤ K</code>, <code>Lag.linear_bounds</code> gives a code of
<code>Lag.bits d K V S</code> bits and the lower bound <code>max (lower d K V S) (V - 1)</code>.
The code is linear in <code>V</code>, and the lower bound includes <code>V - 1</code>.<br>
For fixed <code>d, K, S</code>, <code>Lag.monitors_tightBits</code> gives lower bound
<code>V - 1</code>, factor <code>K * (d + B + S + D + K + 1)</code> and additive term
<code>Lag.bits d K 1 S</code> for all <code>V ≥ 2</code>, where
<code>D = K * d</code> and <code>B = S * D + D * D</code>.<br>
For <code>5 ≤ K</code> and <code>4 ≤ V</code>, <code>Lag.schedule_bounds</code> gives a
code and a lower bound with the factor
<code>15 * S * K * d * (13 + 4 * Nat.clog 2 (3 * d + 1))</code>.<br>
For <code>1 ≤ K</code>, <code>bounds</code> gives the second checker a code of
<code>upper d K V S</code> bits and gives the lower bound <code>lower d K V S</code>.</td>
</tr>
<tr>
<td>SI and SER, one key, blind overwrites</td>
<td><code>Optimal.SI.ChainWindow.checker d</code><br><code>ChainWindow*</code></td>
<td><code>Admissible.stale d</code> with the key type <code>Unit</code>
(<code>Optimal.SI.ChainWindow.monitors</code>)</td>
<td>No exactness theorem. <code>run_eq_restrict</code> gives the state: the window, the
session list, and a restriction of the state of
<code>Optimal.SI.OneKey.checker</code>.</td>
<td><code>Optimal.SI.ChainWindow.usesBits</code>: on <code>Within d V S</code> (inputs of
<code>stale d</code> with values below <code>V</code> and sessions below <code>S</code>)
the states use <code>bits d V S</code> bits. This number is
<code>1 + (4 * d + 3 * S) * clog 2 (V + 1) + S * clog 2 (S + 1) + (d + S) ^ 2</code>.
<code>monitors_tightBits</code>: for <code>2 ≤ d</code> and <code>1 ≤ S</code>, each
checker with the key type <code>Unit</code> that is correct on <code>stale d</code> needs
<code>(clog 2 V + 1) / 2</code> bits on this class. The code is at most
<code>2 * (4 * d + 3 * S)</code> times this bound plus a term without <code>V</code>.</td>
</tr>
</tbody>
</table>

SI and SER agree on every one-key history (`History.sat_si_iff_ser_oneKey`).
The same checker has proofs `monitors_si` and `monitors_ser`. For the SI front checker,
`monitors_updateStale` states `monitors` with the name `Admissible.updateStale`.
For SI and SER, `Pair.monitors` proves correctness of the checker with bit tests on
all of `updateStale 2`.

### Limits of these results

- For natural number keys and values, no checker correct on all writer-first inputs is exact
  there (`OnlineChecker.not_exact_writerFirst`).
- For one key, the exactness results and `usesBits` assume infinitely many values.
  On each subset of `noLateWriter`, the checker meets every bit bound that a checker
  correct on `noLateWriter` meets there.
- The one-key checkers and the CC checker for many keys are exact on `noLateWriter`.
  On `writerFirst` they give `monitors_writerFirst` and `exactRel_writerFirst`.
- After an accepted input of `noLateWriter`, the state of `Optimal.SI.OneKey.checker` has
  an entry for each version of the input (`Optimal.SI.OneKey.state_size`).
  `Optimal.SI.ChainWindow.checker d` runs the same step on a part of this state: the
  chain entries of the last `d` values, the lengths of their chains, the current entry
  of each session, and the order between the chains of these entries. Its state has
  this part, the list of the last `d` values and the list of the sessions. On
  `Admissible.stale d`, the part is the restriction of the state of the full checker,
  and the two lists are those of the input (`Optimal.SI.ChainWindow.run_eq_restrict`).
  The checker is correct for SI and SER on this set
  (`Optimal.SI.ChainWindow.monitors`). This set permits blind overwrites. The key type
  is `Unit`. After an accepted input of this set, the state has at most `d` version
  entries, at most `d` chain ends, and at most `(d + n) ^ 2` pairs of the order, where
  `n` is the length of the session list of the state
  (`Optimal.SI.ChainWindow.state_size`). `Optimal.SI.ChainWindow.Within d V S` is the class
  of the inputs of this set with values below `V` and sessions below `S`. On this class
  the states use `Optimal.SI.ChainWindow.bits d V S` bits
  (`Optimal.SI.ChainWindow.usesBits`). This number is
  `1 + (4 * d + 3 * S) * Nat.clog 2 (V + 1) + S * Nat.clog 2 (S + 1) + (d + S) ^ 2`.
  The limit `V` occurs only in the logarithm. An input of this class has at most `V`
  versions: a version is the last write of a transaction, the versions of an input of
  `Admissible.stale d` are different values, and each value is below `V`.
  Let `2 ≤ d` and `1 ≤ S`. For each
  level from RA through SER, each checker with the key type `Unit` that is correct on
  all of `stale d` needs at least `(Nat.clog 2 V + 1) / 2` bits on `Within d V S`
  (`Optimal.SI.ChainWindow.needsBits_values`). For SI and SER,
  `Optimal.SI.ChainWindow.monitors_tightBits` states the comparison as `TightBits` over
  `V`: the code of the window checker is at most `2 * (4 * d + 3 * S)` times this lower
  bound plus `4 * d + 3 * S + S * Nat.clog 2 (S + 1) + (d + S) ^ 2 + 1`. The factor and
  the additive term depend on `d` and `S`. The library gives no exactness theorem for
  this checker, and no comparison with a factor that is constant in `d` and `S`.
  For keys of type `ℕ` and the key limit `K = 1`, `Optimal.Blind.window_le_bits` gives
  `min d V * Nat.clog 2 (V + 1) ≤ 353 * b` for each code of `b` bits, on the inputs of
  `stale d` with `NamesBelow S 1 V`, of a checker that is correct on all of `stale d`
  (SI or SER, `2 ≤ d`, `2 ≤ V`, `1 ≤ S`). Such a checker must be correct also on inputs
  with more keys. No theorem gives this bound for the key type `Unit`.
- The proofs for `Optimal.SI.Many.siChecker` and `Optimal.SER.serChecker` require a read
  from an earlier writer for each overwrite. On `noBlindOverwrite` they give
  `monitors_noBlindOverwrite`, `exactRel_noBlindOverwrite` and `tightBits_noBlindOverwrite`.
- `Optimal.SI.Many.writerFirst_counterexample` gives a writer-first input with a blind
  overwrite that violates SI and that the checker accepts.
- For many keys, `tightBits` counts states on admissible inputs in `Optimal.Bounded n`.
  The lower bound is `(n / 2) ^ 2` bits.
- For CC, let `2 ≤ d`, `1 ≤ K`, `2 ≤ V` and `1 ≤ S`. No checker correct on `stale d`
  is exact on the inputs there with `Optimal.NamesBelow S K V` (`not_exact`).
  This includes the query checker. The original `Optimal.CC.Window.windowChecker 2`
  also fails `ExactRel` on `stale 2` (`not_exactRel_two`).
- At depth at least two, `Optimal.CC.Window.queryChecker` keeps the window cells and a
  decision tree until it rejects. At depths zero and one it keeps its initial state.
  Each test uses a list of requests. Each request names a row and a live version that
  leaves the window on the next write of its key. A response gives failure or the
  marks of sources with room for another write.
  On `stale d`, `run_query` applies `Query.record d` to each successful result of
  `windowChecker d` and preserves rejection.
- Let `2 ≤ d`. Suppose two inputs in `stale d` admit the same continuations
  and both original window runs succeed. By `Query.tests_iff`, the responses to all tests in
  `Query.probes` agree exactly when no common admissible continuation gives different CC verdicts.
  `Query.tests_iff_of_window` and `Query.agree_of_window` give the corresponding statements
  from equal ordered windows. They permit different sets of older versions. `Query.agree`
  uses `SameFutures` through `sameFutures_stale_iff`.
- For every `d`, `monitors_query` proves correctness for CC on all of `Admissible.stale d`.
  On this set, `exactRel_query` gives `ExactRel`. Its equal-state criterion uses
  `run_query_eq_iff_of_window`, and `sameFutures_stale_iff` supplies equal windows for
  pairs with the same admissible continuations. On each subset of `stale d`,
  `usesBits_query` transfers every `UsesBits` bound from `windowChecker d`.
- `tightBits_query` transfers each `TightBits` comparison for CC on `stale d` from
  `windowChecker d` if each class lies in `stale d`. The lower bound, factor and additive
  term stay the same.
- `query_bounds d` proves the ten comparisons in `Query.Bounds d`. The first varies `S`
  for `1 ≤ K` and `d ≤ V`. The last nine require `2 ≤ d` and have separate name limits.
  `query_guarantees d` combines these bounds with correctness and `ExactRel`.
  The bounds count reached states. They give no bound on the size of the stored tree
  or on the time or work space of a step.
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
  `sameFutures_of_versions` gives the same continuations when the complete version lists
  agree. The full criterion `sameFutures_stale_iff` also requires equal ordered windows.
  At depth two, the inputs in `Cover.pair` have equal version lists and this property.
  They reach different projected states, and no common admissible continuation separates them at CC.
  Thus `projectChecker 2` fails `ExactRel` on `stale 2` (`not_exactRel_project_two`).
- `Optimal.CC.Window.shieldChecker` applies `shield` after each successful step.
  It keeps the cells and conflict marks. It first keeps key tags only for `Shield.origins`.
  This is the largest set of live versions where each member has room or a supplier in the set.
  A version `a` supplies a different version `x` if some row has the tag from `a` to the
  key of `x` and no conflict for `x` (`Shield.Supplies`).
- In this table a key is isolated if only sources of that key have tags for it
  (`Shield.Isolated`). Suppose a source on this key has no room and all other live versions
  of its key have room (`Shield.Last`). Then `shield` removes covered tags of this source
  (`Shield.Covered`). Each live supplier must already have the tag in the same row.
  A tag for the source key must also pass `Shield.Guard`.
  A second application leaves the state unchanged (`shield_idem`).
- Under the same conditions as `step_project`, `step_shield` gives the step equality for
  `shield`. For every `d`, `run_shield` gives the result of `shield` on each successful
  run of `windowChecker d` in `Admissible.stale d` and preserves rejection.
  `monitors_shield` proves correctness for CC on this set.
  On each subset, `usesBits_shield` transfers every `UsesBits` bound of `windowChecker d`
  to `shieldChecker d`.
- Let two inputs in `stale d` admit the same continuations. Their tables of versions
  and lags from `Recent` agree (`cells_of_futures`). Assume both window runs succeed.
  Assume no common admissible continuation gives different CC verdicts.
  All conflict marks agree, as do all key tags of sources with room (`visible_marks`).
  Under these conditions, any mark that differs after `shield` is a key tag from lag
  `d - 1` (`hidden_mark`).
  In at least one original table, a live source of another key has a tag for this source key.
- `IsolatedFull d` requires `stale d` and a condition on the full CC graph at each
  successful prefix. If a key has at least `d` versions, no live version of another key
  reaches a writer of that key. At every depth, `shieldChecker d` has `ExactRel` on
  `IsolatedFull d` (`exactRel_shield_isolated`) and on inputs in `stale d` with writes
  on at most one key (`exactRel_shield_one_key`). Both proofs allow all continuations
  admissible under `stale d`. For `d ≤ 1`, `exactRel_shield_small` covers all of `stale d`.
- At depth two, `shieldChecker` gives one state for the inputs of `Cover.pair`
  (`shield_cover_pair`). The two inputs of `Shield.chain_pair` admit the same continuations.
  They give one state for `projectChecker 2` and two states for `shieldChecker 2`.
  Thus `shieldChecker 2` fails `ExactRel` on `stale 2` (`not_exactRel_shield_two`).
  By `monitors_project`, no common admissible continuation separates the second pair at CC.
- `Shield.together` and `Shield.apart` also belong to `stale 2` and admit the same continuations.
  Their projected states agree and their shield states differ. No common admissible
  continuation separates them at CC (`Shield.together_apart`). In the successful window
  run on `Shield.together`, the two older versions of one writer supply each other.
  No source passes `Projection.CanAdd` for either version (`Shield.together_supplies`).
  By `exactRel_query`, the query states agree within each of the three pairs.
- `SamePartition` requires an online checker to give equal states exactly when a restriction
  of the original window runs gives equal states on admissible inputs.
  On `stale 2`, no online checker has this property for `shield 2 ∘ project 2`
  (`not_shield_after_project`) or for `project 2 ∘ shield 2` (`not_project_after_shield`).
  For each order, a common read takes equal restricted results to different results.
- For SI and SER, `Admissible.updateStale d` requires `noBlindOverwrite` and arrival
  staleness at most `d`. Each overwrite must read its key from an earlier writer.
  The bit bounds for the two families count states on `SI.Within d K V S`.
  For `d ≥ 2`, the library gives no general formula for the exact number of states
  that these checkers reach on this class.
- `Admissible.stale d` permits [blind overwrites](#blind-overwrites). For SI and SER,
  `Optimal.Blind.checker I` and `Optimal.Blind.Lag.checker d I` are correct on this set at
  every depth. Fix `d ≥ 2`, `K ≥ 4` and `S ≥ 1`. For `V ≥ 2`,
  `Optimal.Blind.Lag.linear_bounds` gives code `Lag.bits d K V S` and lower bound
  `max (lower d K V S) (V - 1)`. `Optimal.Blind.Lag.monitors_tightBits` states the
  comparison as `TightBits` over the limits `V ≥ 2`. For `K ≥ 5` and `V ≥ 4`, the factor
  between a code and a lower bound is `15 * S * K * d * (13 + 4 * Nat.clog 2 (3 * d + 1))`
  (`Optimal.Blind.Lag.schedule_bounds`). It depends on `d`, `K` and `S`, not on `V`.
  For `K ≥ 3`, `S ≥ 2` and `V ≥ 2`, `Optimal.Blind.Narrow.needsBits_narrow` gives the lower
  bound `V - 1`, and `Optimal.Blind.Lag.monitors_tightBits_narrow` states the comparison
  as `TightBits` for fixed `d ≥ 2`, `K ≥ 3` and `S ≥ 2`.
  No theorem gives one constant factor for all limits to an executable checker.
  For `d ≥ 1`, `Optimal.Blind.Lag.checker d I` is not `ExactRel` on `stale d`
  (`Optimal.Blind.ExactLimit.not_exactRel`).
  `Optimal.Blind.Canonical.withinFactor` gives factor 362 for `K ≥ 4` to the checker
  `Optimal.Canonical.checker`, which is not executable.
  `Optimal.Blind.Canonical.withinFactor_narrow` gives it for `K ≥ 3` with `S ≥ 2`.
- For the SI front checker and the SER window checker, let `Q` be a subset of `updateStale d`.
  Each input in `Q` must admit the same continuations as one fixed input.
  Let a checker correct on `updateStale d` reach finitely many states on `Q`.
  The window checker for that level reaches at most as many states there
  (`ncard_le_sameFutures` for SI and `ncard_le` for SER).
  For SER, `isLeast_ncard` states the minimum when the window checker has finite image on `Q`.
  `OnlineChecker.ExactRel.usesBits_add` combines a class label with a correct checker's code
  when equal labels imply `SameFutures`. The library applies this comparison to the CC query
  checker only.
  No theorem gives a general minimum on `SI.Within d K V S`.
- On `updateStale d`, `monitors_tightBits_all` gives factor 2160 against
  `allDepthLower d K V S` for SI and SER at every depth with `1 ≤ K`, `1 ≤ S` and `2 ≤ V`.
  At depth two, `Pair.tightBits_pair` gives factor 1880 for the two checkers with bit tests.
  At depths at least three, the SI front checker has factor 2160 on all positive `K` and `S`.
  Its `tightBits_range` component requires `S ≤ K`; the `K < S` component uses `manyBits`.
  For fixed positive `K` and `S`, the original SI front checker at depth two has no
  constant-factor comparison over all `V ≥ 2` (`SI.Front.not_tightBits_two`). The
  corresponding SER limit stays in `Optimal.SER.Window.not_tightBits_two`.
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

The CC window bounds and the bounds for blind overwrites count states on inputs in
`stale d` with `Optimal.NamesBelow S K V` unless stated otherwise.
The SI and SER bounds for `updateStale d` count states on `SI.Within d K V S`.
The limits on sessions `S`, keys `K` and values `V` apply only to the inputs used to count states.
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

For the CC query checker, `exactRel_query` permits `P = A = Admissible.stale d`.
For `ExactRel.needsBits`, the set `Q` must still lie in one `SameFutures` class.
The all-limit query comparison combines classes with labels through
`OnlineChecker.ExactRel.usesBits_add`.

For the SI front checker and the SER window checker, let `Q` be a subset of `SI.Within d K V S`.
Each input in `Q` must admit the same continuations under `updateStale d` as one fixed input.
Let `N` count the states that the window checker reaches on `Q`.
Then `needsBits_sameFutures` gives a lower bound of `Nat.clog 2 N` bits on all of
`SI.Within d K V S` for each checker correct on `updateStale d` at that level.

The largest state count in one class gives the largest lower bound from this theorem.
The theorem gives no sum across classes. The largest count can be less than the number of
states that the window checker reaches on the whole set.

#### CC

The CC names in this subsection are relative to `Optimal.CC.Window`.
The lower bounds on `stale d` apply to each checker correct for CC on all of `stale d`.
Each upper bound for `windowChecker d` on a subset of `stale d` also holds for
`projectChecker d`, `shieldChecker d` and `queryChecker d` on that subset
(`usesBits_project`, `usesBits_shield`, `usesBits_query`).

**A code for all limits.** For `d ≤ 1`, `usesBits_zero` gives zero bits on all of `stale d`.
For all depths and name limits, `usesBits_values_all` gives a code on the inputs in
`stale d` with `Optimal.NamesBelow S K V`. The size in bits is
`compactBits V K V S = K * V * Nat.clog 2 (V + 1) + (S + 2 * (K * V)) * (K * V) + 1`.

- For `V ≤ d`, each key has at most `V` versions by `Optimal.NamesBelow.length_versions_le`.
  All versions fit in the window. Thus `V` positions per key suffice (`usesBits_compact_of_le`).
  For `V = d`, `usesBits_compact` gives this code.
- For `d ≤ D`, `run_narrow` gives the state at depth `d` from the state at depth `D`
  on `stale d`. It applies `narrow d` to each successful result and preserves rejection.
  For `d ≤ V`, `usesBits_values` uses the code at depth `V`.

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
- For `3 ≤ K`, `2 ≤ d ≤ V ≤ a` and `2 * U ≤ S`, `tightBits_between` gives a code of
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

The formula `valueRate d K V S` is the sum of the tag term
`K * min V (K * d) * S` and the name term `K * d * Nat.clog 2 (V + 1)`.
For `3 ≤ K`, `2 ≤ d` and `2 * U ≤ S`, the next three statements apply even when `V < d`.

- `valueTags_scale` gives `3 * T ≤ K * min V (K * d) * S ≤ 100 * T`.
- `valueBits_scale` gives `valueBits d K V S ≤ valueRate d K V S ≤ 200 * valueBits d K V S`
  under these same conditions.
- `valueBits_eq_tags` gives `valueBits d K V S = T` if `V ≤ K * d` or
  `Nat.clog 2 (V + 1) ≤ K * S`.

**Subsets and all source versions.**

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

**Few sessions and large value limits.** Count states on `Admissible.stale d` with
`Optimal.NamesBelow S K V`. Each lower bound applies to every checker correct for CC
on all of `Admissible.stale d`. The probes can use names outside the limits.

For `d ≤ V` and `1 ≤ S ≤ K`, `Few.needsBits_few` gives the lower bound
`F = Few.fewBits d K S`. It takes the maximum of three counts.

- Orders of versions give `K * Nat.log 2 (Nat.factorial d)`.
- Write times give `(d - 1) * (K / 2) * Nat.log 2 (K / 2 + 1)` (`Few.needsBits_times`).
- Paths in blocks give `(K / S) * (d - 1) * (S / 2) ^ 2` (`Few.needsBits_blocks`).

Let `2 ≤ d ≤ V` and `1 ≤ S`. For every `K`, `Few.needsBits_names` gives the lower bound
`N' = Few.nameBits d K V = (K * d * Nat.clog 2 (V + 1) + 133) / 134`.
The proof uses two blind writes at depth two. At greater depths it uses two tables of
values with one common row between them.

For `S ≤ K`, let `p = K / 2`, `r = p * (d - 1)` and `n = min V r`.
Let `Few.writeBits d K V = p * n * Nat.log 2 (r / n + 1)`. This term is zero for `K = 1`.
For `K ≥ 2`, each target key and value has `r / n` possible writers or no writer.
The test can detect a write even after the value leaves the window (`Few.diagonal_probe`).
For `p` target keys and `n` values, `Few.needsBits_writes` gives this term as a lower bound.

For `1 ≤ S ≤ K` and `2 ≤ d ≤ V`, `Few.needsBits_range` gives the lower bound
`R = Few.rangeBits d K V S = max F (max N' (Few.writeBits d K V))`.
The code in `Few.usesBits_range` takes at most `952 * S * R` bits.

Each comparison below fixes `d ≥ 2` and requires `d ≤ V`. Where `M` occurs, fix `M ≥ 1`.
Each theorem gives `TightBits` for `windowChecker d` with additive term zero.
Let `B = Nat.clog 2 (V + 1)`.

| Theorem | Other conditions | Lower bound | Factor |
|---|---|---|---|
| `Few.tightBits_few` | `1 ≤ S ≤ K`, `V = d` | `F` | 1332 |
| `Few.tightBits_ratio` | `1 ≤ S ≤ K`, `V ≤ M * d` | `F` | `M * (1332 + 18 * Nat.clog 2 M)` |
| `Few.tightBits_range` | `1 ≤ S ≤ min M K` | `R` | `952 * M` |
| `Few.tightBits_live` | `1 ≤ S ≤ K`, `K * S ≤ B` | `N'` | 5360 |
| `Few.tightBits_names` | `1 ≤ K`, `1 ≤ S`, `(S + K * d) * (K + 1) ≤ B` | `N'` | 402 |

The proof of `Few.usesBits_range` uses chains of writers (`Few.usesBits_chains`),
chains of live writers (`Few.usesBits_live`) or a separate layout for each key
(`Few.usesBits_sparse`).

For `3 ≤ K`, `2 ≤ d ≤ V` and `2 * U ≤ S`, `tightBits_values` gives factor 521
without a fixed upper limit on `S` or `V`.

**One lower bound for all limits.** Let `2 ≤ d`, `2 ≤ V`, `1 ≤ K` and `1 ≤ S`.
Let `D = min d V`. `All.Within d K V S` is the set of inputs in `stale d` with
`Optimal.NamesBelow S K V`. By `All.effective`, each such input belongs to `stale D`.
The window checker reaches the same state at depths `d` and `D`.

On `All.Within d K V S`, `All.needsBits_lower` gives the lower bound
`All.lowerBits d K V S = All.lowerAt D K V S` for each checker correct for CC on all of
`stale d`. `All.lowerAt D K V S` is the maximum of eight terms. These are
`Few.rangeBits D K V (min S K)`, `All.readerBits K V S`, `All.subsetBits D K S`,
`All.roundBits D K V S`, `All.bandBits D K S`, `All.targetBits D K V S`,
`All.tagBound D K V S` and `(S - 1) * Nat.log 2 D`.

Four terms come from choices of readers for each signal. The following bounds count
states on `All.Within d K V S`. Each has its own conditions.

- `needsBits_cuts` gives `m * n * Nat.log 2 (q + 1)` bits for `2 ≤ d`, `3 * m + q ≤ K`,
  `1 ≤ q ≤ V` and `m + n ≤ S`. Each of `n` readers selects a prefix of the `q` signals of
  each of `m` writers.
- `needsBits_roundCuts` gives `B * w * (m * m) * Nat.log 2 (q + 1)` bits for `w + 1 ≤ d`,
  `1 ≤ q ≤ m`, `w * q ≤ V`, `B * (5 * m) ≤ K` and `2 * m ≤ S`. The readers save their rows
  in `w` rounds on each of `B` blocks of keys.
- `needsBits_bands` gives `w * (m * m)` bits for `w * m ≤ k * n`, `2 * n + 1 ≤ d`,
  `2 * k ≤ K`, `2 * n ≤ V` and `2 * m ≤ S`. The writers share the signal keys.
- `needsBits_targets` gives `w * (m * (B * m)) * Nat.log 2 (m + 1)` bits for `1 ≤ n`,
  `n + 1 ≤ d`, `w ≤ B * n`, `4 * (B * m) ≤ K`, `max n (w * m) ≤ V` and `2 * m ≤ S`.
  Each writer selects a prefix of the readers for each target key.

For `2 ≤ d`, `2 ≤ V`, `1 ≤ K` and `1 ≤ S`, `All.growth_bounds` compares the sum of costs
with the lower bound. It gives
`All.lowerBits d K V S ≤ All.growth d K V S ≤ 196 * All.lowerBits d K V S`.

**One factor on a union of ranges.** Let `D = min d V`. Then `All.Covered D K V S` holds
exactly when at least one of the following conditions holds.

- `S ≤ K ∧ S ≤ 50`.
- `K * S ≤ Nat.clog 2 (V + 1)`.
- `3 ≤ K ∧ 2 * valueWriters D K V ≤ S`.
- `2 ≤ K ∧ (K ≤ 32 ∨ V ≤ 32 * D)`.
- `2 ≤ K ∧ S ≤ 2 * K ∧ (V ≤ 3 * K * D ∨ V ≤ 2 * D * S)`.
- `K = 1`, with `D ≤ 32`, or with both inequalities
  `D * V ≤ 32 * (S - 1) * Nat.log 2 D` and `Nat.clog 2 (V + 1) ≤ 32 * Nat.log 2 D`.

Fix `d ≥ 2`. Let `1 ≤ S`, `1 ≤ K` and `2 ≤ V`. Both `TightBits` comparisons below use
`All.Within d K V S`, lower bound `All.lowerBits d K V S` and additive term zero.

- `All.monitors_tightBits` gives correctness of `windowChecker d` for CC on all of `stale d`.
  It gives factor 450000 on the union `All.Covered D K V S`.
- Fix `M ≥ 1`. For `S ≤ 2 * K` and `V ≤ M * K * D`, `All.tightBits_scale` gives factor
  `max 450000 (115000 * M)`. This comparison does not require `All.Covered D K V S`.

By `tightBits_query`, both `TightBits` comparisons also hold for `queryChecker d`.
On the union, let `G = All.growth d K V S`. By `All.growth_spec`, the window checker has a
code of at most `450000 * G` bits. Each correct checker needs at least `(G + 195) / 196` bits.
The query checker has the same code bound by `usesBits_query`.

At any depth, `All.usesBits_shared` uses one writer order for all keys. It gives a code of
`All.sharedBits d K V S L B h r` bits for positive lengths `L` and `B` with
`K * d ≤ S * L`, `K * V ≤ S * B`, `B ≤ L * 2 ^ h` and
`2 * S * min B (S + 3 * (K * d) + 1) ≤ V * 2 ^ r`.
For `K = 1`, `All.usesBits_one` gives `(d + S) * Nat.clog 2 (V + 1) + d * V + 1` bits.

At `D = 2`, the triples `(K, V, S) = (51, 307, 51)` and `(33, 65, 67)` lie outside the union.
`All.tightBits_scale` covers the first triple with `M = 4`.
For both triples, `usesBits_query_two` gives factor two for `queryChecker 2`.

**A larger union with three more lower bounds.** Each bound below counts states on
`All.Within d K V S` for each checker correct for CC on all of `stale d`.

- `needsBits_groups` gives `c * b * n * Nat.log 2 (q + 1)` bits for `2 ≤ d`,
  `2 * c + 2 * (b * q) ≤ K`, `1 ≤ c ≤ V` and `c * b + n + c ≤ S`. The `c * b` writers
  form `c` groups. Each group has one source version. Each of `n` readers selects a
  prefix of the `q` target keys of each writer.
  For `2 ≤ d`, `All.needsBits_groupBits` gives `All.groupBits K V S` bits.
- `needsBits_layers` gives `w * (m * m)` bits for `2 ≤ d`, `2 * (w * m) ≤ d`, `1 ≤ K`,
  `2 * (w * m) ≤ V` and `2 * m + m * m ≤ S`. All versions are on one key. In each of `w`
  rounds, `m * m` sessions select order edges between two lists of `m` versions.
- For `2 ≤ d` and `2 ≤ V`, `All.needsBits_partialTags` gives
  `All.partialTags (min d V) K V S` bits. The inputs use a part of the versions of each
  of `K / 4` source keys.

`All.extendedLower d K V S` is the maximum of `All.lowerBits d K V S`,
`All.layerBits (min d V) S`, `All.partialTags (min d V) K V S` and `All.groupBits K V S`.
For `2 ≤ d`, `2 ≤ V`, `1 ≤ K` and `1 ≤ S`, `All.needsBits_extended` gives this lower bound.

Let `D = min d V`. `All.Extended D K V S` holds exactly when `All.Covered D K V S` holds or
one of the following conditions holds.

- `K = 1 ∧ V ≤ 32 * D`.
- `4 ≤ K ∧ K ≤ S ∧ K * min V (K * D) ≤ 96 * S`.
- `12 ≤ K ∧ K ≤ S ∧ K * D ≤ 16 * S ∧ V ≤ 64 * K`.

Fix `d ≥ 2`. Let `1 ≤ S`, `1 ≤ K` and `2 ≤ V`. On the union `All.Extended D K V S`,
`All.monitors_extended` gives a `TightBits` comparison of `windowChecker d` with the lower
bound `All.extendedLower d K V S`, factor 450000 and additive term zero.
Let `G = All.extendedGrowth d K V S`. By `All.extendedGrowth_spec`, the window checker has
a code of at most `450000 * G` bits on this union. Each correct checker needs at least
`(G + 241) / 242` bits.

- For `K = 1`, `0 < k` and `S ≤ k * k`, `All.usesBits_lengths` gives a code of
  `(d + S + V) * Nat.clog 2 (V + 1) + 4 * (V * k) + 1` bits at each depth.
- For `K = 1`, `2 ≤ d ≤ V ≤ 32 * d` and `1 ≤ S`, `All.usesBits_layers` gives a code of
  `45000 * All.extendedLower d 1 V S` bits.
- For `2 ≤ d`, `1 ≤ V`, `4 ≤ K ≤ S` and `K * min V (K * d) ≤ 96 * S`,
  `All.usesBits_partialTags` gives a code of
  `450000 * max (All.lowerAt d K V S) (All.partialTags d K V S)` bits.
- For `12 ≤ K ≤ S`, `K * d ≤ 16 * S`, `V ≤ 64 * K` and `96 * S < K * V`,
  `All.usesBits_groups` gives a code of `450000 * All.groupBits K V S` bits.

At `D = 2`, the two earlier triples are in `All.Extended`. The triple `(51, 3264, 51)` is
in `All.Extended`. The triple `(51, 3265, 51)` is not.
For `windowChecker d` and the lower bound `All.extendedLower`, `monitors_extended` gives
the comparison on `All.Extended`. It gives no comparison with this lower bound outside
that predicate.
The open complement has portions in three ranges: `S ≤ K` with a large `S` and a large
`V / (K * D)`, session limits between `2 * K` and `2 * valueWriters D K V`, and one key
with `V > 32 * D`.

**A comparison with each correct checker.** Let `C` be a checker correct for CC on all of
`stale d`. Let `C` have a code of `b` bits on `All.Within d K V S`. The two statements
below have no condition on `d`, `K`, `V` or `S`.

- `usesBits_query_window` gives `queryChecker d` a code of `Query.windowBits d K V + b`
  bits on this class. `Query.windowBits d K V` is `K * min d V * Nat.clog 2 (V + 1)`.
- `usesBits_query_all` gives `queryChecker d` a code of
  `135 * b + (if 2 ≤ d ∧ K = 1 ∧ V = 1 ∧ S = 1 then 1 else 0)` bits on this class.

Thus the query checker is within factor 135 of each correct checker for all limits, with one
extra bit only for `2 ≤ d ∧ K = 1 ∧ V = 1 ∧ S = 1`. The statements compare codes of reached
states. They give no formula for the least number of bits. They give no bound on the stored
tree, the time or the work space of a step.

`OnlineChecker.WithinFactor C I A P c c'` is the name of this form of comparison for a
family of classes `P`. Let `D` monitor `I` on `A`. If `D` has a code of `b` bits on a
class `P i`, then `C` has a code of `c * b + c'` bits on `P i`.
The definition does not require that `C` is correct or that a code exists.
`TightBits.withinFactor` gives `WithinFactor` from each `TightBits` comparison, with the
same factor and additive term. If one checker correct on `A` has a code on `P i`,
`WithinFactor.exists_least` gives the least code size `m` of such checkers there and a
code of `c * m + c'` bits for `C`.
`WithinFactor.mono` permits a larger factor or additive term. `WithinFactor.reindex`
selects any subfamily of the index family.

- `query_guarantees_withinFactor d` gives correctness, `ExactRel` and `WithinFactor` with
  factor 135 and additive term 1 for `queryChecker d` on the classes `All.Within d K V S`,
  for all `K`, `V` and `S`.
- For `2 ≤ d`, `All.withinFactor_all d` gives factor 450000 and additive term zero for
  `windowChecker d` on the limits in `All.Limits d`. `All.withinFactor_extended d` gives
  the same factor on the limits in `All.ExtendedLimits d`.
- `SI.Front.withinFactor_all d` and `Optimal.SER.Window.withinFactor_all d` give factor
  2160 and additive term zero for the two checkers `allDepthChecker d` on `updateStale d`,
  for the limits in `SI.Front.RangeLimits`.

`SameWindow d l r` says that `l` and `r` have the same list of the last `d` versions for
each key. Two inputs in `stale d` admit the same continuations exactly when they have
`SameWindow` and the same set of versions for each key (`sameFutures_stale_iff`).
For two inputs in `stale d` with `SameWindow`, `run_query_eq_iff_of_window` gives equal
query states exactly when no common admissible continuation separates them at CC, at every
depth. `not_distinguishable_of_disjoint` shows that disjoint ordered windows give no
distinguishing continuation when both inputs satisfy the level.
The sets of older versions can differ. `Query.window_labels` gives labels of
`Query.windowBits d K V` bits that determine the windows on `All.Within d K V S`.
`OnlineChecker.usesBits_add_of_labels` combines such a label with the code of `C`.
For `d, V ≥ 2` and `K, S ≥ 1`, `windowBits_le` gives `Query.windowBits d K V ≤ 134 * b`.

- The one bit is necessary. `omitChecker` is correct for CC on `writerFirst`
  (`monitors_omit`) and has one state on `All.Within d 1 1 1` (`usesBits_omit`).
  For `2 ≤ d`, `queryChecker d` has two states on this class (`query_single_bit`).
- At depth two, `usesBits_query_two` gives a code of `2 * b` bits for `33 ≤ K ≤ S`,
  `40 ≤ K ∨ K < S` and `2 ≤ V ≤ 6 * K + 1`. For `K ≥ 51`, the limits `S = K` and
  `V = 6 * K + 1` are outside the union `All.Covered` (`outside_two`).
- On a smaller class the query checker can use more bits than a correct checker.
  `nameChecker s k` is correct for CC on `writerFirst` (`monitors_name`). It has one state
  on the inputs with one arrival that writes one value below `V` to key `k` in session `s`
  (`usesBits_name`). For `2 ≤ d`, each code of `queryChecker d` on these inputs has at least
  `Nat.clog 2 V` bits (`single_write_le`).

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

The original checkers are `SI.Front.checker` for SI and `Optimal.SER.Window.checker` for SER.
The definitions of bit counts belong to `SI.Front` unless a namespace is given.
Theorem names without a namespace apply in both `SI.Front` and `Optimal.SER.Window`.
Theorems with only the prefix `Pair` apply in both `SI.Front.Pair` and `Optimal.SER.Window.Pair`.

##### One formula for the bit bounds

Let `1 ≤ K`, `1 ≤ S` and `2 ≤ V`. These triples `(S, K, V)` form `SI.Front.RangeLimits`.
For `d ≥ 2`, each `rangeChecker d` uses bit tests at depth two and the original checker
at greater depths. For each level, `monitors_tightBits` gives correctness on `updateStale d`
and `TightBits` with lower bound `lowerBits d K V S`, factor 2160 and additive term zero.

Let `D = min d V`. The formula uses binary logarithms.

```
pathCost D K S =
  K * D * Nat.clog 2 (K + 1) + K * D * min K S +
  K * S * Nat.log 2 (K / S + 1) + S * (K + Nat.log 2 D)
nameCost d K V =
  K * min d V * (if d = 2 then Nat.clog 2 (Nat.clog 2 V + 3) else Nat.clog 2 (V + 1))
growth d K V S = pathCost (min d V) K S + nameCost d K V
```

The four terms of `pathCost` account for the key order, paths within groups of keys,
the times of reads and the session records, in that order. The third term is zero for
`K < S`. The term `nameCost` accounts for value tags at depth two and value names above
depth two. It grows as `K * log log V` at depth two and as `K * D * log V` above depth two.

For `d ≥ 2`, let `G = growth d K V S` and `L = lowerBits d K V S`.
Then `SI.Front.growth_bounds` gives `L ≤ G ≤ 563 * L`.
For each level, `growth_spec` gives three results. The theorem
`Optimal.SER.Window.growth_spec_si_ser` gives them together for SI and SER.

- The selected `rangeChecker d` is correct for its level on all of `Admissible.updateStale d`.
- Its states on `SI.Within d K V S` have an injective code of at most `2160 * G` bits.
- Each checker correct for that level on the full admissible set needs at least
  `(G + 562) / 563` bits on that class. This is `G / 563` rounded up.

For every depth, take `L = allDepthLower d K V S` and `G = allDepthGrowth d K V S`.
Both are zero for `d ≤ 1`. For `d ≥ 2`, they equal `lowerBits d K V S` and `growth d K V S`,
respectively. Then `SI.Front.growth_bounds_all` gives `L ≤ G ≤ 563 * L`.
For `allDepthChecker d`, `monitors_tightBits_all` gives the lower bound `L`, factor 2160
and additive term zero.

For each level, `growth_spec_all` gives the three results above for `allDepthChecker d`
with this `G`. The theorem `Optimal.SER.Window.growth_spec_all_si_ser` gives them together
for SI and SER at every depth. The bounds compare bit counts up to constant factors.
They do not establish equality of the two state counts for `d ≥ 2`.

##### The original checkers

The SER upper bounds use the code of the SI front checker.
After each arrival, `Optimal.SER.Window.expand` inserts a transaction in the same session.
It repeats the external reads of keys that the arrival does not write.
The expansion preserves `SI.Within d K V S` (`Optimal.SER.Window.within_expand`).
On `updateStale d`, the expanded history satisfies SI exactly when the original history
satisfies SER (`Optimal.SER.Window.sat_expand_iff`).

On each `SI.Within d K V S`, the SER window checker reaches at most as many states as
the SI front checker (`Optimal.SER.Window.ncard_le_front`).
Each `UsesBits` bound for the SI front checker there also holds for the SER checker
(`Optimal.SER.Window.usesBits_of_front`).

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

**Limits on product bounds.** Let `B = K * ((S - 1) * Nat.log 2 d)` and assume
`countExtra d K V < S - 1`. Both results concern the bits on `SI.Within d K V S` for
checkers correct on all of `updateStale d` at the specified level.

- `not_needsBits_product` excludes `B` as a lower bound when `sessionBits d K < K * Nat.log 2 d`.
- `not_needsBits_scaled` excludes even `B / c` when `1 ≤ c`, `8 * c ≤ K` and
  `8 * c ≤ Nat.log 2 d`.

##### Few sessions

**Schedules.** Each `SI.Front.Schedule` has one transaction per session per round.
Each valid schedule satisfies SER (`Optimal.SER.Window.sat_schedule`).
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
For `2 ≤ d`, `2 ≤ V` and `1 ≤ S ≤ K`, `needsBits_few_min` gives the lower bound
`fewBits D K S`.

**Chains of writers.** Let `0 < L` and `K * d ≤ S * L`.
For inputs with `Optimal.NamesBelow S K V`, `SI.Front.exists_placed` assigns the writers of
window cells to at most `2 * S` chains. Each chain has at most `L` positions.

`SI.Front.ChainCode` records the window values and chain positions.
For each session and reader group, it records one cut per source chain.
A set of positions encodes the cuts for each pair of chains.
For each original checker, `usesBits_chains` gives a code of `chainBits d K V S L` bits
on `SI.Within d K V S`.

- For `2 ≤ d` and `1 ≤ S ≤ K`, `usesBits_few` gives a code of
  `K * d * Nat.clog 2 (V + 1) + 1807 * fewBits d K S` bits for every `V`.
- If also `2 ≤ V`, `usesBits_few_min` gives a code of
  `K * D * Nat.clog 2 (V + 1) + 1807 * fewBits D K S` bits.

**A limit on the cost of one value.** Fix `d ≥ 2` and `M`.
`SI.Front.FewLimits d M` requires `1 ≤ S ≤ K`, `2 ≤ V` and
`Nat.clog 2 (V + 1) ≤ M * (Nat.clog 2 (D + 1) + Nat.clog 2 (K + 1) + S)`.
On all triples in `SI.Front.FewLimits d M`, `tightBits_few` gives the lower bound `fewBits D K S`,
the factor `1807 + 69 * M` and no additive term.
For `M ≥ 1`, the condition on the cost holds for every `2 ≤ V ≤ d`.

##### Depth three or more

**Value names.** For `3 ≤ d ≤ V` and `1 ≤ S`, `needsBits_letters` and `usesBits_code`
show that the name cost grows as `K * d * log V`.
The proof uses one session to write rows of values before and after a common row.
Two reads in an unused session test the order of a value and the value in the common row.
`SI.Front.two_codes` bounds the number of tables from two successive codes.
For `q * (a + 2) < V` and `2 * q + 1 ≤ d`, `values_card` applies this count to a code of
`b` bits for each correct checker. It gives
`(a + 1) ^ (K * q) ≤ (2 ^ b * (K * q + 1) ^ (K * q)) * 2 ^ b`.

Let `N = K * d * Nat.clog 2 (V + 1)`. In `SI.Front.usesBits_code`, the term for values
is `N` bits. For each code of `b` bits for a correct checker,
`window_le_bits` gives `N ≤ 353 * b`. Thus `needsBits_letters`
gives the lower bound `letterBits d K V = (N + 352) / 353` bits.
This lower bound does not require `S ≤ K`.

**Groups of ranks.** For all limits, `usesBits_bands` gives a code of `bandBits d K V S` bits
for each original checker. On success the SI code records the windows, the columns and
a set of positions for each ordered pair of keys. These sets give the groups of ranks.
For a differentiated history with writer chains and names below the limits,
two records per session and the group numbers identify the sources that reach each session
(`SI.Front.band_session`). Only the cost of the windows depends on `V`.

**Key and session limits.** Let `3 ≤ d`, `1 ≤ K`, `1 ≤ S`, `2 ≤ V` and `D = min d V`.
Both lower bounds include `letterBits D K V`.

- For `S ≤ K`, `rangeBits d K V S` is the maximum of this term and `fewBits D K S`.
  With this lower bound, `tightBits_range` gives factor 2160 and additive term zero.
  `Optimal.SER.Window.usesBits_range` gives the SER upper bound separately.
- For `K ≤ S`, `manyBits d K V S` is the maximum of this term and `jointBits D K S`.
  `needsBits_many` gives this lower bound. `usesBits_many` gives a code of at most
  `536 * manyBits d K V S` bits.

`frontLower d K V S` selects `rangeBits d K V S` for `S ≤ K` and `manyBits d K V S` for `K < S`.
At these depths, `lowerBits d K V S` equals `frontLower d K V S`.
`tightBits_all` combines the two ranges and gives the front checker factor 2160 with
additive term zero for every `1 ≤ K`, `1 ≤ S` and `2 ≤ V`.
The earlier joint comparisons give factor 61 when `V = d` and `K ≤ S`, and factor
`valueFactor M * 61` when `V - 1 ≤ M * (d - 1)` and `K ≤ S`.
`tightBits_proportional` extends the latter to `K ≤ C * S` with factor
`C ^ 2 * (valueFactor M * 61)`. The ratio of `V - 1` to `d - 1` is unrestricted by
`tightBits_all` at depths at least three.

##### Depth two

`SI.Front.Pair.pairChecker` keeps the lags of the front checker.
For a window with one value it keeps only the length.
For two values it keeps a bit position where they differ and the bit of the newer value.
This tag determines the lag of each admissible read.
On `updateStale 2`, both SI checkers reject the same inputs.
On success the checker with bit tests gives the result of `SI.Front.Pair.pack` on the front
state (`SI.Front.Pair.run`).

`Optimal.SER.Window.Pair.pairChecker` takes two steps of the SI checker with bit tests
per arrival. On every input it gives the SI result on the expansion
(`Optimal.SER.Window.Pair.run_expand`).
On `updateStale 2`, `Optimal.SER.Window.Pair.toFront` maps a successful SER window state
to the SI front state on the expansion (`Optimal.SER.Window.Pair.run_front`).
`Optimal.SER.Window.Pair.pack` maps the same SER window state to the SER state with bit
tests (`Optimal.SER.Window.Pair.run`). Both run equalities preserve rejection.

On `SI.Within 2 K V S`, `Optimal.SER.Window.Pair.usesBits_of_pair` transfers each
`UsesBits` bound from the SI checker with bit tests to the SER checker with bit tests.

For `1 ≤ S` and `2 ≤ V`, `Pair.needsBits_tags` and `Pair.usesBits` show that the value
cost grows as `K * log log V`.
The lower bound uses pairs of transactions in session 0.
In `SI.Front.Pair.duo i x y`, the first writes `x` to key `i`. The second reads `x`
and writes `y` to that key. The set `SI.Front.Pair.tails V i n` contains all lists of
zero to `n` such pairs on consecutive keys starting at `i`. Each pair uses distinct
values below `V`. The SER definitions `Optimal.SER.Window.Pair.duo` and
`Optimal.SER.Window.Pair.tails` use these SI definitions. The proof applies
`SI.Front.Pair.hit_all` to sets of states that the checker can reach after such extensions.

Let `T = K * 2 * Nat.clog 2 (Nat.clog 2 V + 3)`.
For each level, `Pair.needsBits_tags` gives the lower bound
`SI.Front.Pair.tagBits K V = (T + 72) / 73` bits on `SI.Within 2 K V S`.
It applies to each checker correct for the level on all of `updateStale 2`.

- For all limits, `Pair.usesBits` gives a code of
  `SI.Front.Pair.pairBits K V S = T + (S + 3 * K) * K + 1` bits.
  By `Pair.not_needsBits`, no larger lower bound holds for all checkers correct for
  the level on `updateStale 2`.
- For `1 ≤ S ≤ K`, `Pair.usesBits_few` gives a code of `T + 1807 * SI.Front.fewBits 2 K S` bits.

`lowerBits 2 K V S` equals `SI.Front.Pair.lowerBits K V S`. It takes the maximum of
`SI.Front.Pair.tagBits K V` and a bound that depends on `S`. That bound is `fewBits 2 K S`
for `S ≤ K` and `jointBits 2 K S` for `K < S`.
`Pair.tightBits_pair` compares `Pair.pairChecker` on the triples `(S, K, V)` in
`SI.Front.RangeLimits`. The theorem leaves `SI.Front.checker` outside this comparison.
For `1 ≤ S`, `1 ≤ K` and `2 ≤ V`, each gives this lower bound on `SI.Within 2 K V S`.
Its `Pair.pairChecker` has a code of at most `1880 * SI.Front.Pair.lowerBits K V S` bits
on that class. The additive term is zero.
For fixed positive `K` and `S`, `SI.Front.not_tightBits_two` excludes every constant
factor and additive term for the original front checker as `V` ranges over `V ≥ 2`.
The corresponding SER theorem is `Optimal.SER.Window.not_tightBits_two` for its original
window checker. `Optimal.SER.Window.Pair.tightBits_pair` gives factor 1880 for the SER
checker with bit tests.

**Cost of keeping the names.** Both original checkers keep the value names.
For `1 ≤ d` and `1 ≤ S`, one transaction can write any row of `K` values below `V`.
By `front_values_card`, a code of `b` bits for either original checker on `SI.Within d K V S`
must satisfy `V ^ K ≤ 2 ^ b`.

At depth two, fix `1 ≤ K` and any `S`. For all sufficiently large `V`,
`not_needsBits_letters_two` excludes `letterBits 2 K V` as a universal lower bound.
For `1 ≤ S`, fix any constants `c` and `c'`. For all sufficiently large `V`, `front_gap`
excludes a code of `c * SI.Front.Pair.pairBits K V S + c'` bits for the original checker.

Fix positive `K` and `S` and let `V` range over all `V ≥ 2`.
For each original checker, `not_tightBits_two` excludes any constant factor and additive term
for a comparison with any lower bound on `SI.Within 2 K V S`.
The lower bound must apply to all checkers correct for the level on `updateStale 2`.

##### Depths zero and one

At these depths, the following input conditions and verdicts apply to all six levels.

- By `SI.Front.updateStale_zero_iff`, `updateStale 0` requires exactly three conditions.
  Each transaction is internally consistent. No transaction has an external read.
  No two arrivals write the same key. Two such inputs admit the same continuations
  exactly when the same keys have writers (`SI.Front.sameFutures_zero_iff`).
- By `SI.Front.updateStale_one_iff`, an input belongs to `updateStale 1` exactly when it
  satisfies `noBlindOverwrite` and each external read returns the latest value of its key
  before the arrival.
  Two such inputs admit the same continuations exactly when each key has the same
  latest value, if any, and the same set of versions (`SI.Front.sameFutures_one_iff`).

The read and update probes are `SI.Front.readProbe` and `SI.Front.updateProbe`.
For any `d > 0`, two inputs in `updateStale d` with the same admissible continuations
have the same set of versions for each key, including those outside the window
(`SI.Front.written_iff`).

For `d ≤ 1`, every input in `updateStale d` satisfies each level (`SI.Front.sat_small`).
No common admissible continuation distinguishes any pair (`SI.Front.not_distinguishable_small`).
`SI.Front.unitChecker` always accepts. It is correct for each level on all of `updateStale d`
(`SI.Front.monitors_unit`). Its one state needs zero bits on any class (`SI.Front.usesBits_unit`).
For every class and level, `SI.Front.needsBits_small_iff` gives
`NeedsBits I (Admissible.updateStale d) P b` exactly when `b = 0`.

**Original SI and SER states.** For `d ≤ 1`, two inputs in `updateStale d` reach equal SER
window states exactly when they reach equal SI front states
(`Optimal.SER.Window.run_eq_iff_front_small`).
The state counts on `SI.Within d K V S` agree for all name limits
(`Optimal.SER.Window.ncard_eq_front_small`).

- At depth zero each original checker reaches one state
  (`SI.Front.ncard_front_zero`, `Optimal.SER.Window.ncard_window_zero`).
  Zero bits suffice on all of `updateStale 0`
  (`SI.Front.usesBits_front_zero`, `Optimal.SER.Window.usesBits_window_zero`).
- At depth one each reaches one state for `S = 0` and exactly `(V + 1) ^ K` states for
  `1 ≤ S` (`SI.Front.ncard_front_one`, `Optimal.SER.Window.ncard_window_one`).
  For `1 ≤ S`, a code of `b` bits exists exactly when `Nat.clog 2 ((V + 1) ^ K) ≤ b`
  (`SI.Front.usesBits_front_one_iff`, `Optimal.SER.Window.usesBits_window_one_iff`).
- At depth one, fix positive `K` and `S` and vary `V` over all `V ≥ 2`.
  `SI.Front.not_tightBits_one` and `Optimal.SER.Window.not_tightBits_one` exclude
  `TightBits` for the original checkers for every lower bound, factor and additive term.

#### Blind overwrites

`Admissible.stale d` requires `writerFirst` and arrival staleness at most `d`.
It permits a transaction to overwrite a key without a read of that key.
On `stale 1`, `SI.Front.unitChecker` is correct at every level
(`Staleness.trivial_monitors_stale_one`).

Let `d ≥ 2`. Suppose a class contains `Forget.twoWrites 0 1`, `Forget.twoWrites 2 3` and
`Forget.twoWrites 1 0`. At each level, no checker correct on all of `stale d` is exact on
this class (`OnlineChecker.not_exact_stale`). All three inputs belong to `stale d`.

Unqualified theorem names below belong to `Optimal.Blind`.

**Two examples at depth two.** In `reverseOrder`, session 0 writes 0 to key 0.
Session 1 writes 1 to that key and then reads 0. By `reverseOrder_spec`, this input
belongs to `stale 2` with `Optimal.NamesBelow 2 1 2` and has a blind overwrite.
`Reference.search` accepts it for SI and SER. Both `SI.Front.allDepthChecker 2` and
`Optimal.SER.Window.allDepthChecker 2` reject it.

The two inputs `expired false` and `expired true` differ in a read of value 0.
Both belong to `stale 2` with `Optimal.NamesBelow 2 1 3` and satisfy SER.
The window for key 0 contains 2 and 1, newest first. Both inputs admit `expiredProbe`
(`expired_spec`). By `expired_states`, they admit the same continuations and reach
the same state of `Optimal.CC.Window.windowChecker 2`. Hence `Optimal.CC.Window.run_query`
also gives equal query states. Each checker correct for SI or SER on all of `stale 2`
reaches different states on these inputs.

**Lower bounds.** Count states on `stale d` with `Optimal.NamesBelow S K V`.
Each bound requires correctness for the given level on all of `stale d`.

- For each level from RA through SER, let `2 ≤ d` and `1 ≤ S`.
  Session 0 writes two rows that differ at every key. It then reads either value of
  one key. The input belongs to `stale d`. It satisfies the level exactly when the
  read returns the value in the second row (`row_probe`).
  For `1 ≤ K` and every `V`, `needsBits_values` gives the lower bound
  `(Nat.clog 2 V + 1) / 2` bits. For any `K`, if `a + 2 ≤ V`, each code of `b` bits satisfies
  `(a + 1) ^ K ≤ (2 ^ b * (K + 1) ^ K) * 2 ^ b` (`rows_card`).
  `needsBits_rows` then gives the lower bound
  `(Nat.clog 2 ((a + 1) ^ K) - Nat.clog 2 ((K + 1) ^ K) + 1) / 2` bits.
- Fix positive `K` and `S` and constants `c` and `c'`. By `growth_gap`, some `N ≥ 2`
  works for all `V ≥ N` and all levels from RA through SER. No checker correct for
  such a level on all of `stale 2` has a code of `c * SI.Front.allDepthGrowth 2 K V S + c'`
  bits on the inputs there with `Optimal.NamesBelow S K V`.
- For each level from CC through SER, assume `2 * m ≤ K`, `w + 1 ≤ d`, `w ≤ V`,
  `1 ≤ n ≤ V`, `n * q ≤ m * w` and `1 ≤ S`. Then `needsBits_joint` gives the lower bound
  `Nat.clog 2 ((q + 1) ^ (m * n))` bits. For positive `m` and `w`, session 0 writes
  `m * w` source versions. For each of `m` target keys and `n` values, the input selects
  one of `q` source writers or omits the write. The input satisfies SER and belongs to
  `stale (w + 1)` with `Optimal.NamesBelow 1 (2 * m) V` (`joint_spec`).
  The probe uses sessions 1, 2 and 3. The extension belongs to `stale (w + 1)`.
  It satisfies the level exactly when the source writer omitted the target key
  (`joint_probe_level`). The proof uses
  `sat_diagonal` to show that the extension then satisfies SER.

**A checker for all writer-first inputs.** `checker I` keeps five finite tables.
One table gives a set of versions for each session. Each transaction adds all its external
reads and the last write for each key it writes. The other four tables record
relations on versions (`Tracks`, `tracks_run`).

The verdict searches for ranks of the written versions that pass the four tests of
`State.Valid`. It uses the SER tests for `I = .ser` and the SI tests otherwise.
For SI and SER, `monitors_writerFirst` proves correctness on all of `Admissible.writerFirst`.
Thus `monitors` gives correctness on `stale d` for every `d`. The step and the verdict do
not use `d`.

On all inputs with `Optimal.NamesBelow S K V`, `usesBits_names` gives a code of
`bits K V S = S * (K * V) + 4 * (K * V) ^ 2` bits. On `stale d` with these limits,
`usesBits_upper` gives `upper d K V S = min (bits K V S) (compactBits d K V S)` bits.
Here `compactBits d K V S` is `S * (K * V) + 3 * (S * (K * V)) * Nat.clog 2 (K * V + 2)`
plus `(1 + min d V) * (K * V * K) * Nat.clog 2 (V + 1)`.

For SI and SER, let `2 ≤ d`, `1 ≤ K`, `2 ≤ V` and `1 ≤ S`. Then `bounds` gives correctness
on all of `stale d` and the code of `upper d K V S` bits under the name limits.
Each checker correct for the level on all of `stale d` needs at least `lower d K V S`
bits under those limits. This lower bound is the maximum of five numbers.

- `SI.Front.allDepthLower d K V S`.
- `jointBits d K V`.
- The bound of `needsBits_values`.
- The bound of `needsBits_rows` for `a = V - 2`.
- `K * min d V * Nat.clog 2 (V + 1)` divided by `c` and rounded up (`window_le_bits`).
  The factor `c` is 73 for `min d V = 2` and 353 otherwise.

For fixed `d`, `K` and `S`, `lower` grows as `log V` and `upper` grows as `V * log V`.

- Fix `d ≥ 2`, `S ≥ 1` and constants `c` and `c'`. By `joint_gap`, some `N ≥ 2` works for
  all `V ≥ N` and all levels from CC through SER. No checker correct for such a level on
  all of `stale d` has a code of `c * SI.Front.allDepthGrowth d (2 * V) V S + c'` bits on
  the inputs there with `Optimal.NamesBelow S (2 * V) V`.
- For CC through SER, let `d`, `K` and `S` be positive. Count states on `stale d` with
  `Optimal.NamesBelow S K V`. Each checker correct on all of `Admissible.writerFirst` needs
  at least `Nat.clog 2 ((Nat.factorial V) ^ K)` bits there (`writerFirst_bits`).
  For SI and SER, `checker_bits` gives this lower bound for each code of `checker I`.

**A linear lower bound and a linear code.** Let `f` and `g` be bit vectors of length `n`.
`Slots.input f` has `n + 1` transactions in session 0. Transaction 0 writes value 0 to keys
0 to 3. For `i < n`, transaction `i + 1` reads value `i` from two of the keys 0, 1 and 2.
It then writes value `i + 1` to all three keys. For `n > 0`, transaction `n` also writes key 3.

The vector `f` selects the key that transaction `i + 1` omits from its reads.
This is the key of gap `i`. Successive gaps have different keys.
The input belongs to `stale 1`, has `Optimal.NamesBelow 1 4 (n + 1)` and satisfies SER
(`Slots.input_spec`). All vectors of length `n` give the same version lists (`Slots.versions_eq`).

`Slots.probe g` has `n` transactions in session 1. Transaction `i` reads value 0 of key 3
and writes a new value to the key of gap `i` of `g`. For `n > 0`, the last also writes key 3.
The extension belongs to `stale 2` (`Slots.stale_probe`). In an SI commit order, probe
transaction `i` must come between transactions `i` and `i + 1` of session 0.
For SI and SER, the extension satisfies the level exactly when `f = g` (`Slots.probe_iff`).

- Let `2 ≤ d`. By `Slots.states`, `Slots.input f` and `Slots.input g` admit the same
  continuations in `stale d`.
  They give the same state of `Optimal.CC.Window.windowChecker d`. Each checker correct for
  SI or SER on all of `stale d` reaches equal states exactly when `f = g`.
- For SI and SER, let `2 ≤ d`, `4 ≤ K`, `1 ≤ V` and `1 ≤ S`. By `needsBits_slots`, each
  checker correct on all of `stale d` needs at least `V - 1` bits there with
  `Optimal.NamesBelow S K V`. Fix `d`, `K`, `S` and constants `c` and `c'`.
  By `slots_gap`, some `N ≥ 2` works for both levels. For every `V ≥ N`, no such checker
  has a code of `c * Nat.clog 2 (V + 1) + c'` bits on this class.
- `Lag.checker d I` keeps the values of the last `d` versions of each key.
  Its five tables use keys and lags, even for versions outside the window.
  Each arrival increases the lag of each older version of the keys it writes by one.
  A key with two writes in one arrival counts one time.
  On `stale d`, `Lag.run_spec` gives an injection that preserves keys and maps each
  window version to its key and lag. It maps the tables of `checker I` to those of
  `Lag.checker d I`. For SI and SER, `Lag.monitors` proves correctness on all of `stale d`
  at every depth.
- For all limits, `Lag.usesBits` gives a code of `Lag.bits d K V S` bits on `stale d` with
  `Optimal.NamesBelow S K V`. With `D = K * d` and `B = S * D + D * D`, this is
  `K * V * d + (B + S + D + K + 1) * (K * V) + B`.
- For SI and SER, let `2 ≤ d`, `4 ≤ K`, `2 ≤ V` and `1 ≤ S`. `Lag.linear_bounds` gives
  correctness, this code and the lower bound `max (lower d K V S) (V - 1)`.
- For SI and SER, fix `2 ≤ d`, `4 ≤ K` and `1 ≤ S`. `Lag.monitors_tightBits` gives
  correctness and a `TightBits` statement over the limits `V ≥ 2`. The lower bound is
  `V - 1`. The factor is `K * (d + B + S + D + K + 1)`. The additive term is
  `Lag.bits d K 1 S`.

**Lower bounds that grow with the keys.** Two more families use session 0 for the input
and session 1 for the probe.

`Wide.input f` takes a matrix `f` of bits for `m` data keys and `n` rows. It uses the keys
below `m + 3`: the data keys, the two keys `m` and `m + 1`, and the marker `m + 2`.
Transaction 0 writes value 0 to all these keys. Row `i` writes value `i + 1` to all keys
below `m + 2`. It reads value `i` from each of these keys that is not free in the row.
Data key `k` is free in row `i` when `f k i` is true. Of the keys `m` and `m + 1`, only
`m + i % 2` is free. The last row also writes the marker. The input belongs to `stale 1`,
has `Optimal.NamesBelow 1 (m + 3) (n + 1)` and satisfies SER (`Wide.input_spec`).

`Wide.probe g` has `n` transactions. Transaction `i` reads value 0 of the marker and writes
a new value to each key below `m + 2` that is free for `g` in row `i`. The last also writes
the marker. The extension belongs to `stale 2` (`Wide.stale_probe`). For SI and SER, it
satisfies the level exactly when each true bit of `g` is true in `f` (`Wide.probe_iff`).

`Schedule.input f` uses `m` data keys, the `m` keys from `m` to `2 * m - 1` and the marker
`2 * m`. Transaction 0 writes value 0 to all these keys. Then come `n` rounds of `m`
positions. In round `r`, data key `k` has the position `f k r` and key `m + j` has the
position `j`. For each position, one transaction reads the
last value of the keys at this position and writes the next value. A second transaction
overwrites these keys without a read. A last transaction reads all keys below `2 * m`.
It writes these keys and the marker. For `0 < m`, the input belongs to `stale 1`, has
`Optimal.NamesBelow 1 (2 * m + 1) (2 * n + 2)` and satisfies SER (`Schedule.input_spec`).

`Schedule.probe g` has `n * m` transactions. Each reads value 0 of the marker and writes a
new value to the keys that `g` gives to its position. The last also writes the marker.
For `0 < m`, the extension belongs to `stale 2` (`Schedule.stale_probe`). For `2 ≤ m`, SI
or SER holds for the extension exactly when `f = g` (`Schedule.probe_iff`).

- For SI and SER, let `2 ≤ d`, `4 ≤ K`, `2 ≤ V` and `1 ≤ S`. By `needsBits_wide`, each
  checker correct on all of `stale d` needs at least `(K - 3) * (V - 1)` bits there with
  `Optimal.NamesBelow S K V`.
- For SI and SER, let `2 ≤ d`, `2 ≤ m`, `2 * m + 1 ≤ K`, `2 * n + 2 ≤ V` and `1 ≤ S`.
  `needsBits_schedule` gives the lower bound `Nat.clog 2 (m ^ (m * n))` bits
  for the same checkers and class.
- For all limits, `Lag.usesBits_packed` gives the lag checker a code of
  `Lag.packedBits d K V S` bits on this class. Let `D = K * d` and
  `B' = Lag.blockBits D S = min (S * D + D * D) (2 * (S * D) * Nat.clog 2 (D + 1))`.
  The code has `K * V * d + (B' + Nat.clog 2 S + D + K + 1) * (K * V) + B'` bits.
  It is at most `Lag.bits d K V S` (`Lag.packedBits_le_bits`).
- For SI and SER, let `2 ≤ d`, `4 ≤ K`, `2 ≤ V` and `1 ≤ S`, and let
  `W = (K - 3) * (V - 1)`. `Lag.wide_bounds` gives correctness, this code, the lower
  bound `max (lower d K V S) W` and
  `Lag.packedBits d K V S ≤ 8 * (d + B' + Nat.clog 2 S + D + K + 1) * W + B'`.
- For SI and SER, let `2 ≤ d`, `5 ≤ K`, `4 ≤ V` and `1 ≤ S`. Let `m = (K - 1) / 2`,
  `n = (V - 2) / 2` and `L = Nat.clog 2 (m ^ (m * n))`. `Lag.schedule_bounds` gives
  correctness, this code, the lower bound `L` and
  `Lag.packedBits d K V S ≤ 15 * (S * (K * d)) * (13 + 4 * Nat.clog 2 (3 * d + 1)) * L`.
- `Lag.table_bits` bounds the lag checker alone, for each level parameter. Let `1 ≤ d`,
  `1 ≤ S`, `2 ≤ V` and `m + q ≤ K`. Each code of `Lag.checker d I` on `stale d`
  with `Optimal.NamesBelow S K V` has at least `q * (V - 1) * (m + S)` bits.
  This result is not a lower bound for other correct checkers.

Thus for fixed `d ≥ 2`, `K ≥ 4` and `S ≥ 1`, `Lag.packedBits` is linear in `V` and the
lower bound is at least `V - 1`.
The factor between the code and the lower bound depends on `d`, `K` and `S`.
For `K ≥ 5` and `V ≥ 4`, `Lag.schedule_bounds` gives a code and a lower bound with the
factor `15 * S * K * d * (13 + 4 * Nat.clog 2 (3 * d + 1))`.
For `d ≥ 2`, `K ≥ 3`, `S ≥ 2` and `V ≥ 2`, `Narrow.needsBits_narrow` gives the lower bound
`V - 1` (see the paragraph on three keys). For fixed `d ≥ 2`, `K ≥ 3` and `S ≥ 2`,
`Lag.monitors_tightBits_narrow` states the comparison with the lag code as `TightBits`
over the limits `V ≥ 2`. The factor and the additive term are those of
`Lag.monitors_tightBits`.
For fixed `d ≥ 2`, the other limits are `K ≤ 2` with `S ≥ 1`, and `K = 3` with `S = 1`.
There the window term in `lower` grows as `Nat.clog 2 (V + 1)`. The lag code is linear in
`V`. No theorem gives matching bounds in this range.
For `1 ≤ K` and `V ≥ 2`, `Lag.table_bits` with `q = 1` and `m = K - 1` shows that
each code of the lag checker has at least `(V - 1) * (K - 1 + S)` bits there.
Neither checker has a bound on the time or work space of a step or verdict.

**A linear lower bound with three keys.** `Narrow.input f` uses the keys 0, 1 and 2.
Session 0 writes value 0 to the three keys. Session 1 then reads value 0 of key 0.
The `n` rows of session 0 follow: they are the rows of `Slots.input f` without the write
to key 3. The input belongs to `stale 1`, has `Optimal.NamesBelow 2 3 (n + 1)` and
satisfies SER (`Narrow.input_spec`).

Let `c` be the key of the last gap of `g`. `Narrow.probe g` starts with a transaction of
session 0 that reads the last value of `c` and writes a new value to `c`. Then, for each
`i < n`, session 1 writes a new value to the key of gap `i` of `g`. After each of these
writes except the last, session 0 reads the value that it wrote to `c` last and writes a
new value to `c`. At the end, session 1 reads the last value that session 0 wrote to `c`.
Let `n ≥ 1`. The probe writes only values `n + 1` and above; the value limit of the input
is `n + 1`. Its first transaction reads value `n`, which the last row wrote. The
extension belongs to `stale 2` (`Narrow.stale_probe`). For SI and SER, it then satisfies
the level exactly when `f = g` (`Narrow.probe_iff`).

For SI and SER, let `2 ≤ d`, `3 ≤ K`, `2 ≤ V` and `2 ≤ S`. By `Narrow.needsBits_narrow`,
each checker correct on all of `stale d` needs at least `V - 1` bits on the inputs of
`stale d` with `Optimal.NamesBelow S K V`.

**The checker with lags is not exact.** `ExactLimit.mid` has two transactions of
session 0: a writer of value 0 to key 0, then an empty transaction. `ExactLimit.right`
has the same writer, then a transaction of session 0 that reads this value.
Let `1 ≤ d`. The two inputs belong to `stale d` and admit the same continuations there
(`ExactLimit.same_futures`). `Lag.checker d I` reaches different states after them
(`ExactLimit.lag_run_ne`). For SI and SER, the two inputs satisfy the level, and no
continuation that is admissible after the two inputs gives different results
(`ExactLimit.not_distinguishable`). Thus for SI and SER, `Lag.checker d I` is not
`ExactRel` and not `Exact` on `stale d` (`ExactLimit.not_exactRel`, `ExactLimit.not_exact`).
The checker keeps a difference between inputs that no continuation can show.

**A checker that is not executable.** `Optimal.Canonical.Rel I A l r` says that `l` and
`r` admit the same continuations under `A` and that each such continuation gives the
same result for `I` after `l` and after `r`. The states of
`Optimal.Canonical.checker I A` are the classes of this relation. The definition is
`noncomputable`: this checker is not an algorithm. The statements show only that such a
checker exists. They hold for each level `I` and each set `A`.

- `Optimal.Canonical.monitors` gives correctness on `A`. `Optimal.Canonical.exactRel`
  gives `ExactRel` on each class of inputs.
- `Optimal.Canonical.run_eq_of_run_eq`: let two inputs admit the same continuations. If
  a checker correct for `I` on `A` has one state after the two inputs, then
  `Optimal.Canonical.checker I A` has one state after them.
- `Optimal.Canonical.usesBits_labels`: let a label of `f` bits determine the admissible
  continuations of the inputs in `Q`, and let a checker correct for `I` on `A` have a code
  of `b` bits on `Q`. Then `Optimal.Canonical.checker I A` has a code of `f + b` bits on `Q`.

For SI and SER, let `2 ≤ d`, `1 ≤ S`, `4 ≤ K` and `2 ≤ V`.
`Optimal.Blind.Canonical.withinFactor` gives `WithinFactor` with factor 362 and additive
term zero for `Optimal.Canonical.checker I (Admissible.stale d)` on `stale d` with
`Optimal.NamesBelow S K V`. The label has `K * V` bits for the sets of versions and
`Query.windowBits d K V` bits for the windows. `needsBits_wide` and `window_le_bits`
compare these bits with the code of a correct checker.
`Optimal.Blind.Canonical.withinFactor_narrow` gives the same factor and additive term for
`2 ≤ d`, `2 ≤ S`, `3 ≤ K` and `2 ≤ V`. For `K = 3` it uses `Narrow.needsBits_narrow` in
place of `needsBits_wide`.
Thus for four or more keys, and for three keys with two or more sessions, a checker
exists whose code is within one constant factor of the code of each correct checker.
No theorem gives an executable checker with this property. For `K ≤ 2`, and for `K = 3`
with `S = 1`, no theorem states this comparison.

On `Admissible.updateStale d`, fix `K ≥ 1`, `S ≥ 1` and `d ≥ 2`.
The SI and SER bounds for `V ≥ 2` grow as `log log V` at depth two and as `log V` at greater
depths (`Optimal.SER.Window.growth_spec_all_si_ser`).

#### Bounds with fixed limits

For `Optimal.CC.Window.windowChecker`, `SI.Front.checker` and `Optimal.SER.Window.checker`,
`tightBits` varies `S` and fixes `d`, `K` and `V` with `1 ≤ K` and `d ≤ V`.
The lower bound `(S - 1) * Nat.log 2 d` is zero for `S ≤ 1` or `d ≤ 1`.
The factor is `K * d * (K + 1)` for CC and `2 * K` for SI and SER.
Each checker uses its own additive term `extraBits d K V`.
The CC bound also holds for `projectChecker d`, `shieldChecker d` and `queryChecker d`.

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
