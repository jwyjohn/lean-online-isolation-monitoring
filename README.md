# IsolationMonitoring

`IsolationMonitoring` is a Lean 4 framework for black-box isolation checking of databases.
A black-box checker gets only the operations that the clients see. It decides if the history
of these operations satisfies an isolation level.

The framework gives the common vocabulary for machine-checked work on this problem:

- the data model: operations, transactions, sessions, histories, streams;
- the isolation levels RC, RA, CC, PC, SI, and SER, with their main theorems;
- a database model, with a serial database as the reference system;
- the specifications of offline and online checkers, with verified reference checkers;
- tools for time and space complexity.

Later tasks use the framework to state and prove specific claims. The framework has no `sorry`
and no new axiom.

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

| Directory | Contents |
|---|---|
| `IsolationMonitoring/Foundations` | Relations, acyclicity, linear extension, finite relations, chains, list orders |
| `IsolationMonitoring/Model` | Operations, transactions, histories, abstract histories, streams |
| `IsolationMonitoring/Isolation` | Axioms, levels, hierarchy, saturation, restriction, finite search |
| `IsolationMonitoring/Database` | Stores, serial execution, database systems |
| `IsolationMonitoring/Checker` | Offline and online checkers, conversions, reference checkers |
| `IsolationMonitoring/Machine` | Cost model, online algorithms with costs, rerun baseline, query programs, space |
| `IsolationMonitoring/Complexity` | Size parameters and bounds |
| `IsolationMonitoring/Examples` | Anomaly histories and the strictness of the hierarchy |
| `IsolationMonitoring/Targets.lean` | Open claims |
| `IsolationMonitoringTest` | Executable checks and the axiom audit |

Each file starts with a docstring that lists its main definitions and statements.

## From paper concepts to Lean names

All names are in the namespace `IsolationMonitoring`.

| Concept | Lean name |
|---|---|
| Read or write operation | `Op` |
| Transaction | `Txn` |
| Transaction identifier (session, position) | `TxnId` |
| History (a list of sessions) | `History` |
| Session order `so` | `History.so` |
| Abstract history `(T, so, wr)` | `AbsHistory`, `History.toAbs` |
| Write-read relation `wr` | `AbsHistory.wr`, `AbsHistory.wrK` |
| Unique values | `History.Differentiated` |
| No thin-air read | `History.ReadsResolved` |
| Internal consistency | `Txn.IntConsistent`, `History.IntConsistent` |
| Prefix of a history | `H₁ ≤ H₂` |
| Arrival of one transaction | `Arrival`, `History.ofTrace` |
| Batch, stream | `Batch`, `Stream` |
| Self-contained stream | `Stream.SelfContained` |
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
| Distinguishable inputs | `OnlineChecker.Distinguishable` |
| State size in bits | `OnlineChecker.UsesBits` |
| Size parameters `n`, `k` | `Params`, `History.params` |
| Bound `O(g)` with many parameters | `BoundedBy` |

## Main theorems

| Statement | Lean name |
|---|---|
| An edge keeps a relation acyclic if and only if its target does not reach its source | `acyclic_sup_edge_iff` |
| A relation is acyclic if and only if a strict total order contains it | `acyclic_iff_exists_strictTotalOrder` |
| The executable reachability and acyclicity tests are correct | `FinRel.reachable_iff`, `FinRel.acyclicB_iff` |
| SER ⇒ SI ⇒ PC ⇒ CC ⇒ RA ⇒ RC | `History.Sat.mono` |
| Each implication of the hierarchy is strict | `Examples.level_strict`, `Examples.sat_imp_iff_le` |
| For RC, RA, CC: a history satisfies the level if and only if the saturated graph is acyclic | `History.sat_iff_acyclic` |
| A prefix of a history that satisfies a level also satisfies it | `History.Sat.of_le` |
| A commit order exists if and only if a permutation of the transactions is a commit order | `History.sat_iff_exists_perm` |
| A history has a serial schedule if and only if it is well-formed and satisfies SER | `History.serializable_iff` |
| The serial database provides SER | `serialDb_provides_ser` |
| The reference checkers are correct | `Reference.search_decides`, `Reference.saturation_decides` |
| A history that satisfies a level is a decidable property | instance `Decidable (H ⊨ I)` |
| The rerun of a correct offline checker is a correct online checker | `OfflineChecker.Decides.rerun_monitors` |
| A correct online checker and a correct offline checker give the same verdict | `OnlineChecker.Monitors.verdictAfter_eq_of_decides` |
| The total time of the rerun algorithm is the sum of the offline times of all prefixes | `OfflineAlg.rerun_totalTime` |
| The result of a query program does not depend on the data structure | `ReachImpl.run_eq`, `ReachImpl.numQueries_eq` |
| A family of `2 ^ N` distinguishable inputs forces `N` bits of state | `OnlineChecker.Monitors.le_bits_of_distinguishable` |
| `BoundedBy` agrees with `=O[⊤]` of Mathlib | `boundedBy_iff_isBigO` |

## Open claims

An open claim is a definition of type `Prop` in `IsolationMonitoring/Targets.lean` that has no
proof. When a task proves a claim, the definition stays in the file.

The module `IsolationMonitoring/Monitoring/TwoKeys/LowerBound.lean` proves the two claims in the
file.

| Claim | Lean name | Proof |
|---|---|---|
| Space lower bound for online RC, RA, CC checkers on self-contained streams | `Targets.spaceLowerBound_weak` | `TwoKeys.spaceLowerBound_weak_holds` |
| Space lower bound for online PC, SI, SER checkers on self-contained streams | `Targets.spaceLowerBound_strong` | `TwoKeys.spaceLowerBound_strong_holds` |

The theorems `Targets.SpaceLowerBound.le_bits` and `Targets.SpaceLowerBound.not_finite` show
what a proof of a claim gives.

For each `N`, the proofs use a family of `2 ^ N` inputs, `TwoKeys.family N`. Each input has at most
`2 * (N + 1)` operations, at most two keys, at most two sessions, and at most two operations in
each transaction. Each writer arrives before its readers.

The definition `TwoKeys.Small` gives the small inputs. They are the writer-first inputs in which
each key and each session is 0 or 1. Each transaction has at most two operations.

- `TwoKeys.le_bits_family` gives the bound in bits. Let an online checker be correct on a set that
  contains the small inputs. Then the checker needs `N` bits for its states on the family.
- `TwoKeys.usesBits_family` shows that `N` bits are sufficient for the states of each online checker
  on the family.
- `TwoKeys.not_finite_clean` shows that no online checker with a finite number of states is correct
  on the clean inputs (`Targets.Clean`).
- `TwoKeys.not_usesBits_ops_le` is about all inputs with at most `m` operations, for `m ≥ 2`. Let an
  online checker be correct on a set that contains the small inputs. Then no number of bits is
  sufficient for its states on all inputs with at most `m` operations.

## How to add a proof task

1. State the claim with the framework vocabulary. If the claim is open, add it to
   `Targets.lean` as a definition of type `Prop`.
2. Add a module for the proof. Add the module to `IsolationMonitoring.lean`.
3. Test the definitions on small histories with `decide` or with `#guard` in the test library.
4. Run `lake build` and `lake test`. The axiom audit must pass.

## Limits of version 1

- All transactions are committed. An explicit first transaction writes the initial values.
- Each write to a key has a unique value (`History.Differentiated`).
- The cost model is abstract. The author of an algorithm selects the operations that use time.
  A concrete machine is not part of version 1.
- These subjects are not part of version 1: the AWDIT algorithm, the online algorithm with
  vector clocks, Tree Clocks, CSST, the polygraph characterization of SER, garbage collection.

## License

The license is the MIT License. See the file `LICENSE`.
