# CLAUDE.md

This file gives the rules for work in this repository.

## Purpose

`IsolationMonitoring` is a Lean 4 framework for black-box isolation checking of databases.
It contains the data model, the isolation levels, the checker specifications, and the tools for
time and space complexity. The monitoring modules state and prove results about online checking.

## Language rules

- The repository contains Lean 4 only. Do not add a file of a different programming language.
  The build configuration is `lakefile.lean`.
- Write all files in English, in ASD-STE100 style: short sentences, active voice, one word for
  one meaning.
- Put the documentation in Lean docstrings. Only `README.md` and `CLAUDE.md` are Markdown files.
- The license is the MIT License. The file `LICENSE` contains the text.

## Commands

- `lake exe cache get` gets the Mathlib build cache. Do this one time after `lake update`.
- `lake build` builds the framework library.
- `lake test` builds the test library. A test fails if its module does not compile.
  `IsolationMonitoringTest/Audit.lean` examines the axioms of each declaration, public or private,
  of each library module that it imports, directly or through other modules. It fails if one of
  these modules lacks a full import (direct or indirect), if a declaration uses an axiom that is
  not permitted, or if the number of declarations is below the lower limit. It does not examine
  the test modules. It cannot examine a module outside its imports.
  `IsolationMonitoringTest/Guards.lean` runs the executable definitions with `#guard`.

## Toolchain and dependencies

- Lean `v4.37.1` (file `lean-toolchain`), Mathlib `v4.37.1`, CSLib `v4.37.1`.
- Read the sources in `.lake/packages` before you use an API. Do not rely on memory for names.

## Conventions

- Start each library module with `module`, public imports, a module docstring, and
  `@[expose] public section`.
- Start each test module with `module`, imports, and a module docstring. A test module has no
  public section. Test definitions are private by default.
- Mark a test definition `public` only if a different test module uses it. The shared public
  helpers are `agreeAt`, `isStale` and `longInputs` in `IsolationMonitoringTest/Staleness.lean`
  and the inputs of the namespace `OrderInputs` in `IsolationMonitoringTest/OptimalSIMany.lean`.
- Use the `IsolationMonitoring` namespace for project declarations.
- Describe the main definitions and statements in the module docstring.
- Do not use `sorry`. Do not add an `axiom`. The permitted axioms are `propext`,
  `Classical.choice`, and `Quot.sound`. Thus do not use `native_decide`.
- State an open claim as a named definition of type `Prop` in `IsolationMonitoring/Targets.lean`.
  Keep the definition after the proof and name its proof in the docstring.
- Use structural recursion for recursive executable definitions. Supply computable decision
  procedures for predicates tested with `decide`.
- In an executable definition, sort with `sortList` or `sortFinset` from
  `Foundations/FinsetSort.lean`. For a state structure with a field that is a finite set, write
  a `DecidableEq` instance that compares the fields. Then `decide +kernel` can evaluate the
  checker on a closed input.
- Import each library module in `IsolationMonitoring.lean` and each test module in
  `IsolationMonitoringTest.lean`. Also add an `import all` line for each library module to
  `IsolationMonitoringTest/Audit.lean`. The audit fails if an imported library module lacks a full
  import.
- Put a general lemma with the definitions it uses. Put shared monitoring results in a file
  directly under `Monitoring/`. Keep base modules independent of monitoring modules. Keep shared
  monitoring files independent of topic directories.
- In test modules with `#guard`, use `meta import IsolationMonitoring`. For a command, use a
  `meta section` and a `public meta import` for each Lean module that the command uses.
- Proofs by evaluation use `decide` or `decide +kernel`.
- `Acyclic r` is `Std.Irrefl (TransGen r)`. Dot notation does not find the lemmas of this
  project. Write `Acyclic.mono h hs`, not `hs.mono h`.
- Do not make a git commit unless the user asks for it.

## Layout

- `Foundations/`: relations, acyclicity, linear extension, finite relations, restricted closure,
  paths after graph changes, chains, list orders, sorting, counting, covers of sets and table
  projections.
- `Model/`: operations, transactions, histories, abstract histories, streams.
- `Isolation/`: axioms, levels, hierarchy, saturation, restriction and finite commit orders.
- `Database/`: stores, serial execution, database systems.
- `Checker/`: offline and online checkers, conversions, reference checkers.
- `Machine/`: cost models, online algorithms with costs, queries, space.
- `Complexity/`: size parameters and bounds.
- `Examples/`: anomaly histories, strictness of the hierarchy.
- `Targets.lean`: claims of the project and the names of the proofs for proved claims.
- `Monitoring/`: shared lemmas for traces, input conditions, prefixes, arrivals, read and update
  probes and state size.
- `Monitoring/TwoKeys/`: space lower bounds with two keys.
- `Monitoring/NotFinal.lean`: extensions and final verdicts.
- `Monitoring/SingleSession/`: level equivalence, the store checker and space bounds.
- `Monitoring/OneKey/`: space lower bounds from permutations of writes to one key.
- `Monitoring/Incremental/`: incremental checkers and reachability query counts.
- `Monitoring/Forget/`: old values and inputs that can share a state.
- `Monitoring/Pending/`: reads with late writers and three possible verdicts.
- `Monitoring/Staleness/`: a checker for bounded arrival staleness and its state size.
- `Monitoring/VectorTime/`: explicit vector times and counts of entry changes.
- `Monitoring/Optimal/`: online checkers for CC, SI and SER that reach space lower bounds.
  `Blind/` gives bit bounds and two checkers for SI and SER on inputs with blind overwrites.
