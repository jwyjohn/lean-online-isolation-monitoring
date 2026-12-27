import Lake
open Lake DSL

/-!
# Lake configuration

This file is the build configuration of the `IsolationMonitoring` framework.
The configuration is a Lean file. Thus the project contains Lean 4 only.

Mathlib and CSLib are at the same release tag as the Lean toolchain
(see the file `lean-toolchain`).
-/

package «isolation-monitoring» where
  version := v!"0.1.0"
  license := "MIT"
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

require cslib from git
  "https://github.com/leanprover/cslib.git" @ "v4.37.1"

/-- The framework library. -/
@[default_target]
lean_lib IsolationMonitoring

/-- The tests. `lake test` builds this library. A test fails if its module does not compile. -/
@[test_driver]
lean_lib IsolationMonitoringTest
