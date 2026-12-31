module

public import IsolationMonitoring
import all IsolationMonitoring
import all IsolationMonitoring.Foundations.Rel
import all IsolationMonitoring.Foundations.Extension
import all IsolationMonitoring.Foundations.Change
import all IsolationMonitoring.Foundations.LinearExtension
import all IsolationMonitoring.Foundations.FinRel
import all IsolationMonitoring.Foundations.Chain
import all IsolationMonitoring.Foundations.ListOrder
import all IsolationMonitoring.Foundations.RestrictedClosure
import all IsolationMonitoring.Foundations.Counting
import all IsolationMonitoring.Foundations.Cover
import all IsolationMonitoring.Foundations.FinsetSort
import all IsolationMonitoring.Foundations.Projection
import all IsolationMonitoring.Model.Op
import all IsolationMonitoring.Model.Txn
import all IsolationMonitoring.Model.History
import all IsolationMonitoring.Model.AbsHistory
import all IsolationMonitoring.Model.Abstraction
import all IsolationMonitoring.Model.Stream
import all IsolationMonitoring.Isolation.Axioms
import all IsolationMonitoring.Isolation.Level
import all IsolationMonitoring.Isolation.Hierarchy
import all IsolationMonitoring.Isolation.Restrict
import all IsolationMonitoring.Isolation.Finite
import all IsolationMonitoring.Isolation.Saturation
import all IsolationMonitoring.Database.Store
import all IsolationMonitoring.Database.Serial
import all IsolationMonitoring.Database.System
import all IsolationMonitoring.Checker.Offline
import all IsolationMonitoring.Checker.Online
import all IsolationMonitoring.Checker.Convert
import all IsolationMonitoring.Checker.Reference
import all IsolationMonitoring.Examples.Anomalies
import all IsolationMonitoring.Examples.Strictness
import all IsolationMonitoring.Machine.Cost
import all IsolationMonitoring.Machine.OnlineAlg
import all IsolationMonitoring.Machine.Rerun
import all IsolationMonitoring.Machine.Query
import all IsolationMonitoring.Machine.Space
import all IsolationMonitoring.Complexity.Params
import all IsolationMonitoring.Complexity.Bound
import all IsolationMonitoring.Targets
import all IsolationMonitoring.Monitoring.WriterFirst
import all IsolationMonitoring.Monitoring.Trace
import all IsolationMonitoring.Monitoring.Probes
import all IsolationMonitoring.Monitoring.Bits
import all IsolationMonitoring.Monitoring.Prefix
import all IsolationMonitoring.Monitoring.ArrivalOrder
import all IsolationMonitoring.Monitoring.Arrival
import all IsolationMonitoring.Monitoring.GoodArrival
import all IsolationMonitoring.Monitoring.TwoKeys.Family
import all IsolationMonitoring.Monitoring.TwoKeys.LowerBound
import all IsolationMonitoring.Monitoring.TwoKeys.BitBounds
import all IsolationMonitoring.Monitoring.NotFinal
import all IsolationMonitoring.Monitoring.SingleSession.Basic
import all IsolationMonitoring.Monitoring.SingleSession.ReadCommitted
import all IsolationMonitoring.Monitoring.SingleSession.StoreChecker
import all IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound
import all IsolationMonitoring.Monitoring.SingleSession.FewKeys
import all IsolationMonitoring.Monitoring.SingleSession.SharedState
import all IsolationMonitoring.Monitoring.SingleSession.Dichotomy
import all IsolationMonitoring.Monitoring.OneKey.Family
import all IsolationMonitoring.Monitoring.OneKey.Bound
import all IsolationMonitoring.Monitoring.Incremental.Program
import all IsolationMonitoring.Monitoring.Incremental.Checker
import all IsolationMonitoring.Monitoring.Incremental.Count
import all IsolationMonitoring.Monitoring.Incremental.LastWriter
import all IsolationMonitoring.Monitoring.Incremental.Total
import all IsolationMonitoring.Monitoring.Incremental.Families
import all IsolationMonitoring.Monitoring.Incremental.Reverse
import all IsolationMonitoring.Monitoring.Incremental.Examples
import all IsolationMonitoring.Monitoring.Forget.Insert
import all IsolationMonitoring.Monitoring.Forget.Push
import all IsolationMonitoring.Monitoring.Forget.NewReader
import all IsolationMonitoring.Monitoring.Forget.Dead
import all IsolationMonitoring.Monitoring.Forget.StateMap
import all IsolationMonitoring.Monitoring.Forget.Versions
import all IsolationMonitoring.Monitoring.Pending.Verdict
import all IsolationMonitoring.Monitoring.Pending.Embedding
import all IsolationMonitoring.Monitoring.Pending.Completion
import all IsolationMonitoring.Monitoring.Pending.Clean
import all IsolationMonitoring.Monitoring.Pending.Examples
import all IsolationMonitoring.Monitoring.Pending.Lateness
import all IsolationMonitoring.Monitoring.Staleness.Basic
import all IsolationMonitoring.Monitoring.Staleness.Checker
import all IsolationMonitoring.Monitoring.Staleness.Invariant
import all IsolationMonitoring.Monitoring.Staleness.Step
import all IsolationMonitoring.Monitoring.Staleness.Correct
import all IsolationMonitoring.Monitoring.Staleness.Size
import all IsolationMonitoring.Monitoring.Staleness.Serial
import all IsolationMonitoring.Monitoring.Staleness.Limits
import all IsolationMonitoring.Monitoring.Staleness.LowerBound
import all IsolationMonitoring.Monitoring.Staleness.LowerBoundCausal
import all IsolationMonitoring.Monitoring.Staleness.LowerBoundSessions
import all IsolationMonitoring.Monitoring.VectorTime.Basic
import all IsolationMonitoring.Monitoring.VectorTime.Family
import all IsolationMonitoring.Monitoring.Optimal.Basic
import all IsolationMonitoring.Monitoring.Optimal.Blind.Bits
import all IsolationMonitoring.Monitoring.Optimal.Blind.Bounds
import all IsolationMonitoring.Monitoring.Optimal.Blind.Canonical
import all IsolationMonitoring.Monitoring.Optimal.Blind.Checker
import all IsolationMonitoring.Monitoring.Optimal.Blind.Correct
import all IsolationMonitoring.Monitoring.Optimal.Blind.ExactLimit
import all IsolationMonitoring.Monitoring.Optimal.Blind.Example
import all IsolationMonitoring.Monitoring.Optimal.Blind.Joint
import all IsolationMonitoring.Monitoring.Optimal.Blind.Lag
import all IsolationMonitoring.Monitoring.Optimal.Blind.LagBits
import all IsolationMonitoring.Monitoring.Optimal.Blind.LagLower
import all IsolationMonitoring.Monitoring.Optimal.Blind.Narrow
import all IsolationMonitoring.Monitoring.Optimal.Blind.Order
import all IsolationMonitoring.Monitoring.Optimal.Blind.Rank
import all IsolationMonitoring.Monitoring.Optimal.Blind.Schedule
import all IsolationMonitoring.Monitoring.Optimal.Blind.Slots
import all IsolationMonitoring.Monitoring.Optimal.Blind.Tables
import all IsolationMonitoring.Monitoring.Optimal.Blind.Values
import all IsolationMonitoring.Monitoring.Optimal.Blind.Wide
import all IsolationMonitoring.Monitoring.Optimal.Bridge
import all IsolationMonitoring.Monitoring.Optimal.CC.Checker
import all IsolationMonitoring.Monitoring.Optimal.CC.Correct
import all IsolationMonitoring.Monitoring.Optimal.CC.Exact
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyBits
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyChecker
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyCorrect
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyExact
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyModel
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyProbes
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyPush
import all IsolationMonitoring.Monitoring.Optimal.CC.ManyReads
import all IsolationMonitoring.Monitoring.Optimal.CC.Model
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllBandBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllBands
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllChoices
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllCode
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllCompare
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllCuts
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllEstimate
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllExtended
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllExtras
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGroupBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGroupCost
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGroups
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGrowth
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayerBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayerBounds
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayerRows
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayers
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLengths
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLower
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOne
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOneCode
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOptimal
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllPartialTags
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllPaths
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRanks
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllReaders
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRoundBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRounds
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSend
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSignal
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSpans
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllTargetBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllTargetRows
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllTargets
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowAllWeights
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowChecker
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowCode
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowCompact
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowComparison
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowCorrect
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowCover
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactAdvance
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactBatch
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactChecker
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactCompare
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactFutures
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactLabels
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactMatch
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactNames
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactObserve
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactOrder
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactProbe
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactRange
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactRead
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactResponse
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactResult
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSearch
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSingle
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactStore
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSupport
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSweep
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactTree
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactWrite
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowExactZero
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewBlind
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewBounds
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewChains
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewCode
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewCuts
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewDiagonal
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLetters
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLive
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLiveBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewNames
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewProbes
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewRange
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewSparse
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewSparseBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFewWrites
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowFutures
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowKeys
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowLower
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowObserve
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowOptimal
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowOrigins
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowProject
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowProjectPush
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowProjectReads
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowProjected
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowPush
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowReads
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShield
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldChecker
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldComposition
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldIsolated
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldLimit
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldReads
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldStep
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldStore
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowTagBits
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowTags
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowValueCode
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowValueCount
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowValueNames
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowValueRange
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowValueTags
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowValues
import all IsolationMonitoring.Monitoring.Optimal.Canonical
import all IsolationMonitoring.Monitoring.Optimal.Comparison
import all IsolationMonitoring.Monitoring.Optimal.EmptyInput
import all IsolationMonitoring.Monitoring.Optimal.EraseReads
import all IsolationMonitoring.Monitoring.Optimal.LowerBound
import all IsolationMonitoring.Monitoring.Optimal.LowerBoundKeys
import all IsolationMonitoring.Monitoring.Optimal.NoBlindOverwrite
import all IsolationMonitoring.Monitoring.Optimal.NoLateWriter
import all IsolationMonitoring.Monitoring.Optimal.SER.Bits
import all IsolationMonitoring.Monitoring.Optimal.SER.Checker
import all IsolationMonitoring.Monitoring.Optimal.SER.Correct
import all IsolationMonitoring.Monitoring.Optimal.SER.Exact
import all IsolationMonitoring.Monitoring.Optimal.SER.Examples
import all IsolationMonitoring.Monitoring.Optimal.SER.GraphForm
import all IsolationMonitoring.Monitoring.Optimal.SER.Model
import all IsolationMonitoring.Monitoring.Optimal.SER.Probes
import all IsolationMonitoring.Monitoring.Optimal.SER.Tight
import all IsolationMonitoring.Monitoring.Optimal.SER.Updates
import all IsolationMonitoring.Monitoring.Optimal.SER.Window
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowBits
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowClass
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCode
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowComparison
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCorrect
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCount
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCountCode
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCountGraph
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCountLower
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCountSession
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowCountTrace
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowExact
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowExactProbes
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowExactState
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowExamples
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowModel
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowPorts
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeAll
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeCode
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeFew
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeGap
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeGroups
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeGrowth
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeLag
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeLetters
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeOptimal
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeOrders
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePair
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairLower
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairPack
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairPorts
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairTight
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeSchedule
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeTight
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeValues
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowSize
import all IsolationMonitoring.Monitoring.Optimal.SER.WindowTight
import all IsolationMonitoring.Monitoring.Optimal.SI.Chain
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainCorrect
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainExact
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainExtend
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainInv
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainLevel
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainOrder
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainProbe
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainState
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainStep
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainUnique
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainWindow
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainWindowCorrect
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainWindowBits
import all IsolationMonitoring.Monitoring.Optimal.SI.ChainWindowTight
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontBits
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontChecker
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontClass
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCode
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontComparison
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCorrect
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCount
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountCode
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountColumns
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountFull
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountGraph
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountJoint
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountLower
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountRounds
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountSession
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontCountValues
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontEdges
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontExact
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontExactFinite
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontExactProbes
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontExactWindow
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontGraph
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontInv
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontOptimal
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontPath
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeAll
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBandCode
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBands
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBlocks
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeCode
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeCover
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeEstimate
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeFew
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGap
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGroups
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGrowth
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeLetters
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeOptimal
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeOrder
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePair
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairBits
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairChecker
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairLower
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairTight
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePaths
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeProjection
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeRows
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSchedule
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSession
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmall
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmallCount
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmallFutures
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTight
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTimes
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeValues
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontTight
import all IsolationMonitoring.Monitoring.Optimal.SI.FrontVersions
import all IsolationMonitoring.Monitoring.Optimal.SI.GraphForm
import all IsolationMonitoring.Monitoring.Optimal.SI.Many
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyArrival
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyBits
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyCorrect
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyExact
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyExamples
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyModel
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyProbes
import all IsolationMonitoring.Monitoring.Optimal.SI.ManyUpdates
import all IsolationMonitoring.Monitoring.Optimal.Size
import all IsolationMonitoring.Monitoring.Optimal.StaleDisjoint
import all IsolationMonitoring.Monitoring.Optimal.Versions
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Axiom audit

The command `#assert_permitted_axioms` examines each distinct declaration, public or private, of
every imported module named `IsolationMonitoring` or below that name. It excludes the test modules.
It cannot check a module outside its imports. These are the modules that this file imports, directly
or through other modules such as the root `IsolationMonitoring`. The command gives no error for a
library module that is not one of them.

The command gives an error in each of these cases:

* An imported library module lacks a full import. A full import can be direct or indirect. It is an
  `import all` line in this file, or a path of `import all` lines that starts in this file. A plain
  import does not give all private declarations of the module.
* A declaration uses an axiom that is not `propext`, `Classical.choice`, or `Quot.sound`. A `sorry`,
  a new `axiom`, or a use of `native_decide` causes this error.
* The declaration count is below the fixed lower limit.

An error makes `lake test` fail.

The rule of the project is one direct `import all` line in this file for each library module. The
command also accepts an indirect full import.
-/

namespace IsolationMonitoring

open Lean Elab Command

meta section

/-- The axioms that the library can use. -/
def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The lower limit for the number of examined declarations. The public declarations alone are fewer
than this number. -/
def minDeclarations : Nat := 3500

/--
Check each declaration of the imported library modules. Fail if a module lacks a full import, an
axiom is outside the permitted set or the count is below `minDeclarations`. Report the total and the
number of private names.
-/
elab "#assert_permitted_axioms" : command => do
  let env ← getEnv
  let library := env.header.modules.filter fun m => (`IsolationMonitoring).isPrefixOf m.module
  let partialImports := (library.filter fun m => !m.importAll).map (·.module)
  unless partialImports.isEmpty do
    throwError "These modules need a full import. {partialImports}"
  let mut count : Nat := 0
  let mut privateCount : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`IsolationMonitoring).isPrefixOf mod do continue
    count := count + 1
    if isPrivateName c then privateCount := privateCount + 1
    let axs ← collectAxioms c
    let notPermitted := axs.filter fun a => !permittedAxioms.contains a
    unless notPermitted.isEmpty do
      bad := bad.push (c, notPermitted)
  unless bad.isEmpty do
    throwError "declarations with axioms that are not permitted: {bad}"
  if count < minDeclarations then
    throwError "The audit found {count} declarations. The minimum is {minDeclarations}."
  logInfo m!"axiom audit: {count} declarations examined in {library.size} modules, \
    {privateCount} of them private, all axioms are permitted"

end

end IsolationMonitoring

#assert_permitted_axioms
