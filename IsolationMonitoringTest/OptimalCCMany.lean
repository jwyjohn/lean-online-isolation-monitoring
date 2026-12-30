module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of CC with two and three keys

`agrees` compares the checker with reference saturation on each prefix.
`causal` separates RA and CC. The other inputs test a read without a writer,
several writes in one transaction, and cycles from one or more reads.
`inferred` tests the difference between the writer order and the causal past.
`codeJoint` tests the four matrices that encode reached states. The code bounds their
number and gives no bound on execution time or memory. `repeated` tests the verdict and
the stored order after 200 reads of the same version.
-/

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History

/-- All prefixes are admissible and give the same verdict for the two checkers. -/
def agrees (l : List (Arrival ℕ ℕ)) : Bool :=
  (List.range (l.length + 1)).all fun i =>
    let p := l.take i
    decide (Admissible.noLateWriter p) &&
      (checker.verdictAfter p == Reference.saturation .cc (ofTrace p))

#guard decide (Admissible.writerFirst causal)
#guard Reference.saturation .ra (ofTrace causal)
#guard !Reference.saturation .cc (ofTrace causal)
#guard !checker.verdictAfter causal
#guard agrees causal

/-- Two reads of different versions of the same key give a cycle. -/
def twoReads : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 1]⟩⟩, ⟨1, ⟨[.write 0 1]⟩⟩, ⟨2, ⟨[.read 0 1, .read 0 0]⟩⟩]

#guard agrees twoReads
#guard !checker.verdictAfter twoReads

/-- A transaction writes two keys. Only its last write of key 0 gives a version. -/
def threeKeys : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 9, .write 0 1, .write 1 1]⟩⟩, ⟨1, ⟨[.write 0 2, .write 1 2]⟩⟩,
    ⟨2, ⟨[.read 0 9, .read 1 1, .write 2 3]⟩⟩, ⟨3, ⟨[.read 2 3, .read 0 2]⟩⟩]

#guard agrees threeKeys
#guard checker.verdictAfter threeKeys
#guard !decide (Admissible.writerFirst threeKeys)

/-- The last two reads require opposite orders of the first two writers. -/
def cycle : List (Arrival ℕ ℕ) :=
  threeKeys ++ [⟨4, ⟨[.read 1 2, .read 0 1]⟩⟩]

#guard agrees cycle
#guard !checker.verdictAfter cycle

/-- A writer of three keys and a reader of its versions. -/
def joint : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0, .write 2 0]⟩⟩, ⟨1, ⟨[.read 1 0, .read 2 0]⟩⟩]

#guard agrees joint
#guard checker.verdictAfter joint
#guard decide (Small 0 [])
#guard !decide (Small 0 [⟨0, ⟨[]⟩⟩])
#guard decide (Small 3 (joint ++ List.replicate 6 (Probes.read 1 (2, 0))))
#guard !decide (Small 3 (joint ++ [writeAt 1 (0, 1)]))
#guard agrees (joint ++ [⟨1, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.read 0 0]⟩⟩])
#guard !checker.verdictAfter (joint ++ [⟨1, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.read 0 0]⟩⟩])

/-- The reads in session 2 put the first writer before the second one in the writer order.
The second writer has no causal predecessor. -/
def inferred : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 1]⟩⟩, writeAt 1 (0, 2),
    Probes.read 2 (0, 0), Probes.read 2 (0, 2)]

/-- Test the order from the first writer to the second writer. -/
def orderTest : List (Arrival ℕ ℕ) :=
  [readWriteAt 3 (0, 2) (1, 2), Probes.read 3 (1, 1)]

/-- Test whether session `s` has the version of key 1 in its frontier. -/
def sessionTest (s : ℕ) : List (Arrival ℕ ℕ) :=
  [writeAt 4 (1, 2), Probes.read s (1, 2), Probes.read s (1, 1)]

#guard checker.verdictAfter inferred
#guard agrees (inferred ++ orderTest)
#guard !checker.verdictAfter (inferred ++ orderTest)
#guard agrees (inferred ++ sessionTest 2)
#guard !checker.verdictAfter (inferred ++ sessionTest 2)
#guard agrees (inferred ++ [Probes.read 3 (0, 2)] ++ sessionTest 3)
#guard checker.verdictAfter (inferred ++ [Probes.read 3 (0, 2)] ++ sessionTest 3)

/-- The three versions of `joint` have one writer. Session 1 sees all of them. -/
def codeJoint : Bool :=
  match checker.run joint with
  | none => false
  | some g =>
    let (v, r, s, p) := encode 3 g
    v (1, 0) && !v (1, 1) && r (0, 2) && r (2, 0) && s (1, 0) && !s (2, 0) && p (1, 2)

#guard codeJoint

example : slot {(1, 0), (0, 0)} 0 = (0, 0) := by decide +kernel

example : checker.run [writeAt 0 (0, 0), writeAt 1 (1, 0)] =
    checker.run [writeAt 1 (1, 0), writeAt 0 (0, 0)] := by decide +kernel

/-- Two independent writes followed by `n` reads of the first version in its own session. -/
def repeated (n : ℕ) : List (Arrival ℕ ℕ) :=
  [writeAt 0 (0, 0), writeAt 1 (0, 1)] ++ List.replicate n (Probes.read 0 (0, 0))

#guard checker.verdictAfter (repeated 200) ==
  (OneKey.checker ℕ).verdictAfter
    ([⟨0, OneKey.writeTxn 0⟩, ⟨1, OneKey.writeTxn 1⟩] ++
      List.replicate 200 ⟨0, OneKey.readTxn 0⟩)

/-- Test the order lookup and equality of all finite tables with the state after the writes. -/
def unchanged (o : Option Graph) : Bool :=
  let initial : Option Graph := checker.run (repeated 0)
  match o with
  | none => false
  | some g => !g.le (0, 1) (0, 0) && decide (some g = initial)

#guard unchanged (checker.run (repeated 200))
#guard !checker.verdictAfter (repeated 200 ++ [Probes.read 0 (0, 1), Probes.read 0 (0, 0)])

-- The same reads in a single transaction also leave the state unchanged.
#guard unchanged (checker.run (repeated 0 ++ [⟨0, ⟨List.replicate 200 (.read 0 0)⟩⟩]))

end IsolationMonitoring.Optimal.CC.ManyKeys
