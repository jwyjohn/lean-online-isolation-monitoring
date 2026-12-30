module

public import IsolationMonitoring.Foundations.Cover

/-!
# A cover for the pair family

In the pair family, session 0 writes each pair and then writes pairs on larger keys.
Each state after a pair gives a set of states after these extensions, including the
empty extension. The bound `Cover.hit_all` applies to these sets.
-/

@[expose] public section
