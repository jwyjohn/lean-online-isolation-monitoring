module

public import Mathlib.Data.List.Basic

/-!
# Operations

An operation is a read or a write of one key. The checker is a black box: it sees the key and
the value of each operation, and no data from the database internals.

## Main definitions

* `Op κ ν`: an operation on keys of type `κ` with values of type `ν`.
* `Op.key`, `Op.val`, `Op.isWrite`, `Op.isRead`: the parts of an operation.
-/

@[expose] public section

namespace IsolationMonitoring

/-- A read or a write of one key. `read k v` means that the client read the value `v`. -/
inductive Op (κ ν : Type) where
  /-- The client read the value `v` of key `k`. -/
  | read (k : κ) (v : ν)
  /-- The client wrote the value `v` to key `k`. -/
  | write (k : κ) (v : ν)
deriving DecidableEq, Repr

namespace Op

variable {κ ν : Type}

/-- The key of an operation. -/
def key : Op κ ν → κ
  | read k _ => k
  | write k _ => k

/-- The value of an operation. -/
def val : Op κ ν → ν
  | read _ v => v
  | write _ v => v

/-- `true` for a write. -/
def isWrite : Op κ ν → Bool
  | read .. => false
  | write .. => true

/-- `true` for a read. -/
def isRead : Op κ ν → Bool
  | read .. => true
  | write .. => false

@[simp] theorem key_read (k : κ) (v : ν) : (read k v).key = k := rfl
@[simp] theorem key_write (k : κ) (v : ν) : (write k v).key = k := rfl
@[simp] theorem val_read (k : κ) (v : ν) : (read k v).val = v := rfl
@[simp] theorem val_write (k : κ) (v : ν) : (write k v).val = v := rfl

end Op

end IsolationMonitoring
