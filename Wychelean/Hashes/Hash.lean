module

public import Mathlib.Data.ENat.Basic
public import Wychelean.Utils.Bytes

@[expose] public section

namespace Wychelean.Hashes

/-- A message of `n ≤ maxLen` bytes. -/
abbrev Msg (maxLen : ℕ∞) (n : Nat) := { _msg : ByteVec n // n ≤ maxLen }

/-- A hash function with B-byte blocks, L-byte digests and messages of at most `maxLen` bytes. -/
structure Hash where
  B : Nat
  L : Nat
  maxLen : ℕ∞
  hash : {n : Nat} → Msg maxLen n → ByteVec L

end Wychelean.Hashes
