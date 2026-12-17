module

public import Wychelean.Utils.Bytes

@[expose] public section

namespace Wychelean.Hashes

/-- A hash function with B-byte blocks and L-byte digests. -/
structure Hash where
  B : Nat
  L : Nat
  Valid : Nat → Prop
  hash : {n : Nat} → ByteVec n → Valid n → ByteVec L

end Wychelean.Hashes
