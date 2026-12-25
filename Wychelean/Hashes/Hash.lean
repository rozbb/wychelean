module

public import Wychelean.Utils.Bits

@[expose] public section

namespace Wychelean.Hashes

/-- Which bit of a byte comes first in a bit string. -/
inductive Hash.BitOrder where
  | msbFirst
  | lsbFirst

/-- A fixed-output hash on bit strings. Index 0 is the first bit. -/
structure Hash where
  blockBits : Nat
  digestBits : Nat
  bitOrder : Hash.BitOrder
  /-- The input lengths in bits that the hash accepts. -/
  ValidLength : Nat → Prop
  [decValidLength : DecidablePred ValidLength]
  hashBits : {n : Nat} → Vector Bit n → ValidLength n → Vector Bit digestBits

attribute [instance] Hash.decValidLength

/-- Read bytes as a bit string in the bit order of the hash. -/
def Hash.ofBytes (H : Hash) {n : Nat} (x : ByteVec n) : Vector Bit (8 * n) :=
  match H.bitOrder with
  | .msbFirst => (bytesToBits x.reverse).reverse
  | .lsbFirst => bytesToBits x

/-- Inverse of `Hash.ofBytes`. -/
def Hash.toBytes (H : Hash) {n : Nat} (x : Vector Bit (8 * n)) : ByteVec n :=
  match H.bitOrder with
  | .msbFirst => (bitsToBytes x.reverse).reverse
  | .lsbFirst => bitsToBytes x

end Wychelean.Hashes
