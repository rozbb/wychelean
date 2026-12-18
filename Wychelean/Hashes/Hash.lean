module

public import Wychelean.Utils.Bytes

@[expose] public section

namespace Wychelean.Hashes

inductive Hash.ByteOrder where
  | big
  | little

/-- The input limit is exclusive, with `none` for unbounded inputs. -/
abbrev Hash.BelowLimit (limit : Option Nat) (bits : Nat) : Prop :=
  match limit with
  | some bound => bits < bound
  | none => True

instance (limit : Option Nat) (bits : Nat) : Decidable (Hash.BelowLimit limit bits) := by
  cases limit <;> unfold Hash.BelowLimit <;> infer_instance

/-- A fixed-output hash on bit strings. -/
structure Hash where
  blockBits : Nat
  digestBits : Nat
  inputLimitBits : Option Nat
  byteOrder : Hash.ByteOrder
  hashBits : {n : Nat} → BitVec n → Hash.BelowLimit inputLimitBits n → BitVec digestBits

def Hash.hashBytes (H : Hash) (aligned : 8 ∣ H.digestBits) {n : Nat} (msg : ByteVec n)
    (h : Hash.BelowLimit H.inputLimitBits (8 * n)) : ByteVec (H.digestBits / 8) :=
  let digest := fun input => (H.hashBits input h).cast (Nat.mul_div_cancel' aligned).symm
  match H.byteOrder with
  | .big => (digest (BitVec.ofBytesBE msg)).toBytesBE
  | .little => (digest (BitVec.ofBytesLE msg)).toBytesLE

end Wychelean.Hashes
