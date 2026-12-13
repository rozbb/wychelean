module

public import Wychelean.MACs.HMAC.Basic
public import Wychelean.Hashes.SHA256.Basic
public import Wychelean.Hashes.SHA512.Basic
public import Wychelean.Hashes.SHA3.Basic

/-! SHA-2 and SHA-3 instantiations of HMAC. -/

@[expose] public section

namespace Wychelean.MACs.HMAC

open Wychelean.Hashes

/-- SHA-256 parameters for `hmac sha256`. -/
abbrev sha256 : Hash where
  B := SHA256.blockBits / 8
  L := SHA256.digestBytes
  positive := by decide
  fits := by decide
  Valid n := 8 * n < 2 ^ SHA256.lengthBits
  outerValid := by decide
  hash := SHA256.sha256

/-- SHA-512 parameters for `hmac sha512`. -/
abbrev sha512 : Hash where
  B := SHA512.blockBits / 8
  L := SHA512.digestBytes
  positive := by decide
  fits := by decide
  Valid n := 8 * n < 2 ^ SHA512.lengthBits
  outerValid := by decide
  hash := SHA512.sha512

/-- For SHA-3, B is the sponge rate in bytes (FIPS 202 §§5.2, 6.1). -/
abbrev ofSHA3 {L : Nat} (f : {n : Nat} → ByteVec n → ByteVec L)
    (positive : 0 < L) (fits : L ≤ 200 - 2 * L) : Hash where
  B := 200 - 2 * L
  L := L
  positive := positive
  fits := fits
  Valid _ := True
  outerValid := trivial
  hash x _ := f x

abbrev sha3_224 := ofSHA3 SHA3.sha3_224 (by decide) (by decide)
abbrev sha3_256 := ofSHA3 SHA3.sha3_256 (by decide) (by decide)
abbrev sha3_384 := ofSHA3 SHA3.sha3_384 (by decide) (by decide)
abbrev sha3_512 := ofSHA3 SHA3.sha3_512 (by decide) (by decide)

end Wychelean.MACs.HMAC
