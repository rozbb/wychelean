module

public import Wychelean.MACs.HMAC.Basic
public import Wychelean.Hashes.SHA256.Basic
public import Wychelean.Hashes.SHA512.Basic
public import Wychelean.Hashes.SHA3.Basic

/-! HMAC compatibility for SHA-2 and SHA-3. -/

@[expose] public section

namespace Wychelean.MACs.HMAC

export Wychelean.Hashes.Hash (sha256 sha512 sha3_224 sha3_256 sha3_384 sha3_512)

instance : Compatible sha256 := by constructor <;> decide
instance : Compatible sha512 := by constructor <;> decide
instance : Compatible sha3_224 := by constructor <;> decide
instance : Compatible sha3_256 := by constructor <;> decide
instance : Compatible sha3_384 := by constructor <;> decide
instance : Compatible sha3_512 := by constructor <;> decide

end Wychelean.MACs.HMAC
