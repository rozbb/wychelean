module

public import Wychelean.Utils.Bytes

/-! FIPS 205 §4.4, conversion functions. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

/-! ## §4.4 Algorithm 4 - base_2b(X, b, out_len)

Reading X as one big-endian integer batches the byte loads in steps 5–9. -/
def base_2b {l : Nat} (X : ByteVec l) (b outLen : Nat) (_hle : outLen * b ≤ 8 * l) :
    Vector (Fin (2 ^ b)) outLen :=
  have pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  let total := (BitVec.ofBytesBE X).toNat
  Vector.ofFn fun i =>                                           -- Alg. 4, step 4
    let bits := 8 * l - (i.val + 1) * b                          -- Alg. 4, step 10
    ⟨(total >>> bits) % 2 ^ b, Nat.mod_lt _ pos⟩                 -- Alg. 4, step 11

end Wychelean.Signatures.SLHDSA
