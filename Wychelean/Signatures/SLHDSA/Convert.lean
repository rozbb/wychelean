module

public import Wychelean.Utils.Bytes

/-! FIPS 205 §4.4, conversion functions. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

/-! ## §4.4 Algorithm 4 - base_2b(X, b, out_len) -/
def base_2b {l : Nat} (X : ByteVec l) (b outLen : Nat) (hle : outLen * b ≤ 8 * l) :
    Vector (Fin (2 ^ b)) outLen := Id.run do
  have pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  let mut digits := Vector.replicate outLen (⟨0, pos⟩ : Fin (2 ^ b))
  let mut input := 0                                                       -- Alg. 4, step 1
  let mut bits := 0                                                        -- Alg. 4, step 2
  let mut total := 0                                                       -- Alg. 4, step 3
  for out in List.finRange outLen do                                       -- Alg. 4, step 4
    let stop := ((out.val + 1) * b + 7) / 8
    for h : i in [input:stop] do                                           -- Alg. 4, step 5
      have hi : i < l := by
        have : (out.val + 1) * b ≤ outLen * b := Nat.mul_le_mul_right b out.isLt
        have : i < stop := h.upper
        omega
      total := (total <<< 8) + X[i].toNat                                  -- Alg. 4, step 6
      input := input + 1                                                   -- Alg. 4, step 7
      bits := bits + 8                                                     -- Alg. 4, step 8
    bits := bits - b                                                       -- Alg. 4, step 10
    digits := digits.set out ⟨(total >>> bits) % 2 ^ b, Nat.mod_lt _ pos⟩  -- Alg. 4, step 11
  return digits                                                            -- Alg. 4, step 13

end Wychelean.Signatures.SLHDSA
