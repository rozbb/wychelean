module

public import Wychelean.Signatures.MLDSA
-- `#guard` evaluates its checks at elaboration time.
meta import Wychelean.Signatures.MLDSA

/-!
# ML-DSA elaboration-time checks

Values that FIPS 204 states outright, evaluated when this module is built.
-/

namespace Wychelean.Signatures.MLDSA.Tests

open scoped Wychelean.Notations

-- §2.3: q = 2²³ − 2¹³ + 1, and the examples of bitlen
#guard q = 2 ^ 23 - 2 ^ 13 + 1
#guard bitlen 32 = 6
#guard bitlen 31 = 5

-- §2.3: −⌈α/2⌉ < m mod± α ≤ ⌊α/2⌋
#guard ((List.range 8).map fun m => (m : ℤ) mod± 8) = [0, 1, 2, 3, 4, -3, -2, -1]
#guard ((List.range 7).map fun m => (m : ℤ) mod± 7) = [0, 1, 2, 3, -3, -2, -1]
#guard (-5 : ℤ) mod± 8 = 3

-- §2.3: ‖w‖∞ = |w mod± q| for w ∈ ℤ_q
#guard ‖(-3 : Zq)‖∞ = 3
#guard ‖(4190208 : Zq)‖∞ = 4190208
#guard ‖(4190209 : Zq)‖∞ = 4190208

-- §2.5: ζ is a 512th root of unity
#guard ζ ^ 256 = -1

-- Table 1
#guard [ParameterSet.ML_DSA_44, .ML_DSA_65, .ML_DSA_87].map β = [78, 196, 120]
#guard [ParameterSet.ML_DSA_44, .ML_DSA_65, .ML_DSA_87].map γ₂ = [95232, 261888, 261888]

-- Table 2
#guard [ParameterSet.ML_DSA_44, .ML_DSA_65, .ML_DSA_87].map skLen = [2560, 4032, 4896]
#guard [ParameterSet.ML_DSA_44, .ML_DSA_65, .ML_DSA_87].map pkLen = [1312, 1952, 2592]
#guard [ParameterSet.ML_DSA_44, .ML_DSA_65, .ML_DSA_87].map sigLen = [2420, 3309, 4627]

-- Algorithm 42, step 21: f = 256⁻¹ mod q
#guard (8347681 : Zq) * 256 = 1

-- Algorithm 43: BitRev₈
#guard bitRev 8 1 = 128
#guard bitRev 8 0b00010110 = 0b01101000

-- Algorithm 35: r ≡ r₁ ⋅ 2^d + r₀ with −2^{d−1} < r₀ ≤ 2^{d−1}
#guard Power2Round 4096 = (0, 4096)
#guard Power2Round 4097 = (1, -4095)
#guard Power2Round (-1) = (1023, 0)

-- Algorithm 36: the straightforward rounding (r₁ = (q − 1)/(2γ₂), r₀) becomes (0, r₀ − 1)
#guard Decompose .ML_DSA_44 (-1) = (0, -1)
#guard Decompose .ML_DSA_44 95232 = (0, 95232)
#guard Decompose .ML_DSA_44 95233 = (1, -95231)
#guard Decompose .ML_DSA_65 (-261888) = (0, -261888)
#guard Decompose .ML_DSA_65 (-261889) = (15, 261888)

-- Algorithm 40: the high bits wrap around modulo m = (q − 1)/(2γ₂)
#guard UseHint .ML_DSA_44 1 (-1) = 43
#guard UseHint .ML_DSA_44 1 95233 = 0
#guard UseHint .ML_DSA_44 0 95233 = 1

-- Algorithm 14: the top bit of b₂ is ignored, and values ≥ q are rejected
#guard CoeffFromThreeBytes 0x00 0xE0 0x7F = some (-1)
#guard CoeffFromThreeBytes 0x00 0xE0 0xFF = some (-1)
#guard CoeffFromThreeBytes 0x01 0xE0 0x7F = none

-- Algorithm 15
#guard ((List.range 16).map fun b => (CoeffFromHalfByte .ML_DSA_44 b).map (·.val)) =
  [2, 1, 0, -1, -2, 2, 1, 0, -1, -2, 2, 1, 0, -1, -2].map some ++ [none]
#guard ((List.range 16).map fun b => (CoeffFromHalfByte .ML_DSA_65 b).map (·.val)) =
  [4, 3, 2, 1, 0, -1, -2, -3, -4].map some ++ List.replicate 7 none

end Wychelean.Signatures.MLDSA.Tests
