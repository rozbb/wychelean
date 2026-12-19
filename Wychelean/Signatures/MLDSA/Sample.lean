module

public import Wychelean.Signatures.MLDSA.Encode
public import Wychelean.Hashes.SHA3.XOF

/-! FIPS 204 §3.7 and §7.3: the functions H and G, and pseudorandom sampling. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean Wychelean.Hashes
open scoped Wychelean.Notations Wychelean.Utils.Linear
open Wychelean.Utils.Linear (Mat)
open Bounds

/-! ## §3.7 Use of Symmetric Cryptography -/

/-- H(str, ℓ) = SHAKE256(str, 8ℓ) for a byte string `str`. -/
def H {n : ℕ} (str : ByteVec n) (ℓ : ℕ) : ByteVec ℓ := SHA3.shake256 str ℓ

/-- H(str, ℓ) = SHAKE256(str, 8ℓ) for a bit string `str`. -/
def H.bits {n : ℕ} (str : Vector Bit n) (ℓ : ℕ) : ByteVec ℓ :=
  (SHA3.shake256_bits (BitVec.ofBitsLE str) (8 * ℓ)).toBytesLE

/-! ### The incremental API of H = SHAKE256 and G = SHAKE128

`Finalize` appends the SHAKE padding before the first `Squeeze`. -/

/-- The state of H while absorbing input. -/
abbrev H.AbsorbState : Type := SHA3.Incremental.sponge.absorbingState (SHA3.Internal.b - 512)
/-- The state of H while squeezing output. -/
abbrev H.SqueezeState : Type := SHA3.Incremental.sponge.squeezingState (SHA3.Internal.b - 512)
/-- The state of G while absorbing input. -/
abbrev G.AbsorbState : Type := SHA3.Incremental.sponge.absorbingState (SHA3.Internal.b - 256)
/-- The state of G while squeezing output. -/
abbrev G.SqueezeState : Type := SHA3.Incremental.sponge.squeezingState (SHA3.Internal.b - 256)

def H.Init : H.AbsorbState := SHA3.SHAKE256.init

def H.Absorb {n : ℕ} (ctx : H.AbsorbState) (str : ByteVec n) : H.AbsorbState :=
  SHA3.SHAKE256.absorb ctx str

def H.Finalize (ctx : H.AbsorbState) : H.SqueezeState := SHA3.SHAKE256.finalize ctx

def H.Squeeze (ctx : H.SqueezeState) (ℓ : ℕ) : H.SqueezeState × ByteVec ℓ :=
  SHA3.SHAKE256.squeeze ctx ℓ

def G.Init : G.AbsorbState := SHA3.SHAKE128.init

def G.Absorb {n : ℕ} (ctx : G.AbsorbState) (str : ByteVec n) : G.AbsorbState :=
  SHA3.SHAKE128.absorb ctx str

def G.Finalize (ctx : G.AbsorbState) : G.SqueezeState := SHA3.SHAKE128.finalize ctx

def G.Squeeze (ctx : G.SqueezeState) (ℓ : ℕ) : G.SqueezeState × ByteVec ℓ :=
  SHA3.SHAKE128.squeeze ctx ℓ

/-! ## Algorithm 29 - SampleInBall(ρ) -/
def SampleInBall (p : ParameterSet) (ρ : ByteVec («λ» p / 4)) : R := Id.run do
  have := τ_le p
  let mut c : Vector ℤ 256 := Vector.replicate 256 0                            -- Alg. 29, step 1
  let ctx := H.Init                                                             -- Alg. 29, step 2
  let ctx := H.Absorb ctx ρ                                                     -- Alg. 29, step 3
  let ctx := H.Finalize ctx                                                     -- padding before step 4
  let (ctx', s) := H.Squeeze ctx 8                                              -- Alg. 29, step 4
  let mut ctx := ctx'
  let h := bytesToBits s                                                        -- Alg. 29, step 5
  for hi : i in [256 - τ p:256] do                                              -- Alg. 29, step 6
    let (ctx', j') := H.Squeeze ctx 1                                           -- Alg. 29, step 7
    ctx := ctx'
    let mut j := j'[0]
    while j.toNat > i do                                                        -- Alg. 29, step 8
      let (ctx', j') := H.Squeeze ctx 1                                         -- Alg. 29, step 9
      ctx := ctx'
      j := j'[0]
    have := j.toNat_lt
    c := c.set i c[j.toNat]                                                     -- Alg. 29, step 11
    c := c.set j.toNat ((-1) ^ h[i + τ p - 256].toNat)                          -- Alg. 29, step 12
  return ⟨c⟩                                                                    -- Alg. 29, step 14

/-! ## Algorithm 30 - RejNTTPoly(ρ) -/
def RejNTTPoly (ρ : ByteVec 34) : Tq := Id.run do
  let mut «â» : Vector Zq 256 := Vector.replicate 256 0
  let mut j := 0                                                                -- Alg. 30, step 1
  let ctx := G.Init                                                             -- Alg. 30, step 2
  let ctx := G.Absorb ctx ρ                                                     -- Alg. 30, step 3
  let mut ctx := G.Finalize ctx                                                 -- padding before step 5
  while hj : j < 256 do                                                         -- Alg. 30, step 4
    let (ctx', s) := G.Squeeze ctx 3                                            -- Alg. 30, step 5
    ctx := ctx'
    if let some a := CoeffFromThreeBytes s[0] s[1] s[2] then                    -- Alg. 30, steps 6–7
      «â» := «â».set j a
      j := j + 1                                                                -- Alg. 30, step 8
  return ⟨«â»⟩                                                                  -- Alg. 30, step 11

/-! ## Algorithm 31 - RejBoundedPoly(ρ) -/
def RejBoundedPoly (p : ParameterSet) (ρ : ByteVec 66) : R := Id.run do
  let mut a : Vector (BoundedCoeff p) 256 := Vector.replicate 256 ⟨0, by omega⟩
  let mut j := 0                                                                -- Alg. 31, step 1
  let ctx := H.Init                                                             -- Alg. 31, step 2
  let ctx := H.Absorb ctx ρ                                                     -- Alg. 31, step 3
  let mut ctx := H.Finalize ctx                                                 -- padding before step 5
  while hj : j < 256 do                                                         -- Alg. 31, step 4
    let (ctx', z) := H.Squeeze ctx 1                                            -- Alg. 31, step 5
    ctx := ctx'
    let z₀ := CoeffFromHalfByte p (z[0].toNat % 16)                             -- Alg. 31, step 6
    let z₁ := CoeffFromHalfByte p (z[0].toNat / 16)                             -- Alg. 31, step 7
    if let some z₀ := z₀ then                                                   -- Alg. 31, step 8
      a := a.set j z₀                                                           -- Alg. 31, step 9
      j := j + 1                                                                -- Alg. 31, step 10
    if let some z₁ := z₁ then if hj : j < 256 then                              -- Alg. 31, step 12
      a := a.set j z₁                                                           -- Alg. 31, step 13
      j := j + 1                                                                -- Alg. 31, step 14
  return ⟨a.map (·.val)⟩                                                        -- Alg. 31, step 17

/-! ## Algorithm 32 - ExpandA(ρ) -/
def ExpandA (p : ParameterSet) (ρ : Seed) : Mat Tq (k p) (ℓ p) := Id.run do
  let mut «Â» : Mat Tq (k p) (ℓ p) := Vector.replicate _ (Vector.replicate _ 0)
  for r in [0:k p] do                                                           -- Alg. 32, step 1
    for s in [0:ℓ p] do                                                         -- Alg. 32, step 2
      let ρ' := ρ ‖ IntegerToBytes s 1 ‖ IntegerToBytes r 1                     -- Alg. 32, step 3
      «Â» := «Â».set r s (RejNTTPoly ρ')                                        -- Alg. 32, step 4
  return «Â»                                                                    -- Alg. 32, step 7

/-! ## Algorithm 33 - ExpandS(ρ) -/
def ExpandS (p : ParameterSet) (ρ : ByteVec 64) : Vector R (ℓ p) × Vector R (k p) := Id.run do
  let mut s₁ : Vector R (ℓ p) := Vector.replicate _ 0
  let mut s₂ : Vector R (k p) := Vector.replicate _ 0
  for hr : r in [0:ℓ p] do                                                      -- Alg. 33, step 1
    s₁ := s₁.set r (RejBoundedPoly p (ρ ‖ IntegerToBytes r 2))                  -- Alg. 33, step 2
  for hr : r in [0:k p] do                                                      -- Alg. 33, step 4
    s₂ := s₂.set r (RejBoundedPoly p (ρ ‖ IntegerToBytes (r + ℓ p) 2))          -- Alg. 33, step 5
  return (s₁, s₂)                                                               -- Alg. 33, step 7

/-- `H(ρ′, 32c)` has the length that `BitUnpack(v, γ₁ − 1, γ₁)` expects (Algorithm 34). -/
theorem Bounds.expandMask_len (p : ParameterSet) :
    32 * (1 + bitlen (γ₁ p - 1)) = 32 * bitlen (γ₁ p - 1 + γ₁ p) := by
  cases p <;> decide

/-! ## Algorithm 34 - ExpandMask(ρ, μ) -/
def ExpandMask (p : ParameterSet) (ρ : ByteVec 64) (μ : ℕ) : Vector R (ℓ p) := Id.run do
  let mut y : Vector R (ℓ p) := Vector.replicate _ 0
  let c := 1 + bitlen (γ₁ p - 1)                                                -- Alg. 34, step 1
  for hr : r in [0:ℓ p] do                                                      -- Alg. 34, step 2
    let ρ' := ρ ‖ IntegerToBytes (μ + r) 2                                      -- Alg. 34, step 3
    let v := H ρ' (32 * c)                                                      -- Alg. 34, step 4
    y := y.set r (BitUnpack v (γ₁ p - 1) (γ₁ p) (expandMask_len p))             -- Alg. 34, step 5
  return y                                                                      -- Alg. 34, step 7

end Wychelean.Signatures.MLDSA
