module

public import Wychelean.Signatures.MLDSA.Sample
public import Wychelean.Signatures.MLDSA.Round
public import Wychelean.Signatures.MLDSA.NTT
public import Wychelean.Signatures.MLDSA.Properties.Round
public import Wychelean.Signatures.MLDSA.Properties.Sampler

/-!
# ML-DSA
FIPS 204: https://doi.org/10.6028/NIST.FIPS.204

§5–§6: the internal algorithms and ML-DSA. HashML-DSA (§5.4) is not specified here.
-/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean Wychelean.Hashes
open scoped Wychelean.Notations Wychelean.Utils.Linear
open Polynomial (NTT)
open PolyVector (NTT numberOfOnes)
open Tq (NTTInv)
open NTTVector (NTTInv)

/-! ## §6.1 Algorithm 6 - ML-DSA.KeyGen_internal(ξ) -/
def Internal.KeyGen (p : ParameterSet) (ξ : Seed) : ByteVec (pkLen p) × ByteVec (skLen p) :=
  let seed := H (ξ ‖ IntegerToBytes (k p) 1 ‖ IntegerToBytes (ℓ p) 1) 128       -- Alg. 6, step 1
  let (ρ, ρ', K) := splits seed [32, 64, 32]                                    -- Alg. 6, step 2
  let «Â» := ExpandA p ρ                                                        -- Alg. 6, step 3
  match hs : ExpandS p ρ' with                                                  -- Alg. 6, step 4
  | (s₁, s₂) =>
  let t := NTTInv («Â» ∘ NTT (s₁ : Vector Rq (ℓ p))) + (s₂ : Vector Rq (k p))   -- Alg. 6, step 5
  match ht : PolyVector.Power2Round t with                                      -- Alg. 6, step 6
  | (t₁, t₀) =>
  let pk := pkEncode p ρ t₁ (power2Round_inRange ht).1                          -- Alg. 6, step 8
  let tr := H pk 64                                                             -- Alg. 6, step 9
  let sk := skEncode p ρ K tr s₁ s₂ t₀                                          -- Alg. 6, step 10
    (ExpandS_inRange p hs).1 (ExpandS_inRange p hs).2 (power2Round_inRange ht).2
  (pk, sk)                                                                      -- Alg. 6, step 11

/-! ## §6.2 Algorithm 7 - ML-DSA.Sign_internal(sk, M′, rnd) -/
def Internal.Sign (p : ParameterSet) (sk : ByteVec (skLen p)) {n : ℕ} (M' : Vector Bit n)
    (rnd : Seed) : ByteVec (sigLen p) := Id.run do
  let (ρ, K, tr, s₁, s₂, t₀) := skDecode p sk                                   -- Alg. 7, step 1
  let «ŝ₁» := NTT (s₁ : Vector Rq (ℓ p))                                        -- Alg. 7, step 2
  let «ŝ₂» := NTT (s₂ : Vector Rq (k p))                                        -- Alg. 7, step 3
  let «t̂₀» := NTT (t₀ : Vector Rq (k p))                                        -- Alg. 7, step 4
  let «Â» := ExpandA p ρ                                                        -- Alg. 7, step 5
  let μ := H.bits (bytesToBits tr ‖ M') 64                                      -- Alg. 7, step 6
  let ρ'' := H (K ‖ rnd ‖ μ) 64                                                 -- Alg. 7, step 7
  let mut κ := 0                                                                -- Alg. 7, step 8
  let mut zh : Option (Vector Rq (ℓ p) × Vector R₂ (k p)) := none               -- Alg. 7, step 9
  let mut «c̃» : ByteVec («λ» p / 4) := Vector.replicate _ 0
  while zh = none do                                                            -- Alg. 7, step 10
    let y : Vector Rq (ℓ p) := ExpandMask p ρ'' κ                               -- Alg. 7, step 11
    let w := NTTInv («Â» ∘ NTT y)                                               -- Alg. 7, step 12
    let w₁ := PolyVector.HighBits p w                                           -- Alg. 7, step 13
    «c̃» := H (μ ‖ w1Encode p w₁ (PolyVector.highBits_inRange p w))              -- Alg. 7, step 15
      («λ» p / 4)
    let c : Rq := SampleInBall p «c̃»                                            -- Alg. 7, step 16
    let «ĉ» := NTT c                                                            -- Alg. 7, step 17
    let cs₁ := NTTInv («ĉ» ∘ «ŝ₁»)                                              -- Alg. 7, step 18
    let cs₂ := NTTInv («ĉ» ∘ «ŝ₂»)                                              -- Alg. 7, step 19
    let z := y + cs₁                                                            -- Alg. 7, step 20
    let r₀ := PolyVector.LowBits p (w - cs₂)                                    -- Alg. 7, step 21
    if ‖z‖∞ ≥ γ₁ p - β p ∨ ‖r₀‖∞ ≥ γ₂ p - β p then zh := none                   -- Alg. 7, step 23
    else                                                                        -- Alg. 7, step 24
      let ct₀ := NTTInv («ĉ» ∘ «t̂₀»)                                            -- Alg. 7, step 25
      let h := PolyVector.MakeHint p (-ct₀) (w - cs₂ + ct₀)                     -- Alg. 7, step 26
      if ‖ct₀‖∞ ≥ γ₂ p ∨ numberOfOnes h > ω p then zh := none                   -- Alg. 7, step 28
      else zh := some (z, h)
    κ := κ + ℓ p                                                                -- Alg. 7, step 31
  match zh with
  | some (z, h) =>
    let σ := sigEncode p «c̃» (z mod± q) h                                       -- Alg. 7, step 33
    return σ                                                                    -- Alg. 7, step 34
  | none => return Vector.replicate _ 0                                         -- not reached

/-! ## §6.3 Algorithm 8 - ML-DSA.Verify_internal(pk, M′, σ) -/
def Internal.Verify (p : ParameterSet) (pk : ByteVec (pkLen p)) {n : ℕ} (M' : Vector Bit n)
    (σ : ByteVec (sigLen p)) : Bool := Id.run do
  let (ρ, t₁) := pkDecode p pk                                                  -- Alg. 8, step 1
  let («c̃», z, h) := sigDecode p σ                                              -- Alg. 8, step 2
  let some h := h | return false                                                -- Alg. 8, step 3
  let «Â» := ExpandA p ρ                                                        -- Alg. 8, step 5
  let tr := H pk 64                                                             -- Alg. 8, step 6
  let μ := H.bits (bytesToBits tr ‖ M') 64                                      -- Alg. 8, step 7
  let c : Rq := SampleInBall p «c̃»                                              -- Alg. 8, step 8
  let w'Approx := NTTInv («Â» ∘ NTT (z : Vector Rq (ℓ p))                       -- Alg. 8, step 9
    - NTT c ∘ NTT ((t₁ * (2 ^ d : ℤ) : Vector R (k p)) : Vector Rq (k p)))
  let w₁' := PolyVector.UseHint p h w'Approx                                    -- Alg. 8, step 10
  let «c̃'» := H (μ ‖ w1Encode p w₁' (PolyVector.useHint_inRange p h w'Approx))  -- Alg. 8, step 12
    («λ» p / 4)
  return ‖z‖∞ < γ₁ p - β p ∧ «c̃» = «c̃'»                                         -- Alg. 8, step 13

/-! ## §5 ML-DSA (random bytes are explicit arguments) -/

/-! ## §5.1 Algorithm 1 - ML-DSA.KeyGen() -/
def KeyGen (p : ParameterSet) (ξ : Seed) : ByteVec (pkLen p) × ByteVec (skLen p) :=
  Internal.KeyGen p ξ                                                           -- Alg. 1, step 5

/-! ## §5.2 Algorithm 2 - ML-DSA.Sign(sk, M, ctx)

`rnd` is `{0}³²` for the deterministic variant; `⊥` is `none`. -/
def Sign (p : ParameterSet) (sk : ByteVec (skLen p)) {n : ℕ} (M : Vector Bit n) {c : ℕ}
    (ctx : ByteVec c) (rnd : Seed) : Option (ByteVec (sigLen p)) :=
  if c > 255 then none                                                          -- Alg. 2, steps 1–2
  else
    let M' := bytesToBits (IntegerToBytes 0 1 ‖ IntegerToBytes c 1 ‖ ctx) ‖ M   -- Alg. 2, step 10
    let σ := Internal.Sign p sk M' rnd                                          -- Alg. 2, step 11
    some σ                                                                      -- Alg. 2, step 12

/-! ## §5.3 Algorithm 3 - ML-DSA.Verify(pk, M, σ, ctx)

`⊥` is `none`. -/
def Verify (p : ParameterSet) (pk : ByteVec (pkLen p)) {n : ℕ} (M : Vector Bit n)
    (σ : ByteVec (sigLen p)) {c : ℕ} (ctx : ByteVec c) : Option Bool :=
  if c > 255 then none                                                          -- Alg. 3, steps 1–2
  else
    let M' := bytesToBits (IntegerToBytes 0 1 ‖ IntegerToBytes c 1 ‖ ctx) ‖ M   -- Alg. 3, step 5
    some (Internal.Verify p pk M' σ)                                            -- Alg. 3, step 6

end Wychelean.Signatures.MLDSA
