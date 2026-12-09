module

public import Mathlib.Tactic.Ring
public import Wychelean.Signatures.MLDSA.Convert

/-! FIPS 204 §7.2: encodings of ML-DSA keys and signatures. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations

/-! ## Layouts

The lengths of Table 2, written as the sum of the lengths of the parts that Algorithms 22–27
concatenate. -/

/-- Length of `SimpleBitPack(𝐭₁[i], 2^{bitlen (q−1) − d} − 1)`. -/
abbrev t₁Len : ℕ := 32 * bitlen (2 ^ (bitlen (q - 1) - d) - 1)
/-- Length of `BitPack(𝐬₁[i], η, η)` and of `BitPack(𝐬₂[i], η, η)`. -/
abbrev sLen (p : ParameterSet) : ℕ := 32 * bitlen (η p + η p)
/-- Length of `BitPack(𝐭₀[i], 2^{d−1} − 1, 2^{d−1})`. -/
abbrev t₀Len : ℕ := 32 * bitlen (2 ^ (d - 1) - 1 + 2 ^ (d - 1))
/-- Length of `BitPack(𝐳[i], γ₁ − 1, γ₁)`. -/
abbrev zLen (p : ParameterSet) : ℕ := 32 * bitlen (γ₁ p - 1 + γ₁ p)

namespace Bounds

/-- A public key is `ρ` followed by the `k` packed polynomials of `𝐭₁` (Algorithm 22). -/
theorem pkLayout (p : ParameterSet) :
    pkLen p = 32 + k p * t₁Len := by
  cases p <;> decide

/-- A private key is `ρ ‖ K ‖ tr` followed by the `ℓ` packed polynomials of `𝐬₁`, the `k` of `𝐬₂`
and the `k` of `𝐭₀` (Algorithm 24). -/
theorem skLayout (p : ParameterSet) :
    skLen p = 32 + 32 + 64 + ℓ p * sLen p + k p * sLen p + k p * t₀Len := by
  cases p <;> decide

/-- A signature is `c̃` followed by the `ℓ` packed polynomials of `𝐳` and the packed hint `𝐡`
(Algorithm 26). -/
theorem sigLayout (p : ParameterSet) :
    sigLen p = «λ» p / 4 + ℓ p * zLen p + (ω p + k p) := by
  cases p <;> decide

end Bounds

open Bounds

/-! ## Algorithm 22 - pkEncode(ρ, 𝐭₁)

The coefficients of `𝐭₁` must be in `[0, 2^{bitlen (q−1) − d} − 1]`. -/
def pkEncode (p : ParameterSet) (ρ : Seed) (t₁ : Vector R (k p)) : ByteVec (pkLen p) :=
  let pk := ρ ‖                                                                 -- Alg. 22, step 1
    (t₁.map fun t₁ᵢ =>                                                          -- Alg. 22, step 2
      SimpleBitPack t₁ᵢ (2 ^ (bitlen (q - 1) - d) - 1)).flatten                 -- Alg. 22, step 3
  pk.cast (pkLayout p).symm                                                     -- Alg. 22, step 5

/-! ## Algorithm 23 - pkDecode(pk) -/
def pkDecode (p : ParameterSet) (pk : ByteVec (pkLen p)) : Seed × Vector R (k p) :=
  let (ρ, z) := split (pk.cast (pkLayout p)) 32 (k p * t₁Len)                   -- Alg. 23, step 1
  let t₁ := z.unflatten.map fun zᵢ =>                                           -- Alg. 23, step 2
    SimpleBitUnpack zᵢ (2 ^ (bitlen (q - 1) - d) - 1)                           -- Alg. 23, step 3
  (ρ, t₁)                                                                       -- Alg. 23, step 5

/-! ## Algorithm 24 - skEncode(ρ, K, tr, 𝐬₁, 𝐬₂, 𝐭₀)

The coefficients of `𝐬₁` and `𝐬₂` must be in `[−η, η]`, those of `𝐭₀` in
`[−2^{d−1} + 1, 2^{d−1}]`. -/
def skEncode (p : ParameterSet) (ρ K : Seed) (tr : ByteVec 64) (s₁ : Vector R (ℓ p))
    (s₂ t₀ : Vector R (k p)) : ByteVec (skLen p) :=
  let sk := ρ ‖ K ‖ tr                                                          -- Alg. 24, step 1
  let sk := sk ‖ (s₁.map fun s₁ᵢ =>                                             -- Alg. 24, step 2
    BitPack s₁ᵢ (η p) (η p)).flatten                                            -- Alg. 24, step 3
  let sk := sk ‖ (s₂.map fun s₂ᵢ =>                                             -- Alg. 24, step 5
    BitPack s₂ᵢ (η p) (η p)).flatten                                            -- Alg. 24, step 6
  let sk := sk ‖ (t₀.map fun t₀ᵢ =>                                             -- Alg. 24, step 8
    BitPack t₀ᵢ (2 ^ (d - 1) - 1) (2 ^ (d - 1))).flatten                        -- Alg. 24, step 9
  sk.cast (skLayout p).symm                                                     -- Alg. 24, step 11

/-! ## Algorithm 25 - skDecode(sk)

The coefficients of `𝐬₁` and `𝐬₂` may lie outside `[−η, η]` if the input is malformed. -/
def skDecode (p : ParameterSet) (sk : ByteVec (skLen p)) :
    Seed × Seed × ByteVec 64 × Vector R (ℓ p) × Vector R (k p) × Vector R (k p) :=
  let (sk, w) := split (sk.cast (skLayout p))                                   -- Alg. 25, step 1
    (32 + 32 + 64 + ℓ p * sLen p + k p * sLen p) (k p * t₀Len)
  let (sk, z) := split sk (32 + 32 + 64 + ℓ p * sLen p) (k p * sLen p)
  let (sk, y) := split sk (32 + 32 + 64) (ℓ p * sLen p)
  let (sk, tr) := split sk (32 + 32) 64
  let (ρ, K) := split sk 32 32
  let s₁ := y.unflatten.map fun yᵢ =>                                           -- Alg. 25, step 2
    BitUnpack yᵢ (η p) (η p)                                                    -- Alg. 25, step 3
  let s₂ := z.unflatten.map fun zᵢ =>                                           -- Alg. 25, step 5
    BitUnpack zᵢ (η p) (η p)                                                    -- Alg. 25, step 6
  let t₀ := w.unflatten.map fun wᵢ =>                                           -- Alg. 25, step 8
    BitUnpack wᵢ (2 ^ (d - 1) - 1) (2 ^ (d - 1))                                -- Alg. 25, step 9
  (ρ, K, tr, s₁, s₂, t₀)                                                        -- Alg. 25, step 11

/-! ## Algorithm 26 - sigEncode(c̃, 𝐳, 𝐡)

The coefficients of `𝐳` must be in `[−γ₁ + 1, γ₁]`, and the polynomials of `𝐡` must have
collectively at most `ω` nonzero coefficients. -/
def sigEncode (p : ParameterSet) («c̃» : ByteVec («λ» p / 4)) (z : Vector R (ℓ p))
    (h : Vector R₂ (k p)) : ByteVec (sigLen p) :=
  let σ := «c̃»                                                                  -- Alg. 26, step 1
  let σ := σ ‖ (z.map fun zᵢ =>                                                 -- Alg. 26, step 2
    BitPack zᵢ (γ₁ p - 1) (γ₁ p)).flatten                                       -- Alg. 26, step 3
  let σ := σ ‖ HintBitPack p h                                                  -- Alg. 26, step 5
  σ.cast (sigLayout p).symm                                                     -- Alg. 26, step 6

/-! ## Algorithm 27 - sigDecode(σ)

The hint is `none` when it was not properly encoded (`⊥`). -/
def sigDecode (p : ParameterSet) (σ : ByteVec (sigLen p)) :
    ByteVec («λ» p / 4) × Vector R (ℓ p) × Option (Vector R₂ (k p)) :=
  let (σ, y) := split (σ.cast (sigLayout p))                                    -- Alg. 27, step 1
    («λ» p / 4 + ℓ p * zLen p) (ω p + k p)
  let («c̃», x) := split σ («λ» p / 4) (ℓ p * zLen p)
  let z := x.unflatten.map fun xᵢ =>                                            -- Alg. 27, step 2
    BitUnpack xᵢ (γ₁ p - 1) (γ₁ p)                                              -- Alg. 27, step 3
  let h := HintBitUnpack p y                                                    -- Alg. 27, step 5
  («c̃», z, h)                                                                   -- Alg. 27, step 6

/-! ## Algorithm 28 - w1Encode(𝐰₁)

The coefficients of `𝐰₁` must be in `[0, (q − 1)/(2γ₂) − 1]`. -/
def w1Encode (p : ParameterSet) (w₁ : Vector R (k p)) :
    ByteVec (32 * k p * bitlen ((q - 1) / (2 * γ₂ p) - 1)) :=
  let «w̃₁» := (w₁.map fun w₁ᵢ =>                                                -- Alg. 28, steps 1–2
    SimpleBitPack w₁ᵢ ((q - 1) / (2 * γ₂ p) - 1)).flatten                       -- Alg. 28, step 3
  «w̃₁».cast (by ring)                                                           -- Alg. 28, step 5

end Wychelean.Signatures.MLDSA
