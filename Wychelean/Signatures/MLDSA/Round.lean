module

public import Wychelean.Signatures.MLDSA.Parameters

/-! FIPS 204 §7.4: high-order and low-order bits and hints. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations

/-! ## Algorithm 35 - Power2Round(r) -/
def Power2Round (r : Zq) : ℤ × ℤ :=
  let «r⁺» : ℤ := r.val                                                         -- Alg. 35, step 1
  let r₀ := «r⁺» mod± 2 ^ d                                                     -- Alg. 35, step 2
  ((«r⁺» - r₀) / 2 ^ d, r₀)                                                     -- Alg. 35, step 3

/-! ## Algorithm 36 - Decompose(r) -/
def Decompose (p : ParameterSet) (r : Zq) : ℤ × ℤ := Id.run do
  let «r⁺» : ℤ := r.val                                                         -- Alg. 36, step 1
  let mut r₀ := «r⁺» mod± (2 * γ₂ p)                                            -- Alg. 36, step 2
  let mut r₁ := 0
  if «r⁺» - r₀ = q - 1 then                                                     -- Alg. 36, step 3
    r₁ := 0                                                                     -- Alg. 36, step 4
    r₀ := r₀ - 1                                                                -- Alg. 36, step 5
  else r₁ := («r⁺» - r₀) / (2 * γ₂ p)                                           -- Alg. 36, step 6
  return (r₁, r₀)                                                               -- Alg. 36, step 8

/-! ## Algorithm 37 - HighBits(r) -/
def HighBits (p : ParameterSet) (r : Zq) : ℤ :=
  let (r₁, _) := Decompose p r                                                  -- Alg. 37, step 1
  r₁                                                                            -- Alg. 37, step 2

/-! ## Algorithm 38 - LowBits(r) -/
def LowBits (p : ParameterSet) (r : Zq) : ℤ :=
  let (_, r₀) := Decompose p r                                                  -- Alg. 38, step 1
  r₀                                                                            -- Alg. 38, step 2

/-! ## Algorithm 39 - MakeHint(z, r) -/
def MakeHint (p : ParameterSet) (z r : Zq) : Bit :=
  let r₁ := HighBits p r                                                        -- Alg. 39, step 1
  let v₁ := HighBits p (r + z)                                                  -- Alg. 39, step 2
  r₁ ≠ v₁                                                                       -- Alg. 39, step 3

/-! ## Algorithm 40 - UseHint(h, r) -/
def UseHint (p : ParameterSet) (h : Bit) (r : Zq) : ℤ :=
  let m : ℤ := (q - 1) / (2 * γ₂ p)                                             -- Alg. 40, step 1
  let (r₁, r₀) := Decompose p r                                                 -- Alg. 40, step 2
  if h = 1 ∧ r₀ > 0 then (r₁ + 1) % m                                           -- Alg. 40, step 3
  else if h = 1 ∧ r₀ ≤ 0 then (r₁ - 1) % m                                      -- Alg. 40, step 4
  else r₁                                                                       -- Alg. 40, step 5

/-! ### Coefficientwise application to polynomials and vectors (§7.4) -/

/-- `Power2Round` of each coefficient of `r ∈ R_q`. -/
def Polynomial.Power2Round (r : Rq) : R × R :=
  (r.map fun rⱼ => (MLDSA.Power2Round rⱼ).1, r.map fun rⱼ => (MLDSA.Power2Round rⱼ).2)

/-- `HighBits` of each coefficient of `r ∈ R_q`. -/
def Polynomial.HighBits (p : ParameterSet) (r : Rq) : R := r.map (MLDSA.HighBits p)

/-- `LowBits` of each coefficient of `r ∈ R_q`. -/
def Polynomial.LowBits (p : ParameterSet) (r : Rq) : R := r.map (MLDSA.LowBits p)

/-- `MakeHint` of each pair of coefficients of `z, r ∈ R_q`. -/
def Polynomial.MakeHint (p : ParameterSet) (z r : Rq) : R₂ := z.zipWith (MLDSA.MakeHint p) r

/-- `UseHint` of each pair of coefficients of `h ∈ R₂` and `r ∈ R_q`. -/
def Polynomial.UseHint (p : ParameterSet) (h : R₂) (r : Rq) : R := h.zipWith (MLDSA.UseHint p) r

/-- `(𝐫₁, 𝐫₀) = Power2Round(𝐫)`: `((𝐫₁[i])ⱼ, (𝐫₀[i])ⱼ) = Power2Round((𝐫[i])ⱼ)`. -/
def PolyVector.Power2Round {n : ℕ} (r : Vector Rq n) : Vector R n × Vector R n :=
  (r.map fun rᵢ => (Polynomial.Power2Round rᵢ).1, r.map fun rᵢ => (Polynomial.Power2Round rᵢ).2)

/-- `𝐫₁ = HighBits(𝐫)`: `(𝐫₁[i])ⱼ = HighBits((𝐫[i])ⱼ)`. -/
def PolyVector.HighBits (p : ParameterSet) {n : ℕ} (r : Vector Rq n) : Vector R n :=
  r.map (Polynomial.HighBits p)

/-- `𝐫₀ = LowBits(𝐫)`: `(𝐫₀[i])ⱼ = LowBits((𝐫[i])ⱼ)`. -/
def PolyVector.LowBits (p : ParameterSet) {n : ℕ} (r : Vector Rq n) : Vector R n :=
  r.map (Polynomial.LowBits p)

/-- `𝐡 = MakeHint(𝐳, 𝐫)`: `(𝐡[i])ⱼ = MakeHint((𝐳[i])ⱼ, (𝐫[i])ⱼ)`. -/
def PolyVector.MakeHint (p : ParameterSet) {n : ℕ} (z r : Vector Rq n) : Vector R₂ n :=
  Vector.zipWith (Polynomial.MakeHint p) z r

/-- `𝐫₁ = UseHint(𝐡, 𝐫)`: `(𝐫₁[i])ⱼ = UseHint((𝐡[i])ⱼ, (𝐫[i])ⱼ)`. -/
def PolyVector.UseHint (p : ParameterSet) {n : ℕ} (h : Vector R₂ n) (r : Vector Rq n) :
    Vector R n :=
  Vector.zipWith (Polynomial.UseHint p) h r

/-- The number of 1's in `𝐡` (Algorithm 7, step 28). -/
def PolyVector.numberOfOnes {n : ℕ} (h : Vector R₂ n) : ℕ :=
  (h.map fun hᵢ => (hᵢ.coeffs.map Bool.toNat).sum).sum

end Wychelean.Signatures.MLDSA
