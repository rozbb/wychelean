module

public import Mathlib.Data.ZMod.Basic
public import Wychelean.Utils.Matrix
public import Wychelean.Utils.Bits

/-! FIPS 204 §2.3–§2.4 and §4: symbols, rings and parameter sets. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations

/-! ## §2.3 Mathematical Symbols -/

/-- q = 2²³ − 2¹³ + 1 = 8380417, the modulus for ML-DSA (§2.3). -/
abbrev q : ℕ := 8380417

/-- ℤ_q = ℤ/8380417ℤ, the coefficient ring. -/
abbrev Zq := ZMod q

/-- ζ = 1753 ∈ ℤ_q, a 512th root of unity (§2.5, Table 1). -/
def ζ : Zq := 1753

/-- d = 13, the number of bits dropped from `t` (Table 1). -/
abbrev d : ℕ := 13

/-- `bitlen a`: the number of digits in the base-2 representation of the positive integer `a`,
e.g. `bitlen 32 = 6` and `bitlen 31 = 5` (§2.3). -/
def bitlen (a : ℕ) : ℕ := Nat.log2 a + 1

/-- `m mod± α`: the unique `m′` congruent to `m` modulo `α` with `−⌈α/2⌉ < m′ ≤ ⌊α/2⌋` (§2.3). -/
class ModPM (α : Type) (β : outParam Type) where
  modPM : α → ℕ → β

@[inherit_doc ModPM]
scoped infixl:70 " mod± " => ModPM.modPM

instance : ModPM ℤ ℤ where
  modPM m α := if m % α ≤ α / 2 then m % α else m % α - α

/-- An element of `ℤ_m` is reduced through its representative in `{0, …, m − 1}`. -/
instance {m : ℕ} : ModPM (ZMod m) ℤ where
  modPM w α := (w.val : ℤ) mod± α

/-- `‖w‖∞`, the infinity norm (§2.3). -/
class InfNorm (α : Type) where
  norm : α → ℕ

-- Below application precedence, so that `a ‖ b ‖ c` is never read as `a` applied to a norm.
@[inherit_doc InfNorm]
scoped notation:65 "‖" w "‖∞" => InfNorm.norm w

/-- For `w ∈ ℤ`, `‖w‖∞ = |w|`. -/
instance : InfNorm ℤ := ⟨Int.natAbs⟩

/-- For `w ∈ ℤ_q`, `‖w‖∞ = |w mod± q|`. -/
instance : InfNorm Zq := ⟨fun w => ‖w mod± q‖∞⟩

/-- For a length-`m` vector `w`, `‖w‖∞ = max_i ‖w[i]‖∞`. -/
instance {α : Type} [InfNorm α] {n : ℕ} : InfNorm (Vector α n) :=
  ⟨fun w => w.foldl (fun m wᵢ => max m (‖wᵢ‖∞)) 0⟩

/-! ## §2.4.1 Rings -/

/-- Coefficient array `(w₀, …, w₂₅₅)` of `w = w₀ + w₁X + … + w₂₅₅X²⁵⁵` (§2.4.1). -/
structure Polynomial (α : Type) where
  coeffs : Vector α 256
deriving DecidableEq

/-- `R = ℤ[X]/(X²⁵⁶ + 1)` (§2.3). -/
abbrev R := Polynomial ℤ
/-- `R_q = ℤ_q[X]/(X²⁵⁶ + 1)` (§2.3). -/
abbrev Rq := Polynomial Zq
/-- `R₂ = ℤ₂[X]/(X²⁵⁶ + 1)`; its coefficients are Booleans, with 1 denoting true (§2.3). -/
abbrev R₂ := Polynomial Bit

namespace Polynomial

variable {α β : Type}

/-- `w[i]` is the `i`-th coefficient `wᵢ` (§2.4.1). -/
instance : GetElem (Polynomial α) ℕ α (fun _ i => i < 256) where
  getElem w i h := w.coeffs[i]

@[simp] theorem getElem_mk (v : Vector α 256) (i : ℕ) (h : i < 256) :
    (Polynomial.mk v)[i] = v[i] := rfl

def ofFn (f : Fin 256 → α) : Polynomial α := ⟨Vector.ofFn f⟩

/-- Apply `f` to every coefficient. -/
def map (f : α → β) (w : Polynomial α) : Polynomial β := ⟨w.coeffs.map f⟩

/-- Apply `f` to every pair of corresponding coefficients. -/
def zipWith {γ : Type} (f : α → β → γ) (v : Polynomial α) (w : Polynomial β) : Polynomial γ :=
  ⟨Vector.zipWith f v.coeffs w.coeffs⟩

@[ext] theorem ext {f g : Polynomial α} (h : ∀ (i : ℕ) (hi : i < 256), f[i] = g[i]) : f = g := by
  cases f; cases g
  congr 1
  exact Vector.ext h

/-- Addition is coordinate-wise. -/
instance [Zero α] : Zero (Polynomial α) := ⟨⟨Vector.replicate 256 0⟩⟩
instance [Add α] : Add (Polynomial α) := ⟨zipWith (· + ·)⟩
instance [Sub α] : Sub (Polynomial α) := ⟨zipWith (· - ·)⟩
instance [Neg α] : Neg (Polynomial α) := ⟨fun f => f.map (- ·)⟩

/-- `w ⋅ c` for a scalar `c` multiplies every coefficient by `c`. -/
instance [Mul α] : HMul (Polynomial α) α (Polynomial α) := ⟨fun w c => w.map (· * c)⟩

/-- `‖w‖∞ = max_i ‖wᵢ‖∞` (§2.3). -/
instance [InfNorm α] : InfNorm (Polynomial α) := ⟨fun w => ‖w.coeffs‖∞⟩

/-- `w mod± α` is taken coefficient by coefficient. -/
instance [ModPM α β] : ModPM (Polynomial α) (Polynomial β) := ⟨fun w a => w.map (· mod± a)⟩

/-- An element of `R` is typecast to `R_q` by mapping its coefficients from `ℤ` to `ℤ_q`
(§2.4.1). -/
instance : Coe R Rq := ⟨map Int.cast⟩

end Polynomial

/-- An element `ŵ` of `T_q = Π_{j<256} ℤ_q`, a length-256 array of elements of `ℤ_q`
(§2.3, §2.4.1). -/
structure Tq where
  coeffs : Vector Zq 256
deriving DecidableEq

namespace Tq

instance : GetElem Tq ℕ Zq (fun _ i => i < 256) where
  getElem a i h := a.coeffs[i]

@[simp] theorem getElem_mk (v : Vector Zq 256) (i : ℕ) (h : i < 256) : (Tq.mk v)[i] = v[i] := rfl

@[ext] theorem ext {a b : Tq} (h : ∀ (i : ℕ) (hi : i < 256), a[i] = b[i]) : a = b := by
  cases a; cases b
  congr 1
  exact Vector.ext h

instance : Zero Tq := ⟨⟨Vector.replicate 256 0⟩⟩
instance : Sub Tq := ⟨fun a b => ⟨Vector.zipWith (· - ·) a.coeffs b.coeffs⟩⟩
instance : Neg Tq := ⟨fun a => ⟨a.coeffs.map (- ·)⟩⟩

end Tq

/-! ## §2.4.2 Vectors and Matrices -/

/-- `𝐯 ⋅ c` for a scalar `c` multiplies every entry by `c`. -/
instance {α : Type} [Mul α] {n : ℕ} :
    HMul (Vector (Polynomial α) n) α (Vector (Polynomial α) n) := ⟨fun v c => v.map (· * c)⟩

/-- `𝐯 mod± α` is taken entry by entry. -/
instance {α β : Type} [ModPM α β] {n : ℕ} : ModPM (Vector α n) (Vector β n) :=
  ⟨fun v a => v.map (· mod± a)⟩

/-- A vector over `R` is typecast to a vector over `R_q` entry by entry (§2.4.1). -/
instance {n : ℕ} : Coe (Vector R n) (Vector Rq n) := ⟨Vector.map (↑)⟩

/-! ## §4 Parameter Sets (Table 1) -/

/-- ML-DSA parameter sets (§4, Table 1). ML-DSA-44, ML-DSA-65 and ML-DSA-87 are claimed to be in
NIST security strength categories 2, 3 and 5 respectively. -/
inductive ParameterSet where
  | ML_DSA_44
  | ML_DSA_65
  | ML_DSA_87

/-- τ, the number of ±1's in the polynomial `c` (Table 1). -/
@[reducible] def τ : ParameterSet → ℕ
  | .ML_DSA_44 => 39
  | .ML_DSA_65 => 49
  | .ML_DSA_87 => 60

/-- λ, the collision strength of `c̃` (Table 1). -/
@[reducible] def «λ» : ParameterSet → ℕ
  | .ML_DSA_44 => 128
  | .ML_DSA_65 => 192
  | .ML_DSA_87 => 256

/-- γ₁, the coefficient range of `𝐲` (Table 1). -/
@[reducible] def γ₁ : ParameterSet → ℕ
  | .ML_DSA_44 => 2 ^ 17
  | .ML_DSA_65 => 2 ^ 19
  | .ML_DSA_87 => 2 ^ 19

/-- γ₂, the low-order rounding range (Table 1). -/
@[reducible] def γ₂ : ParameterSet → ℕ
  | .ML_DSA_44 => (q - 1) / 88
  | .ML_DSA_65 => (q - 1) / 32
  | .ML_DSA_87 => (q - 1) / 32

/-- k, the number of rows of `𝐀` (Table 1). -/
@[reducible] def k : ParameterSet → ℕ
  | .ML_DSA_44 => 4
  | .ML_DSA_65 => 6
  | .ML_DSA_87 => 8

/-- ℓ, the number of columns of `𝐀` (Table 1). -/
@[reducible] def ℓ : ParameterSet → ℕ
  | .ML_DSA_44 => 4
  | .ML_DSA_65 => 5
  | .ML_DSA_87 => 7

/-- η, the private key range (Table 1). -/
@[reducible] def η : ParameterSet → ℕ
  | .ML_DSA_44 => 2
  | .ML_DSA_65 => 4
  | .ML_DSA_87 => 2

/-- β = τ ⋅ η (Table 1). -/
abbrev β (p : ParameterSet) : ℕ := τ p * η p

/-- ω, the maximum number of 1's in the hint `𝐡` (Table 1). -/
@[reducible] def ω : ParameterSet → ℕ
  | .ML_DSA_44 => 80
  | .ML_DSA_65 => 55
  | .ML_DSA_87 => 75

/-! ### Sizes in bytes (§4, Table 2) -/

/-- The seeds `ξ`, `ρ`, `K` and `rnd` are 32 bytes (§5, §6). -/
abbrev seedLen : ℕ := 32
abbrev Seed := ByteVec seedLen
/-- Public key: `32 + 32k(bitlen (q − 1) − d)` (Algorithm 22). -/
abbrev pkLen (p : ParameterSet) : ℕ := 32 + 32 * k p * (bitlen (q - 1) - d)
/-- Private key: `32 + 32 + 64 + 32 ⋅ ((ℓ + k) ⋅ bitlen (2η) + dk)` (Algorithm 25). -/
abbrev skLen (p : ParameterSet) : ℕ :=
  32 + 32 + 64 + 32 * ((ℓ p + k p) * bitlen (2 * η p) + d * k p)
/-- Signature: `λ/4 + ℓ ⋅ 32 ⋅ (1 + bitlen (γ₁ − 1)) + ω + k` (Algorithm 26). -/
abbrev sigLen (p : ParameterSet) : ℕ :=
  «λ» p / 4 + ℓ p * 32 * (1 + bitlen (γ₁ p - 1)) + ω p + k p

end Wychelean.Signatures.MLDSA
