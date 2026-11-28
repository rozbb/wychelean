module

public import Wychelean.Signatures.MLDSA.Parameters

/-!
FIPS 204 §7.5–§7.6: the number-theoretic transform and arithmetic in `T_q`.

`BitRev₈` (Algorithm 43) is `bitRev 8` of `Wychelean.Utils.Bits`.
-/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations Wychelean.Utils.Linear
open Wychelean.Utils.Linear (Mat)

/-- `[a : b : s]` with a variable step, proved positive by `omega` from `NTT.len_pos`. -/
scoped macro_rules
| `([ $start : $stop : $step ]) =>
  `({ start := $start, stop := $stop, step := $step, step_pos := by first | decide | omega :
      Std.Legacy.Range })

namespace NTT

/-- The loop variable `len` of Algorithms 41 and 42 is positive, so `[0 : 256 : 2 * len]` is a
well-formed range. -/
theorem len_pos {len : ℕ}
    (h0 : len ∈ [128, 64, 32, 16, 8, 4, 2, 1] ∨ len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) :
    0 < 2 * len := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h0
  rcases h0 with h0 | h0 <;> rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- `j + len < 256` inside the butterfly loops of Algorithms 41 and 42. -/
theorem idx_lt {len start j : ℕ} {hlen : 0 < 2 * len}
    (h0 : len ∈ [128, 64, 32, 16, 8, 4, 2, 1] ∨ len ∈ [1, 2, 4, 8, 16, 32, 64, 128])
    (h1 : start ∈ ({ start := 0, stop := 256, step := 2 * len, step_pos := hlen } : Std.Legacy.Range))
    (hj : j ∈ [start : start + len]) : j + len < 256 := by
  have hs : start < 256 := h1.2.1
  have hm : (start - 0) % (2 * len) = 0 := h1.2.2
  have hj' : j < start + len := hj.2.1
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h0
  rcases h0 with h0 | h0 <;> rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end NTT

open NTT

/-! ## Algorithm 41 — NTT(w)

The loops `while len ≥ 1` and `while start < 256` are written as loops over the values that
`len` and `start` take; `zetas[m]` is `ζ^BitRev₈(m) mod q` (Appendix B). -/
def Polynomial.NTT (w : Rq) : Tq := Id.run do
  let mut «ŵ» := w.coeffs                                                       -- Alg. 41, steps 1–3
  let mut m := 0                                                                -- Alg. 41, step 4
  for h0 : len in [128, 64, 32, 16, 8, 4, 2, 1] do                              -- Alg. 41, steps 5–6, 18
    have := len_pos (.inl h0)
    for h1 : start in [0:256:2*len] do                                          -- Alg. 41, steps 7–8, 16
      m := m + 1                                                                -- Alg. 41, step 9
      let z := ζ ^ bitRev 8 m                                                   -- Alg. 41, step 10
      for h : j in [start:start+len] do                                         -- Alg. 41, step 11
        have := idx_lt (.inl h0) h1 h
        let t := z * «ŵ»[j + len]                                               -- Alg. 41, step 12
        «ŵ» := «ŵ».set (j + len) («ŵ»[j] - t)                                   -- Alg. 41, step 13
        «ŵ» := «ŵ».set j («ŵ»[j] + t)                                           -- Alg. 41, step 14
  return ⟨«ŵ»⟩                                                                  -- Alg. 41, step 20

/-! ## Algorithm 42 — NTT⁻¹(ŵ) -/
def Tq.NTTInv («ŵ» : Tq) : Rq := Id.run do
  let mut w := «ŵ».coeffs                                                       -- Alg. 42, steps 1–3
  let mut m := 256                                                              -- Alg. 42, step 4
  for h0 : len in [1, 2, 4, 8, 16, 32, 64, 128] do                              -- Alg. 42, steps 5–6, 19
    have := len_pos (.inr h0)
    for h1 : start in [0:256:2*len] do                                          -- Alg. 42, steps 7–8, 17
      m := m - 1                                                                -- Alg. 42, step 9
      let z := -ζ ^ bitRev 8 m                                                  -- Alg. 42, step 10
      for h : j in [start:start+len] do                                         -- Alg. 42, step 11
        have := idx_lt (.inr h0) h1 h
        let t := w[j]                                                           -- Alg. 42, step 12
        w := w.set j (t + w[j + len])                                           -- Alg. 42, step 13
        w := w.set (j + len) (t - w[j + len])                                   -- Alg. 42, step 14
        w := w.set (j + len) (z * w[j + len])                                   -- Alg. 42, step 15
  let f : Zq := 8347681                                                         -- Alg. 42, step 21
  for hj : j in [0:256] do                                                      -- Alg. 42, step 22
    have : j < 256 := hj.2.1
    w := w.set j (f * w[j])                                                     -- Alg. 42, step 23
  return ⟨w⟩                                                                    -- Alg. 42, step 25

/-! ## Algorithm 44 — AddNTT(â, b̂) -/
def AddNTT («â» «b̂» : Tq) : Tq := Id.run do
  let mut «ĉ» : Vector Zq 256 := Vector.replicate 256 0
  for hi : i in [0:256] do                                                      -- Alg. 44, step 1
    have : i < 256 := hi.2.1
    «ĉ» := «ĉ».set i («â»[i] + «b̂»[i])                                          -- Alg. 44, step 2
  return ⟨«ĉ»⟩                                                                  -- Alg. 44, step 4

/-! ## Algorithm 45 — MultiplyNTT(â, b̂) -/
def MultiplyNTT («â» «b̂» : Tq) : Tq := Id.run do
  let mut «ĉ» : Vector Zq 256 := Vector.replicate 256 0
  for hi : i in [0:256] do                                                      -- Alg. 45, step 1
    have : i < 256 := hi.2.1
    «ĉ» := «ĉ».set i («â»[i] * «b̂»[i])                                          -- Alg. 45, step 2
  return ⟨«ĉ»⟩                                                                  -- Alg. 45, step 4

/-! ## Algorithm 46 — AddVectorNTT(𝐯̂, 𝐰̂) -/
def AddVectorNTT {l : ℕ} («v̂» «ŵ» : Vector Tq l) : Vector Tq l := Id.run do
  let mut «û» : Vector Tq l := Vector.replicate l 0
  for hi : i in [0:l] do                                                        -- Alg. 46, step 1
    have : i < l := hi.2.1
    «û» := «û».set i (AddNTT «v̂»[i] «ŵ»[i])                                     -- Alg. 46, step 2
  return «û»                                                                    -- Alg. 46, step 4

/-! ## Algorithm 47 — ScalarVectorNTT(ĉ, 𝐯̂) -/
def ScalarVectorNTT {l : ℕ} («ĉ» : Tq) («v̂» : Vector Tq l) : Vector Tq l := Id.run do
  let mut «ŵ» : Vector Tq l := Vector.replicate l 0
  for hi : i in [0:l] do                                                        -- Alg. 47, step 1
    have : i < l := hi.2.1
    «ŵ» := «ŵ».set i (MultiplyNTT «ĉ» «v̂»[i])                                   -- Alg. 47, step 2
  return «ŵ»                                                                    -- Alg. 47, step 4

/-! ## Algorithm 48 — MatrixVectorNTT(𝐌̂, 𝐯̂) -/
def MatrixVectorNTT {k l : ℕ} («M̂» : Mat Tq k l) («v̂» : Vector Tq l) : Vector Tq k := Id.run do
  let mut «ŵ» : Vector Tq k := Vector.replicate k 0                             -- Alg. 48, step 1
  for hi : i in [0:k] do                                                        -- Alg. 48, step 2
    have : i < k := hi.2.1
    for hj : j in [0:l] do                                                      -- Alg. 48, step 3
      have : j < l := hj.2.1
      «ŵ» := «ŵ».set i (AddNTT «ŵ»[i] (MultiplyNTT «M̂»[i][j] «v̂»[j]))           -- Alg. 48, step 4
  return «ŵ»                                                                    -- Alg. 48, step 7

/-! ### Notation (§2.3, §2.5) -/

/-- `â + b̂` in `T_q` is `AddNTT(â, b̂)`. -/
instance : Add Tq := ⟨AddNTT⟩

/-- `a ∘ b`: multiplication in the ring `T_q`, and of matrices and vectors with entries in `T_q`
(§2.3, §2.5). -/
class Circ (α β : Type) (γ : outParam Type) where
  circ : α → β → γ

@[inherit_doc Circ]
scoped infixr:90 " ∘ " => Circ.circ

/-- `â ∘ b̂` is `MultiplyNTT(â, b̂)`. -/
instance : Circ Tq Tq Tq := ⟨MultiplyNTT⟩

/-- `ĉ ∘ 𝐯̂` is `ScalarVectorNTT(ĉ, 𝐯̂)`. -/
instance {l : ℕ} : Circ Tq (Vector Tq l) (Vector Tq l) := ⟨ScalarVectorNTT⟩

/-- `𝐌̂ ∘ 𝐯̂` is `MatrixVectorNTT(𝐌̂, 𝐯̂)`. -/
instance {k l : ℕ} : Circ (Mat Tq k l) (Vector Tq l) (Vector Tq k) := ⟨MatrixVectorNTT⟩

/-! ### NTT and NTT⁻¹ of vectors (§2.5) -/

/-- `NTT(𝐯)`: the entry-wise application of NTT to `𝐯`. -/
def PolyVector.NTT {n : ℕ} (v : Vector Rq n) : Vector Tq n := v.map Polynomial.NTT

/-- `NTT⁻¹(𝐯̂)`: the entry-wise application of NTT⁻¹ to `𝐯̂`. -/
def NTTVector.NTTInv {n : ℕ} («v̂» : Vector Tq n) : Vector Rq n := «v̂».map Tq.NTTInv

end Wychelean.Signatures.MLDSA
