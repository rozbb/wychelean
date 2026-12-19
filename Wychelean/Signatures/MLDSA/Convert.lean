module

public import Wychelean.Signatures.MLDSA.Parameters
public import Wychelean.Utils.Vector

/-!
FIPS 204 §7.1: conversion between data types.

Algorithms 12 and 13 are `bitsToBytes` and `bytesToBits` of `Wychelean.Utils.Bytes`.
-/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations Wychelean.Utils.Linear

/-! ## Index bounds (`open Bounds`) -/

namespace Bounds

/-- Forward-chaining: extract `i < stop` from `i ∈ [start : stop]`. -/
@[scoped grind →]
theorem srrange_upper {i n0 n1 : Nat} (hm : i ∈ [n0:n1]) : i < n1 := hm.2.1

/-- Forward-chaining: extract `start ≤ i` from `i ∈ [start : stop]`. -/
@[scoped grind →]
theorem srrange_lower {i n0 n1 : Nat} (hm : i ∈ [n0:n1]) : n0 ≤ i := hm.1

/-- `τ ≤ 64`: 64 sign bits suffice in Algorithm 29. -/
theorem τ_le (p : ParameterSet) : τ p ≤ 64 := by cases p <;> decide

end Bounds

open Bounds

/-! ## Algorithm 9 - IntegerToBits(x, α) -/
def IntegerToBits (x α : ℕ) : Vector Bit α := Id.run do
  let mut y : Vector Bit α := Vector.replicate α 0
  let mut x' := x                                                               -- Alg. 9, step 1
  for hi : i in [0:α] do                                                        -- Alg. 9, step 2
    y := y.set i (Bool.ofNat (x' % 2))                                          -- Alg. 9, step 3
    x' := x' / 2                                                                -- Alg. 9, step 4
  return y                                                                      -- Alg. 9, step 6

/-! ## Algorithm 10 - BitsToInteger(y, α) -/
def BitsToInteger {α : ℕ} (y : Vector Bit α) : ℕ := Id.run do
  let mut x := 0                                                                -- Alg. 10, step 1
  for hi : i in [1:α + 1] do                                                    -- Alg. 10, step 2
    x := 2 * x + y[α - i].toNat                                                 -- Alg. 10, step 3
  return x                                                                      -- Alg. 10, step 5

/-! ## Algorithm 11 - IntegerToBytes(x, α) -/
def IntegerToBytes (x α : ℕ) : ByteVec α := Id.run do
  let mut y : ByteVec α := Vector.replicate α 0
  let mut x' := x                                                               -- Alg. 11, step 1
  for hi : i in [0:α] do                                                        -- Alg. 11, step 2
    y := y.set i ((x' % 256 : ℕ) : Byte)                                        -- Alg. 11, step 3
    x' := x' / 256                                                              -- Alg. 11, step 4
  return y                                                                      -- Alg. 11, step 6

/-! ## Algorithm 14 - CoeffFromThreeBytes(b₀, b₁, b₂) -/
def CoeffFromThreeBytes (b₀ b₁ b₂ : Byte) : Option Zq := Id.run do
  let mut b₂' := b₂.toNat                                                       -- Alg. 14, step 1
  if b₂' > 127 then                                                             -- Alg. 14, step 2
    b₂' := b₂' - 128                                                            -- Alg. 14, step 3
  let z := 2 ^ 16 * b₂' + 2 ^ 8 * b₁.toNat + b₀.toNat                           -- Alg. 14, step 5
  if z < q then return some (z : Zq)                                            -- Alg. 14, step 6
  else return none                                                              -- Alg. 14, step 7

/-- An integer in `[−η, η]`. -/
abbrev BoundedCoeff (p : ParameterSet) := {z : ℤ // -(η p : ℤ) ≤ z ∧ z ≤ η p}

/-! ## Algorithm 15 - CoeffFromHalfByte(b) -/
def CoeffFromHalfByte (p : ParameterSet) (b : ℕ) : Option (BoundedCoeff p) :=
  if h : η p = 2 ∧ b < 15 then some ⟨2 - (b % 5 : ℕ), by omega⟩                 -- Alg. 15, step 1
  else
    if h : η p = 4 ∧ b < 9 then some ⟨4 - b, by omega⟩                          -- Alg. 15, step 3
    else none                                                                   -- Alg. 15, step 4

/-- Every coefficient of `w` lies in `[a, b]`. -/
def Polynomial.InRange (w : R) (a b : ℤ) : Prop :=
  ∀ (i : ℕ) (hi : i < 256), a ≤ w[i] ∧ w[i] ≤ b

/-- Every coefficient of every polynomial of `v` lies in `[a, b]`. -/
def InRange {n : ℕ} (v : Vector R n) (a b : ℤ) : Prop :=
  ∀ (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < 256), a ≤ v[j][i] ∧ v[j][i] ≤ b

/-! ## Algorithm 16 - SimpleBitPack(w, b) -/
def SimpleBitPack (w : R) (b : ℕ) (_ : w.InRange 0 b) : ByteVec (32 * bitlen b) :=
  let z := (Vector.ofFn fun i : Fin 256 =>                                      -- Alg. 16, steps 1–2
    IntegerToBits w[i].toNat (bitlen b)).flatten                                -- Alg. 16, step 3
  bitsToBytes (z.cast (by omega))                                               -- Alg. 16, step 5

/-! ## Algorithm 17 - BitPack(w, a, b)

The coefficients of `w` must be in `[−a, b]`. -/
def BitPack (w : R) (a b : ℕ) : ByteVec (32 * bitlen (a + b)) :=
  let z := (Vector.ofFn fun i : Fin 256 =>                                      -- Alg. 17, steps 1–2
    IntegerToBits (b - w[i]).toNat (bitlen (a + b))).flatten                    -- Alg. 17, step 3
  bitsToBytes (z.cast (by omega))                                               -- Alg. 17, step 5

/-! ## Algorithm 18 - SimpleBitUnpack(v, b) -/
def SimpleBitUnpack {n : ℕ} (v : ByteVec n) (b : ℕ) (h : n = 32 * bitlen b := by rfl) : R :=
  let c := bitlen b                                                             -- Alg. 18, step 1
  let z : Vector (Vector Bit c) 256 :=
    (bytesToBits v).cast (by omega) |>.unflatten                                -- Alg. 18, step 2
  Polynomial.ofFn fun i => (BitsToInteger z[i] : ℕ)                             -- Alg. 18, steps 3–6

/-! ## Algorithm 19 - BitUnpack(v, a, b) -/
def BitUnpack {n : ℕ} (v : ByteVec n) (a b : ℕ) (h : n = 32 * bitlen (a + b) := by rfl) : R :=
  let c := bitlen (a + b)                                                       -- Alg. 19, step 1
  let z : Vector (Vector Bit c) 256 :=
    (bytesToBits v).cast (by omega) |>.unflatten                                -- Alg. 19, step 2
  Polynomial.ofFn fun i => b - (BitsToInteger z[i] : ℕ)                         -- Alg. 19, steps 3–6

/-! ## Algorithm 20 - HintBitPack(𝐡)

The polynomials of `𝐡` must have collectively at most `ω` nonzero coefficients. -/
def HintBitPack (p : ParameterSet) (h : Vector R₂ (k p)) : ByteVec (ω p + k p) := Id.run do
  let mut y : ByteVec (ω p + k p) := Vector.replicate _ 0                       -- Alg. 20, step 1
  let mut Index := 0                                                            -- Alg. 20, step 2
  for hi : i in [0:k p] do                                                      -- Alg. 20, step 3
    for hj : j in [0:256] do                                                    -- Alg. 20, step 4
      if h[i][j] ≠ 0 then                                                       -- Alg. 20, step 5
        y := y.setIfInBounds Index (j : Byte)                                   -- Alg. 20, step 6
        Index := Index + 1                                                      -- Alg. 20, step 7
    y := y.set (ω p + i) (Index : Byte)                                         -- Alg. 20, step 10
  return y                                                                      -- Alg. 20, step 12

/-! ## Algorithm 21 - HintBitUnpack(y) -/
def HintBitUnpack (p : ParameterSet) (y : ByteVec (ω p + k p)) : Option (Vector R₂ (k p)) :=
  Id.run do
  let mut h : Utils.Linear.Mat Bit (k p) 256 :=                                 -- Alg. 21, step 1
    Vector.replicate _ (Vector.replicate _ 0)
  let mut Index := 0                                                            -- Alg. 21, step 2
  for hi : i in [0:k p] do                                                      -- Alg. 21, step 3
    if hy : y[ω p + i].toNat < Index ∨ y[ω p + i].toNat > ω p then              -- Alg. 21, step 4
      return none
    else
      have : y[ω p + i].toNat ≤ ω p := by omega
      let First := Index                                                        -- Alg. 21, step 6
      while hI : Index < y[ω p + i].toNat do                                    -- Alg. 21, step 7
        if Index > First then                                                   -- Alg. 21, step 8
          if y[Index - 1] ≥ y[Index] then return none                           -- Alg. 21, step 9
        h := h.set i y[Index].toNat 1                                           -- Alg. 21, step 12
        Index := Index + 1                                                      -- Alg. 21, step 13
  for hi : i in [Index:ω p] do                                                  -- Alg. 21, step 16
    if y[i] ≠ 0 then return none                                                -- Alg. 21, step 17
  return some (h.map Polynomial.mk)                                             -- Alg. 21, step 20

end Wychelean.Signatures.MLDSA
