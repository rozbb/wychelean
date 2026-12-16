module

/-!
# SLH-DSA parameters
FIPS 205 §11, Table 2. https://doi.org/10.6028/NIST.FIPS.205
-/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

inductive Family where
  | sha2 | shake
deriving DecidableEq

inductive Variant where
  | s128 | f128 | s192 | f192 | s256 | f256
deriving DecidableEq

structure ParameterSet where
  family : Family
  variant : Variant
deriving DecidableEq

structure Parameters where
  n : Nat
  h : Nat
  d : Nat
  h' : Nat
  a : Nat
  k : Nat
  m : Nat

def ParameterSet.params (p : ParameterSet) : Parameters :=
  match p.variant with
  | .s128 => ⟨16, 63,  7, 9, 12, 14, 30⟩
  | .f128 => ⟨16, 66, 22, 3,  6, 33, 34⟩
  | .s192 => ⟨24, 63,  7, 9, 14, 17, 39⟩
  | .f192 => ⟨24, 66, 22, 3,  8, 33, 42⟩
  | .s256 => ⟨32, 64,  8, 8, 14, 22, 47⟩
  | .f256 => ⟨32, 68, 17, 4,  9, 35, 49⟩

/-! ## §11 Table 2 - Parameter sets -/

/-- Security parameter in bytes. -/
abbrev n (p : ParameterSet) := p.params.n

/-- Hypertree height. -/
abbrev h (p : ParameterSet) := p.params.h

/-- Number of hypertree layers. -/
abbrev d (p : ParameterSet) := p.params.d

/-- Height of each XMSS tree. -/
abbrev h' (p : ParameterSet) := p.params.h'

/-- Height of each FORS tree. -/
abbrev a (p : ParameterSet) := p.params.a

/-- Number of FORS trees. -/
abbrev k (p : ParameterSet) := p.params.k

/-- Message digest length in bytes. -/
abbrev m (p : ParameterSet) := p.params.m

/-- WOTS+ chain count for lg w = 4 (§5). -/
abbrev len (p : ParameterSet) := 2 * n p + 3

/-- Signature length in bytes (§9.2, Figure 17). -/
abbrev sigLen (p : ParameterSet) :=
  n p * (1 + k p * (1 + a p) + h p + d p * len p)

theorem n_le (p : ParameterSet) : n p ≤ 32 := by
  obtain ⟨_, v⟩ := p
  cases v <;> exact of_decide_eq_true rfl

theorem m_le (p : ParameterSet) : m p ≤ 49 := by
  obtain ⟨_, v⟩ := p
  cases v <;> exact of_decide_eq_true rfl

theorem k_bounds (p : ParameterSet) : 2 ≤ k p ∧ k p ≤ len p := by
  obtain ⟨_, v⟩ := p
  cases v <;> exact of_decide_eq_true rfl

end Wychelean.Signatures.SLHDSA
