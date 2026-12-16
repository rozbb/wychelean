module

public import Wychelean.Utils.Bytes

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

abbrev ParameterSet.n (p : ParameterSet) := p.params.n
abbrev ParameterSet.m (p : ParameterSet) := p.params.m

/-- WOTS+ uses lg w = 4 and three checksum digits for all parameter sets. -/
def ParameterSet.len (p : ParameterSet) := 2 * p.n + 3

def ParameterSet.sigBytes (p : ParameterSet) :=
  p.n * (1 + p.params.k * (1 + p.params.a) + p.params.h + p.params.d * p.len)

theorem ParameterSet.n_le (p : ParameterSet) : p.n ≤ 32 := by
  obtain ⟨f, v⟩ := p
  cases f <;> cases v <;> decide

theorem ParameterSet.heights (p : ParameterSet) : p.params.h = p.params.d * p.params.h' := by
  obtain ⟨f, v⟩ := p
  cases f <;> cases v <;> decide

theorem ParameterSet.m_le (p : ParameterSet) : p.m ≤ 49 := by
  obtain ⟨f, v⟩ := p
  cases f <;> cases v <;> decide

end Wychelean.Signatures.SLHDSA
