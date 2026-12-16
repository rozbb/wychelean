module

public import Wychelean.Signatures.SLHDSA.Hash

/-! FIPS 205 Algorithms 19 and 20, FORS message and hypertree position. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

abbrev mdLen (p : ParameterSet) := (k p * a p + 7) / 8
abbrev treeBits (p : ParameterSet) := h p - h' p
abbrev treeLen (p : ParameterSet) := (treeBits p + 7) / 8
abbrev leafLen (p : ParameterSet) := (h' p + 7) / 8

theorem digestSize (p : ParameterSet) : m p = mdLen p + treeLen p + leafLen p := by
  obtain ⟨_, v⟩ := p
  cases v <;> simp [m, mdLen, treeLen, treeBits, leafLen, k, a, h, h', ParameterSet.params]

theorem indexWidths (p : ParameterSet) : treeBits p ≤ 64 ∧ h' p ≤ 32 := by
  obtain ⟨_, v⟩ := p
  cases v <;> exact of_decide_eq_true rfl

structure Digest (p : ParameterSet) where
  md : ByteVec (mdLen p)
  idx_tree : UInt64
  idx_leaf : UInt32

/-! ## Algorithm 19 - Digest parsing (steps 6–10) -/
def splitDigest (p : ParameterSet) (digest : ByteVec (m p)) : Digest p :=
  have := digestSize p
  let md := trunc (mdLen p) digest (by omega)                             -- Alg. 19, step 6
  let tmp_idx_tree := digest.extract (mdLen p) (mdLen p + treeLen p)      -- Alg. 19, step 7
  let tmp_idx_leaf := digest.extract (mdLen p + treeLen p) (m p)          -- Alg. 19, step 8
  let idx_tree := (BitVec.ofBytesBE tmp_idx_tree).toNat % 2 ^ treeBits p  -- Alg. 19, step 9
  let idx_leaf := (BitVec.ofBytesBE tmp_idx_leaf).toNat % 2 ^ h' p        -- Alg. 19, step 10
  ⟨md, idx_tree.toUInt64, idx_leaf.toUInt32⟩

end Wychelean.Signatures.SLHDSA
