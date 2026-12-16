module

public import Wychelean.Signatures.SLHDSA.Hash

/-! FIPS 205 Algorithms 19 and 20, selection of the FORS message and hypertree position. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

abbrev ParameterSet.mdBytes (p : ParameterSet) := (p.params.k * p.params.a + 7) / 8
abbrev ParameterSet.treeBits (p : ParameterSet) := p.params.h - p.params.h'
abbrev ParameterSet.treeBytes (p : ParameterSet) := (p.treeBits + 7) / 8
abbrev ParameterSet.leafBytes (p : ParameterSet) := (p.params.h' + 7) / 8

theorem ParameterSet.digestSize (p : ParameterSet) :
    p.m = p.mdBytes + p.treeBytes + p.leafBytes := by
  obtain ⟨f, v⟩ := p
  cases f <;> cases v <;> decide

structure Digest (p : ParameterSet) where
  md : ByteVec p.mdBytes
  tree : UInt64
  leaf : UInt32

/-- Algorithm 19, steps 6–10. Each field occupies a whole number of bytes. -/
def splitDigest (p : ParameterSet) (digest : ByteVec p.m) : Digest p :=
  have := p.digestSize
  let md := (digest.take p.mdBytes).cast (show min p.mdBytes p.m = p.mdBytes by omega)
  let tree := digest.extract p.mdBytes (p.mdBytes + p.treeBytes)
  let leaf := digest.extract (p.mdBytes + p.treeBytes) p.m
  let idxTree := (BitVec.ofBytesBE tree).toNat % 2 ^ p.treeBits
  let idxLeaf := (BitVec.ofBytesBE leaf).toNat % 2 ^ p.params.h'
  ⟨md, idxTree.toUInt64, idxLeaf.toUInt32⟩

/-- Algorithm 14, fors_skGen. -/
def fors_skGen (p : ParameterSet) (skSeed pkSeed : ByteVec p.n)
    (tree : UInt64) (keyPair index : UInt32) : ByteVec p.n :=
  PRF p pkSeed skSeed ⟨0, tree, .forsPRF keyPair index⟩

end Wychelean.Signatures.SLHDSA
