module

public import Wychelean.Signatures.SLHDSA.Convert
public import Wychelean.Signatures.SLHDSA.Digest
public import Wychelean.Signatures.SLHDSA.Merkle

/-! FIPS 205 §8, FORS. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

/-! ## §8.1 Algorithm 14 - fors_skGen(SK.seed, PK.seed, ADRS, idx) -/
def fors_skGen (p : ParameterSet) (SK_seed PK_seed : ByteVec (n p))
    (idx_tree : UInt64) (idx_leaf index : UInt32) : ByteVec (n p) :=
  let skADRS : Address := ⟨0, idx_tree, .forsPRF idx_leaf index⟩  -- Alg. 14, steps 1–4
  PRF p PK_seed SK_seed skADRS                                    -- Alg. 14, step 5

structure ForsTreeSig (p : ParameterSet) where
  secret : Block p
  auth : Vector (Block p) (a p)

abbrev ForsSig (p : ParameterSet) := Vector (ForsTreeSig p) (k p)

def forsLeaf (p : ParameterSet) (PK_seed : Block p) (idx_tree : UInt64) (idx_leaf : UInt32)
    (i : Nat) (secret : Block p) : Block p :=
  F p PK_seed ⟨0, idx_tree, .forsTree idx_leaf 0 i.toUInt32⟩ secret  -- Alg. 15, steps 3–5

def forsJoin (p : ParameterSet) (PK_seed : Block p) (idx_tree : UInt64) (idx_leaf : UInt32)
    (z i : Nat) (left right : Block p) : Block p :=
  let ADRS : Address := ⟨0, idx_tree, .forsTree idx_leaf z.toUInt32 i.toUInt32⟩  -- Alg. 15, steps 9–10
  H p PK_seed ADRS ((left ‖ right).cast (by omega))                              -- Alg. 15, step 11

/-! ## §8.2 Algorithm 15 - fors_node(SK.seed, i, z, PK.seed, ADRS) -/
def fors_node (p : ParameterSet) (SK_seed : Block p) (i z : Nat) (PK_seed : Block p)
    (idx_tree : UInt64) (idx_leaf : UInt32) : Block p :=
  let leaf := fun j =>
    let sk := fors_skGen p SK_seed PK_seed idx_tree idx_leaf j.toUInt32  -- Alg. 15, step 2
    forsLeaf p PK_seed idx_tree idx_leaf j sk                            -- Alg. 15, steps 3–5
  Merkle.node leaf (forsJoin p PK_seed idx_tree idx_leaf) z i

/-- Global leaf indices in the k adjacent FORS trees. -/
def forsIndices (p : ParameterSet) (md : ByteVec (mdLen p)) : Vector Nat (k p) :=
  let digits := base_2b md (a p) (k p) (by unfold mdLen; omega)
  Vector.ofFn fun i => 2 ^ a p * i.val + digits[i.val].val

/-! ## §8.3 Algorithm 16 - fors_sign(md, SK.seed, PK.seed, ADRS) -/
def fors_sign (p : ParameterSet) (md : ByteVec (mdLen p)) (SK_seed PK_seed : Block p)
    (idx_tree : UInt64) (idx_leaf : UInt32) : ForsSig p := Id.run do
  let zero := Vector.replicate (n p) (0 : Byte)
  let mut SIG_FORS : ForsSig p := Vector.replicate (k p) ⟨zero, Vector.replicate (a p) zero⟩  -- Alg. 16, step 1
  let indices := forsIndices p md                                                             -- Alg. 16, step 2
  for i in List.finRange (k p) do                                                             -- Alg. 16, step 3
    let idx := indices[i.val]
    let sk := fors_skGen p SK_seed PK_seed idx_tree idx_leaf idx.toUInt32                     -- Alg. 16, step 4
    let mut AUTH := Vector.replicate (a p) zero
    for j in List.finRange (a p) do                                                           -- Alg. 16, step 5
      let s := Merkle.sibling (idx / 2 ^ j.val)                                               -- Alg. 16, step 6
      AUTH := AUTH.set j (fors_node p SK_seed s j.val PK_seed idx_tree idx_leaf)              -- Alg. 16, step 7
    SIG_FORS := SIG_FORS.set i ⟨sk, AUTH⟩                                                     -- Alg. 16, step 9
  return SIG_FORS                                                                             -- Alg. 16, step 11

def forsCompress (p : ParameterSet) (PK_seed : Block p) (idx_tree : UInt64) (idx_leaf : UInt32)
    (roots : Vector (Block p) (k p)) : Block p :=
  T p PK_seed ⟨0, idx_tree, .forsRoots idx_leaf⟩ (k p) roots.flatten (k_bounds p)  -- Alg. 17, steps 21–25

/-! ## §8.4 Algorithm 17 - fors_pkFromSig(SIG_FORS, md, PK.seed, ADRS) -/
def fors_pkFromSig (p : ParameterSet) (SIG_FORS : ForsSig p) (md : ByteVec (mdLen p))
    (PK_seed : Block p) (idx_tree : UInt64) (idx_leaf : UInt32) : Block p := Id.run do
  let indices := forsIndices p md                                                           -- Alg. 17, step 1
  let mut roots := Vector.replicate (k p) (Vector.replicate (n p) (0 : Byte))
  for i in List.finRange (k p) do                                                           -- Alg. 17, step 2
    let sk := SIG_FORS[i.val].secret                                                        -- Alg. 17, step 3
    let idx := indices[i.val]
    let start := forsLeaf p PK_seed idx_tree idx_leaf idx sk                                -- Alg. 17, steps 4–6
    let AUTH := SIG_FORS[i.val].auth                                                        -- Alg. 17, step 7
    let root := Merkle.recover (forsJoin p PK_seed idx_tree idx_leaf) idx start (a p) AUTH  -- Alg. 17, steps 8–18
    roots := roots.set i root                                                               -- Alg. 17, step 19
  return forsCompress p PK_seed idx_tree idx_leaf roots                                     -- Alg. 17, steps 21–25

end Wychelean.Signatures.SLHDSA
