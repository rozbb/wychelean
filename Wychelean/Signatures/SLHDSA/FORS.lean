module

public import Wychelean.Signatures.SLHDSA.Convert
public import Wychelean.Signatures.SLHDSA.Digest
public import Wychelean.Signatures.SLHDSA.Merkle

/-! FIPS 205 §8, FORS. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

/-! ## §8.1 Algorithm 14 - fors_skGen(SK.seed, PK.seed, ADRS, idx) -/
def fors_skGen (p : ParameterSet) (skSeed pkSeed : ByteVec (n p))
    (tree : UInt64) (keyPair index : UInt32) : ByteVec (n p) :=
  let skADRS : Address := ⟨0, tree, .forsPRF keyPair index⟩  -- Alg. 14, steps 1–4
  PRF p pkSeed skSeed skADRS                                -- Alg. 14, step 5

structure ForsTreeSig (p : ParameterSet) where
  secret : Block p
  auth : Vector (Block p) (a p)

abbrev ForsSig (p : ParameterSet) := Vector (ForsTreeSig p) (k p)

def forsLeaf (p : ParameterSet) (pkSeed : Block p) (tree : UInt64) (kp : UInt32)
    (i : Nat) (secret : Block p) : Block p :=
  F p pkSeed ⟨0, tree, .forsTree kp 0 i.toUInt32⟩ secret                                      -- Alg. 15, steps 3–5

def forsJoin (p : ParameterSet) (pkSeed : Block p) (tree : UInt64) (kp : UInt32)
    (z i : Nat) (left right : Block p) : Block p :=
  H p pkSeed ⟨0, tree, .forsTree kp z.toUInt32 i.toUInt32⟩ ((left ++ right).cast (by omega))  -- Alg. 15, steps 9–11

/-! ## Algorithm 15 - fors_node(SK.seed, i, z, PK.seed, ADRS) -/
def fors_node (p : ParameterSet) (skSeed pkSeed : Block p) (tree : UInt64) (kp : UInt32)
    (z i : Nat) : Block p :=
  let leaf := fun j => forsLeaf p pkSeed tree kp j (fors_skGen p skSeed pkSeed tree kp j.toUInt32)  -- Alg. 15, steps 2–5
  Merkle.node leaf (forsJoin p pkSeed tree kp) z i

/-- Global leaf indices in the k adjacent FORS trees. -/
def forsIndices (p : ParameterSet) (md : ByteVec (mdLen p)) : Vector Nat (k p) :=
  let digits := base_2b md (a p) (k p) (by unfold mdLen; omega)
  Vector.ofFn fun i => 2 ^ a p * i.val + digits[i.val].val

/-! ## Algorithm 16 - fors_sign(md, SK.seed, PK.seed, ADRS) -/
def fors_sign (p : ParameterSet) (md : ByteVec (mdLen p)) (skSeed pkSeed : Block p)
    (tree : UInt64) (kp : UInt32) : ForsSig p :=
  let indices := forsIndices p md                                       -- Alg. 16, step 2
  let sk := fun (i : Nat) => fors_skGen p skSeed pkSeed tree kp i.toUInt32
  let leaf := fun i => forsLeaf p pkSeed tree kp i (sk i)
  Vector.ofFn fun i =>                                                  -- Alg. 16, step 3
    let idx := indices[i.val]
    ⟨sk idx, Merkle.auth leaf (forsJoin p pkSeed tree kp) idx (a p)⟩    -- Alg. 16, steps 4–9

def forsCompress (p : ParameterSet) (pkSeed : Block p) (tree : UInt64) (kp : UInt32)
    (roots : Vector (Block p) (k p)) : Block p :=
  T p pkSeed ⟨0, tree, .forsRoots kp⟩ (k p) roots.flatten (k_bounds p)          -- Alg. 17, steps 21–25

/-! ## Algorithm 17 - fors_pkFromSig(SIG_FORS, md, PK.seed, ADRS) -/
def fors_pkFromSig (p : ParameterSet) (sig : ForsSig p) (md : ByteVec (mdLen p))
    (pkSeed : Block p) (tree : UInt64) (kp : UInt32) : Block p :=
  let indices := forsIndices p md                                               -- Alg. 17, step 1
  forsCompress p pkSeed tree kp <| Vector.ofFn fun i =>                         -- Alg. 17, step 2
    let idx := indices[i.val]
    let start := forsLeaf p pkSeed tree kp idx sig[i.val].secret                -- Alg. 17, steps 3–6
    Merkle.recover (forsJoin p pkSeed tree kp) idx start (a p) sig[i.val].auth  -- Alg. 17, steps 7–19

end Wychelean.Signatures.SLHDSA
