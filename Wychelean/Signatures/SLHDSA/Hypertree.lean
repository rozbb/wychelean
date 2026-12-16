module

public import Wychelean.Signatures.SLHDSA.XMSS

/-! FIPS 205 §7, hypertree signatures. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

abbrev HtSig (p : ParameterSet) := Vector (XmssSig p) (d p)

namespace Internal

/-- Tree address after j shifts of the tree index. -/
def layerAddress (p : ParameterSet) (tree j : Nat) : TreeAddress :=
  ⟨j.toUInt8, (tree / (2 ^ h' p) ^ j).toUInt64⟩

def layerLeaf (p : ParameterSet) (tree leaf : Nat) : Nat → Nat
  | 0 => leaf
  | j + 1 => tree / (2 ^ h' p) ^ j % 2 ^ h' p

/-! ## Algorithm 12 - ht_sign(M, SK.seed, PK.seed, idx_tree, idx_leaf) -/
def signLayers (p : ParameterSet) (M skSeed pkSeed : Block p) (tree leaf : Nat) :
    (j : Nat) → Vector (XmssSig p) j × Block p
  | 0 => (#v[], M)
  | j + 1 =>
    let prev := signLayers p M skSeed pkSeed tree leaf j
    let idx := layerLeaf p tree leaf j                          -- Alg. 12, step 7
    let t := layerAddress p tree j                              -- Alg. 12, steps 1–2, 8–10
    let sig := xmss_sign p prev.2 skSeed idx pkSeed t           -- Alg. 12, steps 3, 11
    let root := xmss_pkFromSig p idx sig prev.2 pkSeed t        -- Alg. 12, steps 5, 14
    (prev.1.push sig, root)                                     -- Alg. 12, steps 4, 12

/-! ## Algorithm 13 - ht_verify(M, SIG_HT, PK.seed, idx_tree, idx_leaf, PK.root) -/
def recoverLayers (p : ParameterSet) (M pkSeed : Block p) (tree leaf : Nat) :
    (j : Nat) → Vector (XmssSig p) j → Block p
  | 0, _ => M
  | j + 1, sig =>
    let prev := recoverLayers p M pkSeed tree leaf j sig.pop
    let idx := layerLeaf p tree leaf j                                -- Alg. 13, step 6
    xmss_pkFromSig p idx sig[j] prev pkSeed (layerAddress p tree j)   -- Alg. 13, steps 1–4, 7–11

end Internal

open Internal

def ht_sign (p : ParameterSet) (M skSeed pkSeed : Block p) (tree leaf : Nat) : HtSig p :=
  (signLayers p M skSeed pkSeed tree leaf (d p)).1

def ht_verify (p : ParameterSet) (M : Block p) (sig : HtSig p) (pkSeed : Block p)
    (tree leaf : Nat) (pkRoot : Block p) : Bool :=
  decide (recoverLayers p M pkSeed tree leaf (d p) sig = pkRoot)      -- Alg. 13, steps 13–17

end Wychelean.Signatures.SLHDSA
