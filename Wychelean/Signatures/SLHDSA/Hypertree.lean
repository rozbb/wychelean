module

public import Wychelean.Signatures.SLHDSA.XMSS

/-! FIPS 205 §7, hypertree signatures. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

abbrev HtSig (p : ParameterSet) := Vector (XmssSig p) (d p)

namespace Internal

/-- Tree address after j shifts of the tree index. -/
def layerAddress (p : ParameterSet) (idx_tree j : Nat) : TreeAddress :=
  ⟨j.toUInt8, (idx_tree / (2 ^ h' p) ^ j).toUInt64⟩

def layerLeaf (p : ParameterSet) (idx_tree idx_leaf : Nat) : Nat → Nat
  | 0 => idx_leaf
  | j + 1 => idx_tree / (2 ^ h' p) ^ j % 2 ^ h' p

def signLayers (p : ParameterSet) (M SK_seed PK_seed : Block p) (idx_tree idx_leaf : Nat) :
    (j : Nat) → Vector (XmssSig p) j × Block p
  | 0 => (#v[], M)
  | j + 1 =>
    let prev := signLayers p M SK_seed PK_seed idx_tree idx_leaf j
    let idx := layerLeaf p idx_tree idx_leaf j                    -- Alg. 12, step 7
    let ADRS := layerAddress p idx_tree j                         -- Alg. 12, steps 1–2, 8–10
    let SIG_tmp := xmss_sign p prev.2 SK_seed idx PK_seed ADRS    -- Alg. 12, steps 3, 11
    let root := xmss_pkFromSig p idx SIG_tmp prev.2 PK_seed ADRS  -- Alg. 12, steps 5, 14
    (prev.1.push SIG_tmp, root)                                   -- Alg. 12, steps 4, 12

def recoverLayers (p : ParameterSet) (M PK_seed : Block p) (idx_tree idx_leaf : Nat) :
    (j : Nat) → Vector (XmssSig p) j → Block p
  | 0, _ => M
  | j + 1, SIG_HT =>
    let prev := recoverLayers p M PK_seed idx_tree idx_leaf j SIG_HT.pop
    let idx := layerLeaf p idx_tree idx_leaf j                               -- Alg. 13, step 6
    xmss_pkFromSig p idx SIG_HT[j] prev PK_seed (layerAddress p idx_tree j)  -- Alg. 13, steps 1–4, 7–11

end Internal

open Internal

/-! ## Algorithm 12 - ht_sign(M, SK.seed, PK.seed, idx_tree, idx_leaf) -/
def ht_sign (p : ParameterSet) (M SK_seed PK_seed : Block p) (idx_tree idx_leaf : Nat) : HtSig p :=
  (signLayers p M SK_seed PK_seed idx_tree idx_leaf (d p)).1

/-! ## Algorithm 13 - ht_verify(M, SIG_HT, PK.seed, idx_tree, idx_leaf, PK.root) -/
def ht_verify (p : ParameterSet) (M : Block p) (SIG_HT : HtSig p) (PK_seed : Block p)
    (idx_tree idx_leaf : Nat) (PK_root : Block p) : Bool :=
  decide (recoverLayers p M PK_seed idx_tree idx_leaf (d p) SIG_HT = PK_root)  -- Alg. 13, steps 13–17

end Wychelean.Signatures.SLHDSA
