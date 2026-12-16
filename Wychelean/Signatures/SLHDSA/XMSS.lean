module

public import Wychelean.Signatures.SLHDSA.WOTS
public import Wychelean.Signatures.SLHDSA.Merkle

/-! FIPS 205 §6, XMSS. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

structure XmssSig (p : ParameterSet) where
  wots : WotsSig p
  auth : Vector (Block p) (h' p)

def xmssLeaf (p : ParameterSet) (skSeed pkSeed : Block p) (t : TreeAddress) (i : Nat) :=
  wots_pkGen p skSeed pkSeed t i.toUInt32                                                 -- Alg. 9, steps 2–4

def xmssJoin (p : ParameterSet) (pkSeed : Block p) (t : TreeAddress)
    (z i : Nat) (left right : Block p) :=
  H p pkSeed (t.atType (.tree z.toUInt32 i.toUInt32)) ((left ++ right).cast (by omega))   -- Alg. 9, steps 8–11

/-! ## Algorithm 9 - xmss_node(SK.seed, i, z, PK.seed, ADRS) -/
def xmss_node (p : ParameterSet) (skSeed : Block p) (i z : Nat) (pkSeed : Block p)
    (t : TreeAddress) : Block p :=
  Merkle.node (xmssLeaf p skSeed pkSeed t) (xmssJoin p pkSeed t) z i

/-! ## Algorithm 10 - xmss_sign(M, SK.seed, idx, PK.seed, ADRS) -/
def xmss_sign (p : ParameterSet) (M skSeed : Block p) (idx : Nat) (pkSeed : Block p)
    (t : TreeAddress) : XmssSig p :=
  let auth := Merkle.auth (xmssLeaf p skSeed pkSeed t) (xmssJoin p pkSeed t) idx (h' p)   -- Alg. 10, steps 1–4
  let sig := wots_sign p M skSeed pkSeed t idx.toUInt32                                   -- Alg. 10, steps 5–7
  ⟨sig, auth⟩                                                                             -- Alg. 10, step 8

/-! ## Algorithm 11 - xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS) -/
def xmss_pkFromSig (p : ParameterSet) (idx : Nat) (sig : XmssSig p) (M pkSeed : Block p)
    (t : TreeAddress) : Block p :=
  let leaf := wots_pkFromSig p sig.wots M pkSeed t idx.toUInt32     -- Alg. 11, step 5
  Merkle.recover (xmssJoin p pkSeed t) idx leaf (h' p) sig.auth     -- Alg. 11, steps 6–19

end Wychelean.Signatures.SLHDSA
