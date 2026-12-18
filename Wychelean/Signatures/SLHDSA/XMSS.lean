module

public import Wychelean.Signatures.SLHDSA.WOTS
public import Wychelean.Signatures.SLHDSA.Merkle

/-! FIPS 205 §6, XMSS. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

structure XmssSig (p : ParameterSet) where
  wots : WotsSig p
  auth : Vector (Block p) (h' p)

def xmssLeaf (p : ParameterSet) (SK_seed PK_seed : Block p) (ADRS : TreeAddress) (i : Nat) :=
  wots_pkGen p SK_seed PK_seed ADRS i.toUInt32  -- Alg. 9, steps 2–4

def xmssJoin (p : ParameterSet) (PK_seed : Block p) (ADRS : TreeAddress)
    (z i : Nat) (left right : Block p) :=
  H p PK_seed (ADRS.atType (.tree z.toUInt32 i.toUInt32)) ((left ‖ right).cast (by omega))  -- Alg. 9, steps 8–11

/-! ## §6.1 Algorithm 9 - xmss_node(SK.seed, i, z, PK.seed, ADRS) -/
def xmss_node (p : ParameterSet) (SK_seed : Block p) (i z : Nat) (PK_seed : Block p)
    (ADRS : TreeAddress) : Block p :=
  Merkle.node (xmssLeaf p SK_seed PK_seed ADRS) (xmssJoin p PK_seed ADRS) z i

/-! ## §6.2 Algorithm 10 - xmss_sign(M, SK.seed, idx, PK.seed, ADRS) -/
def xmss_sign (p : ParameterSet) (M SK_seed : Block p) (idx : Nat) (PK_seed : Block p)
    (ADRS : TreeAddress) : XmssSig p := Id.run do
  let mut AUTH := Vector.replicate (h' p) (Vector.replicate (n p) (0 : Byte))
  for j in List.finRange (h' p) do                                 -- Alg. 10, step 1
    let k := Merkle.sibling (idx / 2 ^ j.val)                      -- Alg. 10, step 2
    AUTH := AUTH.set j (xmss_node p SK_seed k j.val PK_seed ADRS)  -- Alg. 10, step 3
  let sig := wots_sign p M SK_seed PK_seed ADRS idx.toUInt32       -- Alg. 10, steps 5–7
  return ⟨sig, AUTH⟩                                               -- Alg. 10, steps 8–9

/-! ## §6.3 Algorithm 11 - xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS) -/
def xmss_pkFromSig (p : ParameterSet) (idx : Nat) (SIG_XMSS : XmssSig p) (M PK_seed : Block p)
    (ADRS : TreeAddress) : Block p :=
  let sig := SIG_XMSS.wots                                       -- Alg. 11, step 3
  let AUTH := SIG_XMSS.auth                                      -- Alg. 11, step 4
  let leaf := wots_pkFromSig p sig M PK_seed ADRS idx.toUInt32   -- Alg. 11, step 5
  Merkle.recover (xmssJoin p PK_seed ADRS) idx leaf (h' p) AUTH  -- Alg. 11, steps 6–19

end Wychelean.Signatures.SLHDSA
