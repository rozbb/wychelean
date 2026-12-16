module

public import Wychelean.Signatures.SLHDSA.Convert
public import Wychelean.Signatures.SLHDSA.Hash

/-! FIPS 205 §5, WOTS+. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

abbrev WotsSig (p : ParameterSet) := Vector (Block p) (len p)

structure TreeAddress where
  layer : UInt8
  tree : UInt64

def TreeAddress.atType (ADRS : TreeAddress) (kind : AddressType) : Address :=
  ⟨ADRS.layer, ADRS.tree, kind⟩

/-! ## Algorithm 5 - chain(X, i, s, PK.seed, ADRS) -/
def chain (p : ParameterSet) (X : Block p) (i : Nat) (PK_seed : Block p)
    (ADRS : TreeAddress) (kp c : UInt32) : Nat → Block p
  | 0 => X                                                           -- Alg. 5, step 1
  | s + 1 =>
    let tmp := chain p X i PK_seed ADRS kp c s
    F p PK_seed (ADRS.atType (.wotsHash kp c (i + s).toUInt32)) tmp  -- Alg. 5, steps 3–4

/-- Algorithms 6 and 7, WOTS_PRF address. -/
def wotsSecret (p : ParameterSet) (SK_seed PK_seed : Block p) (ADRS : TreeAddress)
    (kp c : UInt32) : Block p :=
  PRF p PK_seed SK_seed (ADRS.atType (.wotsPRF kp c))

/-- Algorithms 7 and 8 share steps 1–7. -/
def wotsDigits (p : ParameterSet) (M : Block p) : Vector (Fin 16) (len p) :=
  let msg := base_2b M 4 (2 * n p) (by omega)                            -- Alg. 7, step 2
  let csum := msg.foldl (fun acc x => acc + (15 - x.val)) 0              -- Alg. 7, steps 1, 3–5
  let bytes := BitVec.toBytesBE (n := 2) (BitVec.ofNat 16 (csum <<< 4))  -- Alg. 7, step 6
  msg ‖ base_2b bytes 4 3 (by decide)                                    -- Alg. 7, step 7

def wotsCompress (p : ParameterSet) (PK_seed : Block p) (ADRS : TreeAddress)
    (kp : UInt32) (ends : WotsSig p) : Block p :=
  T p PK_seed (ADRS.atType (.wotsPK kp)) (len p) ends.flatten (by unfold len; omega)

/-! ## Algorithm 6 - wots_pkGen(SK.seed, PK.seed, ADRS) -/
def wots_pkGen (p : ParameterSet) (SK_seed PK_seed : Block p) (ADRS : TreeAddress)
    (kp : UInt32) : Block p :=
  wotsCompress p PK_seed ADRS kp <| Vector.ofFn fun i =>  -- Alg. 6, steps 4, 10–14
    let c := i.val.toUInt32
    let sk := wotsSecret p SK_seed PK_seed ADRS kp c      -- Alg. 6, steps 5–6
    chain p sk 0 PK_seed ADRS kp c 15                     -- Alg. 6, steps 7–8

/-! ## Algorithm 7 - wots_sign(M, SK.seed, PK.seed, ADRS) -/
def wots_sign (p : ParameterSet) (M SK_seed PK_seed : Block p) (ADRS : TreeAddress)
    (kp : UInt32) : WotsSig p :=
  let msg := wotsDigits p M                           -- Alg. 7, steps 1–7
  Vector.ofFn fun i =>                                -- Alg. 7, step 11
    let c := i.val.toUInt32
    let sk := wotsSecret p SK_seed PK_seed ADRS kp c  -- Alg. 7, steps 12–13
    chain p sk 0 PK_seed ADRS kp c msg[i.val].val     -- Alg. 7, steps 14–15

/-! ## Algorithm 8 - wots_pkFromSig(sig, M, PK.seed, ADRS) -/
def wots_pkFromSig (p : ParameterSet) (sig : WotsSig p) (M PK_seed : Block p)
    (ADRS : TreeAddress) (kp : UInt32) : Block p :=
  let msg := wotsDigits p M                                               -- Alg. 8, steps 1–7
  wotsCompress p PK_seed ADRS kp <| Vector.ofFn fun i =>                  -- Alg. 8, steps 8, 12–16
    let start := msg[i.val].val
    chain p sig[i.val] start PK_seed ADRS kp i.val.toUInt32 (15 - start)  -- Alg. 8, steps 9–10

end Wychelean.Signatures.SLHDSA
