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

/-! ## §5 Algorithm 5 - chain(X, i, s, PK.seed, ADRS) -/
def chain (p : ParameterSet) (X : Block p) (i s : Nat) (PK_seed : Block p)
    (ADRS : TreeAddress) (kp c : UInt32) : Block p := Id.run do
  let mut tmp := X                                           -- Alg. 5, step 1
  for j in List.range' i s do                                -- Alg. 5, step 2
    let hashADRS := ADRS.atType (.wotsHash kp c j.toUInt32)  -- Alg. 5, step 3
    tmp := F p PK_seed hashADRS tmp                          -- Alg. 5, step 4
  return tmp                                                 -- Alg. 5, step 6

/-- Algorithms 7 and 8 share steps 1–7. -/
def wotsDigits (p : ParameterSet) (M : Block p) : Vector (Fin 16) (len p) := Id.run do
  let mut csum := 0                            -- Alg. 7, step 1
  let msg := base_2b M 4 (2 * n p) (by omega)  -- Alg. 7, step 2
  for i in List.finRange (2 * n p) do          -- Alg. 7, step 3
    csum := csum + (15 - msg[i.val].val)       -- Alg. 7, step 4
  csum := csum <<< 4                           -- Alg. 7, step 6
  let bytes := BitVec.toBytesBE (n := 2) (BitVec.ofNat 16 csum)
  return msg ‖ base_2b bytes 4 3 (by decide)   -- Alg. 7, step 7

def wotsCompress (p : ParameterSet) (PK_seed : Block p) (ADRS : TreeAddress)
    (kp : UInt32) (tmp : WotsSig p) : Block p :=
  let wotspkADRS := ADRS.atType (.wotsPK kp)
  T p PK_seed wotspkADRS (len p) tmp.flatten (by unfold len; omega)

/-! ## §5.1 Algorithm 6 - wots_pkGen(SK.seed, PK.seed, ADRS) -/
def wots_pkGen (p : ParameterSet) (SK_seed PK_seed : Block p) (ADRS : TreeAddress)
    (kp : UInt32) : Block p := Id.run do
  let skADRS := fun c => ADRS.atType (.wotsPRF kp c)                   -- Alg. 6, steps 1–3
  let mut tmp := Vector.replicate (len p) (Vector.replicate (n p) (0 : Byte))
  for i in List.finRange (len p) do                                    -- Alg. 6, step 4
    let sk := PRF p PK_seed SK_seed (skADRS i.val.toUInt32)            -- Alg. 6, steps 5–6
    tmp := tmp.set i (chain p sk 0 15 PK_seed ADRS kp i.val.toUInt32)  -- Alg. 6, steps 7–8
  return wotsCompress p PK_seed ADRS kp tmp                            -- Alg. 6, steps 10–14

/-! ## §5.2 Algorithm 7 - wots_sign(M, SK.seed, PK.seed, ADRS) -/
def wots_sign (p : ParameterSet) (M SK_seed PK_seed : Block p) (ADRS : TreeAddress)
    (kp : UInt32) : WotsSig p := Id.run do
  let msg := wotsDigits p M                                                        -- Alg. 7, steps 1–7
  let skADRS := fun c => ADRS.atType (.wotsPRF kp c)                               -- Alg. 7, steps 8–10
  let mut sig := Vector.replicate (len p) (Vector.replicate (n p) (0 : Byte))
  for i in List.finRange (len p) do                                                -- Alg. 7, step 11
    let sk := PRF p PK_seed SK_seed (skADRS i.val.toUInt32)                        -- Alg. 7, steps 12–13
    sig := sig.set i (chain p sk 0 msg[i.val].val PK_seed ADRS kp i.val.toUInt32)  -- Alg. 7, steps 14–15
  return sig                                                                       -- Alg. 7, step 17

/-! ## §5.3 Algorithm 8 - wots_pkFromSig(sig, M, PK.seed, ADRS) -/
def wots_pkFromSig (p : ParameterSet) (sig : WotsSig p) (M PK_seed : Block p)
    (ADRS : TreeAddress) (kp : UInt32) : Block p := Id.run do
  let msg := wotsDigits p M                                                     -- Alg. 8, steps 1–7
  let mut tmp := Vector.replicate (len p) (Vector.replicate (n p) (0 : Byte))
  for i in List.finRange (len p) do                                             -- Alg. 8, step 8
    let c := i.val.toUInt32                                                     -- Alg. 8, step 9
    let start := msg[i.val].val
    tmp := tmp.set i (chain p sig[i.val] start (15 - start) PK_seed ADRS kp c)  -- Alg. 8, step 10
  return wotsCompress p PK_seed ADRS kp tmp                                     -- Alg. 8, steps 12–16

end Wychelean.Signatures.SLHDSA
