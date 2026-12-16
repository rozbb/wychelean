module

public import Wychelean.Signatures.SLHDSA.Convert
public import Wychelean.Signatures.SLHDSA.Hash

/-! FIPS 205 §5, WOTS+. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

abbrev WotsSig (p : ParameterSet) := Vector (Block p) (len p)

structure TreeAddress where
  layer : UInt8
  tree : UInt64

def TreeAddress.atType (t : TreeAddress) (kind : AddressType) : Address :=
  ⟨t.layer, t.tree, kind⟩

/-! ## Algorithm 5 - chain(X, i, s, PK.seed, ADRS) -/
def chain (p : ParameterSet) (X : Block p) (i : Nat) (pkSeed : Block p)
    (t : TreeAddress) (kp c : UInt32) : Nat → Block p
  | 0 => X
  | s + 1 =>
    let tmp := chain p X i pkSeed t kp c s
    F p pkSeed (t.atType (.wotsHash kp c (i + s).toUInt32)) tmp

/-- Algorithms 6 and 7, WOTS_PRF address. -/
def wotsSecret (p : ParameterSet) (skSeed pkSeed : Block p) (t : TreeAddress)
    (kp c : UInt32) : Block p :=
  PRF p pkSeed skSeed (t.atType (.wotsPRF kp c))

/-- Algorithms 7 and 8, message digits followed by the three checksum digits. -/
def wotsDigits (p : ParameterSet) (M : Block p) : Vector (Fin 16) (len p) :=
  let msg := base_2b M 4 (2 * n p) (by omega)
  let csum := msg.foldl (fun acc x => acc + (15 - x.val)) 0
  let bytes := BitVec.toBytesBE (n := 2) (BitVec.ofNat 16 (csum <<< 4))
  msg ++ base_2b bytes 4 3 (by decide)

def wotsCompress (p : ParameterSet) (pkSeed : Block p) (t : TreeAddress)
    (kp : UInt32) (ends : WotsSig p) : Block p :=
  T p pkSeed (t.atType (.wotsPK kp)) (len p) ends.flatten (by unfold len; omega)

/-! ## Algorithm 6 - wots_pkGen(SK.seed, PK.seed, ADRS) -/
def wots_pkGen (p : ParameterSet) (skSeed pkSeed : Block p) (t : TreeAddress)
    (kp : UInt32) : Block p :=
  wotsCompress p pkSeed t kp <| Vector.ofFn fun i =>
    let c := i.val.toUInt32
    let sk := wotsSecret p skSeed pkSeed t kp c
    chain p sk 0 pkSeed t kp c 15

/-! ## Algorithm 7 - wots_sign(M, SK.seed, PK.seed, ADRS) -/
def wots_sign (p : ParameterSet) (M skSeed pkSeed : Block p) (t : TreeAddress)
    (kp : UInt32) : WotsSig p :=
  let msg := wotsDigits p M
  Vector.ofFn fun i =>
    let c := i.val.toUInt32
    let sk := wotsSecret p skSeed pkSeed t kp c
    chain p sk 0 pkSeed t kp c msg[i.val].val

/-! ## Algorithm 8 - wots_pkFromSig(sig, M, PK.seed, ADRS) -/
def wots_pkFromSig (p : ParameterSet) (sig : WotsSig p) (M pkSeed : Block p)
    (t : TreeAddress) (kp : UInt32) : Block p :=
  let msg := wotsDigits p M
  wotsCompress p pkSeed t kp <| Vector.ofFn fun i =>
    let start := msg[i.val].val
    chain p sig[i.val] start pkSeed t kp i.val.toUInt32 (15 - start)

end Wychelean.Signatures.SLHDSA
