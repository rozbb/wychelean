module

public import Wychelean.Utils.Bits
public import Wychelean.Signatures.SLHDSA.Parameters

/-! FIPS 205 §4.2 addresses and §11.2 compressed addresses. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

/-- Each constructor fixes the address type and zeros its unused words. -/
inductive AddressType where
  | wotsHash (keyPair chain hash : UInt32)
  | wotsPK (keyPair : UInt32)
  | tree (height index : UInt32)
  | forsTree (keyPair height index : UInt32)
  | forsRoots (keyPair : UInt32)
  | wotsPRF (keyPair chain : UInt32)
  | forsPRF (keyPair index : UInt32)

/-- Table 2 requires at most 64 tree bits and 8 layer bits. -/
structure Address where
  layer : UInt8
  tree : UInt64
  kind : AddressType

/-- §4.2, ADRS. -/
def Address.toBytes (ADRS : Address) : ByteVec 32 :=
  let word := fun (x : UInt32) => BitVec.toBytesBE (n := 4) x.toBitVec
  let fields := fun (t x y z : UInt32) => word t ‖ word x ‖ word y ‖ word z
  let tail := match ADRS.kind with
    | .wotsHash kp c i => fields 0 kp c i
    | .wotsPK kp => fields 1 kp 0 0
    | .tree h i => fields 2 0 h i
    | .forsTree kp h i => fields 3 kp h i
    | .forsRoots kp => fields 4 kp 0 0
    | .wotsPRF kp c => fields 5 kp c 0
    | .forsPRF kp i => fields 6 kp 0 i
  word ADRS.layer.toUInt32 ‖ word 0 ‖ BitVec.toBytesBE (n := 8) ADRS.tree.toBitVec ‖ tail

/-- FIPS 205 §11.2, Figure 18. -/
def Address.compress (ADRS : Address) : ByteVec 22 :=
  let a := ADRS.toBytes
  #v[a[3]] ‖ a.extract 8 16 ‖ #v[a[19]] ‖ a.extract 20 32

end Wychelean.Signatures.SLHDSA
