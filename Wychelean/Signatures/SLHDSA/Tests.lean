module

public import Wychelean.Signatures.SLHDSA
public import RunTests.Basic
public import RunTests.Parser.Wycheproof

/-! FIPS 205 §11. See TestVectors/README.md for the source of each field. -/

namespace Wychelean.Signatures.SLHDSA.Tests

open RunTests RunTests.Parser.Wycheproof

private def checkCase (j : Lean.Json) : Except String (List Test) := do
  let family ← match ← getField String j "family" with
    | "SHA2" => pure Family.sha2
    | "SHAKE" => pure Family.shake
    | _ => throw "unknown SLH-DSA family"
  let variant ← match ← getField String j "variant" with
    | "128s" => pure Variant.s128
    | "128f" => pure Variant.f128
    | "192s" => pure Variant.s192
    | "192f" => pure Variant.f192
    | "256s" => pure Variant.s256
    | "256f" => pure Variant.f256
    | _ => throw "unknown SLH-DSA variant"
  let p : ParameterSet := ⟨family, variant⟩
  let name := s!"tcId {← getField Nat j "tcId"}"
  let bytes := getHexField p.n j
  let skPrf ← bytes "skPrf"
  let optRand ← bytes "optRand"
  let seed ← bytes "pkSeed"
  let root ← bytes "pkRoot"
  let r ← bytes "R"
  let msg := (← getHexBytes j "message").toVector
  let addr := fun kind => Address.mk 1 0x01020304050607 kind
  let blocks := (Vector.replicate p.len r).flatten
  if h : p.ValidMessage msg.size then
    let digest := Hmsg p r seed root msg h
    let parts := splitDigest p digest
    let first := (BitVec.ofBytesBE parts.md).toNat >>> (8 * p.mdBytes - p.params.a)
    let secret := fors_skGen p (← bytes "skSeed") seed parts.tree parts.leaf first.toUInt32
    return [
      check s!"{name} signature length" (← getField Nat j "sigBytes") p.sigBytes,
      check s!"{name} PRFmsg" r (PRFmsg p skPrf optRand msg h),
      check s!"{name} Hmsg" (← getHexField p.m j "digest") digest,
      check s!"{name} first FORS secret" (← bytes "firstSecret") secret,
      check s!"{name} PRF" (← bytes "prf") (PRF p seed skPrf (addr (.wotsPRF 2 3))),
      check s!"{name} F" (← bytes "f") (F p seed (addr (.wotsHash 2 3 4)) r),
      check s!"{name} H" (← bytes "h")
        (H p seed (addr (.tree 1 2)) ((r ++ root).cast (by omega))),
      check s!"{name} T" (← bytes "t") (T p seed (addr (.wotsPK 2)) p.len blocks (by omega))
    ]
  throw s!"{name} message too long"

private def hashes : Suite where
  name := "SLH-DSA hash functions"
  verbose := false
  tests := do
    let path := "Wychelean/Signatures/SLHDSA/TestVectors/messages.json"
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let cases ← IO.ofExcept json.getArr?
    unless cases.size == 24 do throw (IO.userError "expected 24 SLH-DSA cases")
    return (← IO.ofExcept (cases.toList.mapM checkCase)).flatten

public def suites : List Suite := [hashes]

end Wychelean.Signatures.SLHDSA.Tests
