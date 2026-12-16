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
  let bytes := getHexField (n p) j
  let skSeed ← bytes "skSeed"
  let skPrf ← bytes "skPrf"
  let optRand ← bytes "optRand"
  let seed ← bytes "pkSeed"
  let root ← bytes "pkRoot"
  let r ← bytes "R"
  let msg := (← getHexBytes j "message").toVector
  if (← getField Bool j "deterministic") && optRand != seed then
    throw s!"{name} inconsistent signing mode"
  if valid : p.ValidPRFInput msg.size ∧ p.ValidDigestInput msg.size then
    let digest := Hmsg p r seed root msg valid.2
    let parts := splitDigest p digest
    have ha : k p * a p ≤ 8 * mdLen p := by unfold mdLen; omega
    let indices := base_2b parts.md (a p) (k p) ha
    have hk : 0 < k p := by have := k_bounds p; omega
    let first := indices[0].val.toUInt32
    let secret := fors_skGen p skSeed seed parts.tree parts.leaf
    let secrets := Vector.ofFn fun i : Fin (k p) =>
      secret (i.val * 2 ^ a p + indices[i].val).toUInt32
    let tree := fun height i => Address.mk 0 parts.tree (.forsTree parts.leaf height i)
    let leaf := fun i => F p seed (tree 0 i) (secret i)
    let sibling := (first >>> 1) ^^^ 1
    let pair := leaf (2 * sibling) ++ leaf (2 * sibling + 1)
    let auth1 := H p seed (tree 1 sibling) (pair.cast (by omega))
    let addr := fun kind => Address.mk 1 0x8102030405060708 kind
    let blocks := fun (l : Nat) =>
      (Vector.ofFn fun i : Fin l => Vector.replicate (n p) i.val.toUInt8).flatten
    have he : p.ValidPRFInput 0 := by
      intro hf
      have := n_le p
      split <;> omega
    return [
      check s!"{name} signature length" (← getField Nat j "sigBytes") (sigLen p),
      check s!"{name} PRFmsg" r (PRFmsg p skPrf optRand msg valid.1),
      check s!"{name} empty PRFmsg" (← bytes "emptyR") (PRFmsg p skPrf optRand #v[] he),
      check s!"{name} Hmsg" (← getHexField (m p) j "digest") digest,
      check s!"{name} FORS secrets" (← getHexField (k p * n p) j "secrets") secrets.flatten,
      check s!"{name} AUTH[0]" (← bytes "auth0") (leaf (first ^^^ 1)),
      check s!"{name} AUTH[1]" (← bytes "auth1") auth1,
      check s!"{name} PRF" (← bytes "prf") (PRF p seed skPrf (addr (.wotsPRF 2 3))),
      check s!"{name} F" (← bytes "f") (F p seed (addr (.wotsHash 2 3 4)) r),
      check s!"{name} H" (← bytes "h")
        (H p seed (addr (.tree 1 2)) ((r ++ root).cast (by omega))),
      check s!"{name} T_len" (← bytes "t")
        (T p seed (addr (.wotsPK 2)) (len p) (blocks (len p)) (by unfold len; omega)),
      check s!"{name} T_k" (← bytes "roots")
        (T p seed (addr (.forsRoots 2)) (k p) (blocks (k p)) (k_bounds p))
    ]
  throw s!"{name} message too long"

public def hashes : Suite where
  name := "SLH-DSA hash functions"
  verbose := false
  tests := do
    let path := "Wychelean/Signatures/SLHDSA/TestVectors/messages.json"
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let cases ← IO.ofExcept json.getArr?
    let groups ← IO.ofExcept <| cases.toList.mapM fun j => do
      let family ← getField String j "family"
      return (family, ← getField String j "variant", ← getField Bool j "deterministic")
    unless groups.eraseDups.length == 24 do throw (IO.userError "incomplete SLH-DSA coverage")
    unless cases.size == 27 do throw (IO.userError "expected 27 SLH-DSA cases")
    return (← IO.ofExcept (cases.toList.mapM checkCase)).flatten

end Wychelean.Signatures.SLHDSA.Tests
