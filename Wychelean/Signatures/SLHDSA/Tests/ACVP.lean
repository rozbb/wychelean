module

public import Wychelean.Signatures.SLHDSA
public import RunTests.Basic
public import RunTests.Parser.Wycheproof

/-! NIST ACVP SLH-DSA-sigGen-FIPS205 prompt and expected result files. -/

namespace Wychelean.Signatures.SLHDSA.Tests.ACVP

open Lean RunTests.Parser RunTests.Parser.Wycheproof

private def parameters (name : String) : Except String ParameterSet := do
  let ["SLH", "DSA", family, variant] := name.splitOn "-" | throw s!"unknown parameter set {name}"
  let f ← match family with
    | "SHA2" => pure Family.sha2
    | "SHAKE" => pure Family.shake
    | _ => throw s!"unknown hash family {family}"
  let v ← match variant with
    | "128s" => pure Variant.s128
    | "128f" => pure Variant.f128
    | "192s" => pure Variant.s192
    | "192f" => pure Variant.f192
    | "256s" => pure Variant.s256
    | "256f" => pure Variant.f256
    | _ => throw s!"unknown variant {variant}"
  return ⟨f, v⟩

private def preHash : String → Except String PreHash
  | "SHA2-224" => .ok .sha224
  | "SHA2-256" => .ok .sha256
  | "SHA2-384" => .ok .sha384
  | "SHA2-512" => .ok .sha512
  | "SHA2-512/224" => .ok .sha512_224
  | "SHA2-512/256" => .ok .sha512_256
  | "SHA3-224" => .ok .sha3_224
  | "SHA3-256" => .ok .sha3_256
  | "SHA3-384" => .ok .sha3_384
  | "SHA3-512" => .ok .sha3_512
  | "SHAKE-128" => .ok .shake128
  | "SHAKE-256" => .ok .shake256
  | alg => .error s!"unknown pre-hash {alg}"

private def hex (j : Json) (key : String) : Except String (Array Byte) := do
  parse readHex (← getField String j key).toLower

public structure Case where
  id : Nat
  p : ParameterSet
  sk : SecretKey p
  addrnd : Option (Block p)
  message : Array Byte
  signature : ByteVec (sigLen p)

private def message (group t : Json) : Except String (Array Byte) := do
  let msg ← hex t "message"
  match ← getField String group "signatureInterface" with
  | "internal" => return msg
  | "external" =>
    let ctx := (← hex t "context").toVector
    if hc : ctx.size ≤ 255 then
      match ← getField String group "preHash" with
      | "pure" => return (pureMessage msg.toVector ctx hc).toArray
      | "preHash" =>
        let ph ← preHash (← getField String t "hashAlg")
        if hv : ph.Valid msg.size then return (ph.message msg.toVector ctx hc hv).toArray
        throw "pre-hash input too long"
      | mode => throw s!"unknown preHash {mode}"
    throw "context too long"
  | api => throw s!"unknown signatureInterface {api}"

private def parseCase (p : ParameterSet) (id : Nat) (group t answer : Json) : Except String Case := do
  let sk ← toFixed (4 * n p) (← hex t "sk")
  let parts := Internal.chunks 4 (n p) sk
  let key : SecretKey p := ⟨parts[0], parts[1], ⟨parts[2], parts[3]⟩⟩
  let rand ← if ← getField Bool group "deterministic" then pure none
    else some <$> toFixed (n p) (← hex t "additionalRandomness")
  let sig ← toFixed (sigLen p) (← hex answer "signature")
  return ⟨id, p, key, rand, ← message group t, sig⟩

public def read (file : String) : IO Json := do
  let dir := "Wychelean/Signatures/SLHDSA/TestVectors"
  IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/{file}"))

private def groups (j : Json) : Except String (Array Json) := do
  unless (← getField Nat j "vsId") == 53 && (← getField String j "algorithm") == "SLH-DSA" &&
      (← getField String j "mode") == "sigGen" && (← getField String j "revision") == "FIPS205" do
    throw "unexpected SLH-DSA vector set"
  getField (Array Json) j "testGroups"

public def parseVectors (prompt expected : Json) : Except String (Array Case) := do
  let inputs ← groups prompt
  let outputs ← groups expected
  unless inputs.size == 72 && outputs.size == inputs.size do throw "expected 72 paired groups"
  let mut cases := #[]
  for g in inputs, r in outputs, i in [1:inputs.size + 1] do
    unless (← getField Nat g "tgId") == i && (← getField Nat r "tgId") == i do
      throw s!"expected tgId {i}"
    let p ← parameters (← getField String g "parameterSet")
    let tests ← getField (Array Json) g "tests"
    let answers ← getField (Array Json) r "tests"
    unless tests.size == answers.size do throw s!"tgId {i} has mismatched counts"
    for t in tests, answer in answers do
      let id := cases.size + 1
      unless (← getField Nat t "tcId") == id && (← getField Nat answer "tcId") == id do
        throw s!"expected tcId {id}"
      let v ← (parseCase p id g t answer).mapError fun e => s!"tcId {id}: {e}"
      cases := cases.push v
  unless cases.size == 624 do throw s!"expected 624 cases, found {cases.size}"
  return cases

end Wychelean.Signatures.SLHDSA.Tests.ACVP
