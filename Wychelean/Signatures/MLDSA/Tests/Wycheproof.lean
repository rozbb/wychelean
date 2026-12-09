module

public import Wychelean.Signatures.MLDSA
public import RunTests.Basic
public import RunTests.Parser.Wycheproof

/-!
# ML-DSA Wycheproof vectors

<https://github.com/C2SP/wycheproof/blob/3fa63dd0344abb611f1fb1d77e119938603ea230/doc/mldsa.md>

Two kinds of signing case are not run:
* those flagged `Internal` give the message representative `μ` and no message, so they need a
  variant of ML-DSA.Sign_internal that starts from `μ`, which this specification does not have;
* those flagged `InvalidPrivateKey` expect a private key whose `𝐬₁` or `𝐬₂` is out of range to be
  rejected, which skDecode (FIPS 204, Algorithm 25) does not do.
-/

namespace Wychelean.Signatures.MLDSA.Tests

open RunTests RunTests.Parser RunTests.Parser.Wycheproof

private def vectorDir : System.FilePath := "Wychelean/Signatures/MLDSA/TestVectors"

private def parameterSet : String → Except String ParameterSet
  | "ML-DSA-44" => .ok .ML_DSA_44
  | "ML-DSA-65" => .ok .ML_DSA_65
  | "ML-DSA-87" => .ok .ML_DSA_87
  | other => .error s!"unknown parameter set {other}"

/-- What the specification did with a case's inputs. -/
private inductive Outcome where
  /-- The input was rejected: a length that does not fit the parameter set, a context string that
  is too long, or a signature that does not verify. -/
  | rejected (reason : String)
  /-- The input was accepted; the comparisons against the expected outputs, or a description of
  a malformed fixture. -/
  | accepted (checks : Except String (List Test))

/-- Reinterpret an input as a fixed-length vector, rejecting the case otherwise. -/
private def input (n : Nat) (bytes : Array UInt8) : Except Outcome (Vector UInt8 n) :=
  (toFixed n bytes).mapError .rejected

/-- Combine a case's expected result with the outcome: `invalid` must be rejected; `valid` must
be accepted and match; `acceptable` may be rejected but must match if accepted. A malformed
expected value is a fixture problem, never a pass. -/
private def judge (c : Case α) (run : Except Outcome Unit) : Test :=
  let outcome := match run with
    | .error o => o
    | .ok () => .accepted (.error "no outcome recorded")
  match c.result, outcome with
  | .invalid, .rejected _ => { name := c.name, failure := none }
  | .invalid, .accepted _ => { name := c.name, failure := some "expected the input to be rejected" }
  | .acceptable, .rejected _ => { name := c.name, failure := none }
  | .valid, .rejected reason => { name := c.name, failure := some s!"rejected: {reason}" }
  | _, .accepted (.error problem) => { name := c.name, failure := some s!"fixture: {problem}" }
  | _, .accepted (.ok tests) =>
    { name := c.name,
      failure := (tests.find? (·.failure.isSome)).bind fun t => t.failure.map (s!"{t.name}: {·}") }

/-- Finish a run: the input was accepted, the comparisons are `checks`. -/
private def accept (checks : Except String (List Test)) : Except Outcome Unit :=
  .error (.accepted checks)

/-! ## Signing -/

/-- A group's key pair: the private key that signs, the public key that verifies the result, and
the comparison of a derived public key against the expected one. -/
private structure KeyPair (p : ParameterSet) where
  sk : ByteVec (skLen p)
  pk : Except String (ByteVec (pkLen p))
  checks : List Test

/-- The group's expected public key; `null` when the private key is invalid. -/
private def expectedPk (p : ParameterSet) (group : Lean.Json) : Except String (ByteVec (pkLen p)) := do
  toFixed (pkLen p) (← getHexBytes group "publicKey")

/-- `sign_seed` groups give the seed `ξ` of ML-DSA.KeyGen. -/
private def seedKeyPair (p : ParameterSet) (group : Lean.Json) :
    Except String (Except Outcome (KeyPair p)) := do
  let seed ← getHexBytes group "privateSeed"
  return do
    let ξ ← input 32 seed
    let (pk, sk) := KeyGen p ξ
    return { sk, pk := .ok pk, checks := match expectedPk p group with
      | .ok expected => [check "pk" expected pk]
      | .error problem => [{ name := "pk", failure := some s!"fixture: {problem}" }] }

/-- `sign_noseed` groups give the encoded private key. -/
private def encodedKeyPair (p : ParameterSet) (group : Lean.Json) :
    Except String (Except Outcome (KeyPair p)) := do
  let sk ← getHexBytes group "privateKey"
  return do
    let sk ← input (skLen p) sk
    return { sk, pk := expectedPk p group, checks := [] }

private structure SignCase where
  msg : Option (Array UInt8)
  ctx : Array UInt8
  rnd : Option (Array UInt8)
  sig : Array UInt8

private def SignCase.ofJson (j : Lean.Json) : Except String SignCase := do
  return { msg := ← getHexBytes? j "msg", ctx := (← getHexBytes? j "ctx").getD #[],
           rnd := ← getHexBytes? j "rnd", sig := ← getHexBytes j "sig" }

/-- Sign, compare with the expected signature, and verify the result. A case without `rnd` uses
the deterministic variant. -/
private def SignCase.run (p : ParameterSet) (key : KeyPair p) (c : SignCase) :
    Except Outcome Unit := do
  let some msg := c.msg | accept (.error "case gives no message")
  let rnd ← match c.rnd with
    | none => pure (Vector.replicate 32 0)
    | some rnd => input 32 rnd
  let M := bytesToBits msg.toVector
  let some σ := Sign p key.sk M c.ctx.toVector rnd | throw (.rejected "context string too long")
  accept do
    let sig ← toFixed (sigLen p) c.sig
    let pk ← key.pk
    return key.checks ++
      [check "sig" sig σ, check "verifies" (some true) (Verify p pk M σ c.ctx.toVector)]

/-! ## Verification -/

private structure VerifyCase where
  msg : Array UInt8
  ctx : Array UInt8
  sig : Array UInt8

private def VerifyCase.ofJson (j : Lean.Json) : Except String VerifyCase := do
  return { msg := ← getHexBytes j "msg", ctx := (← getHexBytes? j "ctx").getD #[],
           sig := ← getHexBytes j "sig" }

private def publicKey (p : ParameterSet) (group : Lean.Json) :
    Except String (Except Outcome (ByteVec (pkLen p))) := do
  let pk ← getHexBytes group "publicKey"
  return input (pkLen p) pk

private def VerifyCase.run (p : ParameterSet) (pk : ByteVec (pkLen p)) (c : VerifyCase) :
    Except Outcome Unit := do
  let σ ← input (sigLen p) c.sig
  match Verify p pk (bytesToBits c.msg.toVector) σ c.ctx.toVector with
  | none => throw (.rejected "context string too long")
  | some false => throw (.rejected "signature does not verify")
  | some true => accept (.ok [])

/-! ## Suites -/

/-- The first `limit` cases of each combination of expected result and flags, and every case with
a malformed hint: those exercise each check of Algorithm 21 and are rejected before any hashing. -/
private def sample (limit : Option Nat) (cases : Array (Case α)) : Array (Case α) :=
  match limit with
  | none => cases
  | some n => Id.run do
    let mut kept := #[]
    let mut seen : List (String × Nat) := []
    for c in cases do
      let kind := s!"{c.result} {c.flags}"
      let count := (seen.lookup kind).getD 0
      if count < n || c.flags.contains "InvalidHintsEncoding" then
        kept := kept.push c
        seen := (kind, count + 1) :: seen.filter (·.1 != kind)
    return kept

/-- Run a file's cases against its groups' keys, taking the parameter set from the file header. -/
private def suite {κ : ParameterSet → Type} (file : String) (type : String)
    (ofJson : Lean.Json → Except String α)
    (key : (p : ParameterSet) → Lean.Json → Except String (Except Outcome (κ p)))
    (run : (p : ParameterSet) → κ p → α → Except Outcome Unit)
    (skip : Case α → Bool) (limit : Option Nat) : Suite where
  name := s!"ML-DSA Wycheproof {file}"
  tests := do
    let parsed ← parseFile ofJson (vectorDir / file)
    let p ← IO.ofExcept (parameterSet parsed.algorithm)
    unless file.startsWith s!"mldsa_{parsed.algorithm.drop 7}_" do
      throw (IO.userError s!"{file}: unexpected algorithm {parsed.algorithm}")
    let mut tests := []
    for group in parsed.groups do
      unless group.type == type do
        throw (IO.userError s!"{file}: expected {type} vectors, got {group.type}")
      let key ← IO.ofExcept ((key p group.header).mapError (s!"{file}: {·}"))
      let cases := sample limit (group.cases.filter (!skip ·))
      tests := tests ++ (cases.map fun c => judge c (key >>= (run p · c.data))).toList
    return tests

/-- All nine files for the three parameter sets. A Keccak permutation costs milliseconds in this
specification and each case runs hundreds of them, so by default each group contributes one case
of each combination of expected result and flags, plus every malformed hint; `full` runs every
supported case. Signing cases that supply only the message representative or that expect an
invalid private key to be rejected are not supported. -/
public def wycheproofSuites (full := false) : List Suite := Id.run do
  let limit := if full then none else some 1
  let skipSign (c : Case SignCase) :=
    c.flags.contains "Internal" || c.flags.contains "InvalidPrivateKey"
  let mut suites := []
  for size in ["44", "65", "87"] do
    suites := suites ++ [
      suite s!"mldsa_{size}_sign_seed_test.json" "MlDsaSign" SignCase.ofJson seedKeyPair
        SignCase.run skipSign limit,
      suite s!"mldsa_{size}_sign_noseed_test.json" "MlDsaSign" SignCase.ofJson encodedKeyPair
        SignCase.run skipSign limit,
      suite s!"mldsa_{size}_verify_test.json" "MlDsaVerify" VerifyCase.ofJson publicKey
        VerifyCase.run (fun _ => false) limit ]
  return suites

end Wychelean.Signatures.MLDSA.Tests
