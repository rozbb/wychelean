module

public import Wychelean.MACs.Poly1305.Basic
public import Wychelean.StreamCiphers.ChaCha.Basic
public import RunTests.Basic
public import RunTests.Parser.Wycheproof

/-!
# Poly1305 Wycheproof known-answer tests

Project Wycheproof has no vectors for Poly1305 alone, so this uses the tags of its
AEAD_CHACHA20_POLY1305 suite, which includes edge cases for the Poly1305 key, accumulator and tag.
For each case the one-time key is derived from the ChaCha20 key and nonce (RFC 8439 §2.6) and the
additional data and ciphertext are framed into the message to authenticate (§2.8). The
encryption itself is not checked.

A `valid` case must give the tag in the file, and an `invalid` case must give a different one: these
are the `ModifiedTag` cases. The remaining `invalid` cases have an invalid AEAD nonce length (§2.8)
and no expected tag. They are not reported as tests, but the last test checks how many there are.
Any other combination of result and flags is an error.
-/

namespace Wychelean.MACs.Poly1305.Tests

open RunTests
open RunTests.Parser.Wycheproof
open StreamCiphers.ChaCha (chacha20Block nonceBytes)

private def vectorFile : System.FilePath :=
  "Wychelean/MACs/Poly1305/TestVectors/wycheproof_chacha20_poly1305_test.json"

/-! ## One-time key and message framing -/

/-- `poly1305_key_gen(key, nonce)`: the first 32 bytes of ChaCha20 block zero (§2.6.1). -/
private def poly1305KeyGen (key : ByteVec StreamCiphers.ChaCha.keyBytes)
    (nonce : ByteVec nonceBytes) : ByteVec keyBytes :=
  (chacha20Block key 0 nonce).extract 0 keyBytes

/-- `pad16(x)`: the zero bytes that bring `x` to a multiple of 16 bytes (§2.8.1). -/
private def pad16 (x : Array UInt8) : Array UInt8 :=
  if x.size % 16 = 0 then #[] else Array.replicate (16 - x.size % 16) 0

/-- `num_to_8_le_bytes` (§2.8.1). -/
private def numTo8LEBytes (n : Nat) : ByteVec 8 := BitVec.toBytesLE (BitVec.ofNat (8 * 8) n)

/-- `mac_data`, the message that the AEAD authenticates (§2.8.1). -/
private def macData (aad ciphertext : Array UInt8) : Array UInt8 :=
  aad ++ pad16 aad ++ ciphertext ++ pad16 ciphertext
    ++ (numTo8LEBytes aad.size).toArray ++ (numTo8LEBytes ciphertext.size).toArray

/-! ## Cases -/

/-- The plaintext is omitted because the MAC authenticates the ciphertext. -/
private structure AeadCase where
  key : ByteVec StreamCiphers.ChaCha.keyBytes
  iv : Array UInt8
  aad : Array UInt8
  ct : Array UInt8
  tag : Array UInt8

private def AeadCase.ofJson (j : Lean.Json) : Except String AeadCase := do
  return { key := ← getHexField _ j "key",
           iv := ← getHexBytes j "iv",
           aad := ← getHexBytes j "aad",
           ct := ← getHexBytes j "ct",
           tag := ← getHexBytes j "tag" }

private def checkCase (c : Case AeadCase) : Except String Test := do
  let nonce ← RunTests.Parser.toFixed nonceBytes c.data.iv
  let tag ← RunTests.Parser.toFixed tagBytes c.data.tag
  let otk := poly1305KeyGen c.data.key nonce
  let actual := poly1305Mac (macData c.data.aad c.data.ct).toVector otk
  return match c.result with
    | .valid => check c.name tag actual
    | .invalid =>
      { name := c.name,
        failure := if actual == tag then some s!"invalid, but the tag {tag} matches" else none }
    | .acceptable =>
      { name := c.name, failure := some "acceptable cases are not expected in this file" }

/-- The Wycheproof ChaCha20-Poly1305 vectors, with their tags checked against `poly1305Mac`. -/
public def wycheproof : Suite where
  name := "Poly1305 (Wycheproof ChaCha20-Poly1305 tags)"
  tests := do
    let file ← parseFile AeadCase.ofJson vectorFile
    unless file.algorithm == "CHACHA20-POLY1305" do
      throw (IO.userError s!"{vectorFile}: unexpected algorithm {file.algorithm}")
    let mut tests := #[]
    let mut valid := 0
    let mut modifiedTag := 0
    let mut otherNonceSize := 0
    for group in file.groups do
      unless group.type == "AeadTest" do
        throw (IO.userError s!"{vectorFile}: unexpected group type {group.type}")
      for c in group.cases do
        if c.data.iv.size == nonceBytes then
          tests := tests.push (← IO.ofExcept (checkCase c))
          if c.result == .valid then valid := valid + 1
          else if c.result == .invalid && c.flags == #["ModifiedTag"] then
            modifiedTag := modifiedTag + 1
          else throw (IO.userError s!"{vectorFile}: {c.name}: unexpected result or flags")
        else
          unless c.result == .invalid && c.flags == #["InvalidNonceSize"] && c.data.tag.isEmpty do
            throw (IO.userError s!"{vectorFile}: {c.name}: unexpected {c.data.iv.size}-byte nonce")
          otherNonceSize := otherNonceSize + 1
    return tests.toList ++
      [check "number of cases (valid, modified tag, not checked because of the nonce size)"
        (256, 60, 9) (valid, modifiedTag, otherNonceSize)]

end Wychelean.MACs.Poly1305.Tests
