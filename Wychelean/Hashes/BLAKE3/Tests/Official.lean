module

public import Wychelean.Hashes.BLAKE3.Basic
public import RunTests.Basic
public import RunTests.Parser.Wycheproof

/-!
# BLAKE3 official known-answer tests

The BLAKE3 team's `test_vectors.json`. Each case gives an input length and a 131-byte extended
output for each of `hash`, `keyed_hash` and `derive_key`. The key and the context string are shared
by all cases and given once, at the top of the file. As the file recommends, the first 32 bytes of each
output are also checked against the default-length output.

This is not a Wycheproof file, but it is read with the same JSON field accessors.
-/

namespace Wychelean.Hashes.BLAKE3.Tests

open RunTests
open RunTests.Parser.Wycheproof (getField getHexField)

private def vectorFile : System.FilePath :=
  "Wychelean/Hashes/BLAKE3/TestVectors/test_vectors.json"

/-- Length in bytes of every output in the file. -/
private abbrev extendedLen : Nat := 131

private structure OfficialCase where
  inputLen : Nat
  hash : ByteVec extendedLen
  keyedHash : ByteVec extendedLen
  deriveKey : ByteVec extendedLen

private def OfficialCase.ofJson (j : Lean.Json) : Except String OfficialCase := do
  let inputLen ← getField Nat j "input_len"
  let case : Except String OfficialCase := do
    return { inputLen,
             hash := ← getHexField extendedLen j "hash",
             keyedHash := ← getHexField extendedLen j "keyed_hash",
             deriveKey := ← getHexField extendedLen j "derive_key" }
  case.mapError fun error => s!"input_len {inputLen}: {error}"

private structure OfficialFile where
  key : ByteVec keyLen
  /-- The context string for `derive_key`, as bytes. -/
  context : Array Byte
  cases : Array OfficialCase

private def OfficialFile.parse (text : String) : Except String OfficialFile := do
  let json ← Lean.Json.parse text
  -- Unlike the outputs, the key is an ASCII string rather than hex
  let key := (← getField String json "key").toUTF8.data
  return { key := ← (RunTests.Parser.toFixed keyLen key).mapError fun error =>
             s!"field \"key\": {error}",
           context := (← getField String json "context_string").toUTF8.data,
           cases := ← (← getField (Array Lean.Json) json "cases").mapM OfficialCase.ofJson }

/-- The input for every case: the bytes `0, 1, …, 250`, repeated. -/
private def testInput (n : Nat) : ByteVec n :=
  Vector.ofFn fun i => (i.val % 251).toUInt8

/-- Check one mode of one case, at both the extended and the default output length. -/
private def checkMode (name : String) (inputLen : Nat) (expected : ByteVec extendedLen)
    (extended : ByteVec extendedLen) (default : ByteVec defaultOutLen) : List Test :=
  [ check s!"{name}(len={inputLen}, out={extendedLen})" (toHex expected) (toHex extended),
    check s!"{name}(len={inputLen}, out={defaultOutLen})"
      (toHex (expected.take defaultOutLen)) (toHex default) ]

/-- The official BLAKE3 vectors; `full` adds inputs longer than 10 KiB. -/
public def official (full := false) : Suite where
  name := "BLAKE3 (official test_vectors.json)"
  tests := do
    let text ← IO.FS.readFile vectorFile
    let file ← IO.ofExcept
      ((OfficialFile.parse text).mapError fun error => s!"{vectorFile}: {error}")
    unless file.cases.size == 35 do
      throw (IO.userError s!"{vectorFile}: expected 35 cases, found {file.cases.size}")
    let context := file.context.toVector
    let cases := file.cases.filter fun c => full || c.inputLen ≤ 10240
    let tests ← cases.toList.mapM fun c => do
      let input := testInput c.inputLen
      if h : file.context.size < 2 ^ 64 ∧ c.inputLen < 2 ^ 64 then
        return checkMode "hash" c.inputLen c.hash (hash input h.2 extendedLen) (hash input h.2)
          ++ checkMode "keyedHash" c.inputLen c.keyedHash
            (keyedHash file.key input h.2 extendedLen) (keyedHash file.key input h.2)
          ++ checkMode "deriveKey" c.inputLen c.deriveKey
            (deriveKey context input h.1 h.2 extendedLen) (deriveKey context input h.1 h.2)
      else throw (IO.userError s!"{vectorFile}: vector exceeds the BLAKE3 length bound")
    return tests.flatten

end Wychelean.Hashes.BLAKE3.Tests
