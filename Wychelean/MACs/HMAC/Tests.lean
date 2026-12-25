module

public import Wychelean.MACs.HMAC
public import RunTests.Basic
public import RunTests.Parser.Hex
public import RunTests.Parser.Wycheproof

/-! HMAC known-answer tests. See TestVectors/README.md for sources. -/

namespace Wychelean.MACs.HMAC.Tests

open RunTests RunTests.Parser RunTests.Parser.Wycheproof
open Wychelean.Hashes

private abbrev boundedHash (block digest limit : Nat) : Hash where
  blockBits := block
  digestBits := digest
  bitOrder := .msbFirst
  ValidLength n := n < limit
  hashBits _ _ := Vector.replicate digest false

example : Compatible (boundedHash 512 256 769) := by constructor <;> decide
example : ¬ Compatible (boundedHash 512 256 768) := fun h => absurd h.outerValid (by decide)
example : ¬ Compatible (boundedHash 256 264 521) := fun h => absurd h.fits (by decide)
example : ¬ Compatible (boundedHash 513 256 770) := fun h => absurd h.blockAligned (by decide)
example : ¬ Compatible (boundedHash 512 257 770) := fun h => absurd h.digestAligned (by decide)

/-- Last admissible and first excluded bit lengths under FIPS 198-1 §2.3. -/
private abbrev atBoundary (H : Hash) (limit : Nat) : Prop :=
  ValidText H (limit - 1) ∧ ¬ ValidText H limit

example : atBoundary sha256 (2 ^ 64 - 512) := by decide
example : atBoundary sha512 (2 ^ 128 - 1024) := by decide
example : atBoundary sha3_224 (2 ^ 144 - 1152) := by decide
example : atBoundary sha3_256 (2 ^ 136 - 1088) := by decide
example : atBoundary sha3_384 (2 ^ 104 - 832) := by decide
example : atBoundary sha3_512 (2 ^ 72 - 576) := by decide

example : ValidKey sha256 (2 ^ 64 - 1) ∧ ¬ ValidKey sha256 (2 ^ 64) := by decide
example : ValidKey sha512 (2 ^ 128 - 1) ∧ ¬ ValidKey sha512 (2 ^ 128) := by decide

variable (H : Hash) [Compatible H]

private def evaluate {k n : Nat} (key : ByteVec k) (msg : ByteVec n) : IO (ByteVec (L H)) := do
  if hk : ValidKey H (8 * k) then
    if hm : ValidText H (8 * n) then
      return hmac H key msg hk hm
    else throw (IO.userError "HMAC message too long")
  else throw (IO.userError "HMAC key too long")

/-- NIST sample key bytes 00, 01, … -/
private def key (n : Nat) : ByteVec n := Vector.ofFn fun i => i.val.toUInt8

private def nistSHA3 (short equal long : ByteVec (L H)) (truncated : ByteVec (L H / 2)) :
    IO (List Test) := do
  let name := s!"SHA3-{H.digestBits}"
  let sample := fun (n : Nat) (suffix : String) =>
    evaluate H (key n) ("Sample message for keylen" ++ suffix).toUTF8.data.toVector
  return [
    check s!"{name} #1" short (← sample (L H) "<blocklen"),
    check s!"{name} #2" equal (← sample (B H) "=blocklen"),
    check s!"{name} #3" long (← sample (B H + L H) ">blocklen"),
    check s!"{name} #4" (toHex truncated)
      (toHex ((← sample (L H) "<blocklen, with truncated tag").take truncated.size))
  ]

private def nist : Suite where
  name := "HMAC NIST examples"
  tests := do
    let msg := "Sample message for keylen=blocklen".toUTF8.data.toVector
    let sha2 := [
      check "SHA-256" (hex! "8bb9a1db9806f20df7f77b82138c7914d174d59e13dc4d0169c9057b133e1d62")
        (← evaluate sha256 (key 64) msg),
      check "SHA-512"
        (hex! "fc25e240658ca785b7a811a8d3f7b4ca48cfa26a8a366bf2cd1f836b05fcb024bd36853081811d6cea4216ebad79da1cfcb95ea4586b8a0ce356596a55fb1347")
        (← evaluate sha512 (key 128) msg)
    ]
    let sha3 := [
      nistSHA3 sha3_224
        (hex! "332cfd59347fdb8e576e77260be4aba2d6dc53117b3bfb52c6d18c04")
        (hex! "d8b733bcf66c644a12323d564e24dcf3fc75f231f3b67968359100c7")
        (hex! "078695eecc227c636ad31d063a15dd05a7e819a66ec6d8de1e193e59")
        (hex! "8569c54cbb00a9b78ff1b391b0e5"),
      nistSHA3 sha3_256
        (hex! "4fe8e202c4f058e8dddc23d8c34e467343e23555e24fc2f025d598f558f67205")
        (hex! "68b94e2e538a9be4103bebb5aa016d47961d4d1aa906061313b557f8af2c3faa")
        (hex! "9bcf2c238e235c3ce88404e813bd2f3a97185ac6f238c63d6229a00b07974258")
        (hex! "c8dc7148d8c1423aa549105dafdf9cad"),
      nistSHA3 sha3_384
        (hex! "d588a3c51f3f2d906e8298c1199aa8ff6296218127f6b38a90b6afe2c5617725bc99987f79b22a557b6520db710b7f42")
        (hex! "a27d24b592e8c8cbf6d4ce6fc5bf62d8fc98bf2d486640d9eb8099e24047837f5f3bffbe92dcce90b4ed5b1e7e44fa90")
        (hex! "e5ae4c739f455279368ebf36d4f5354c95aa184c899d3870e460ebc288ef1f9470053f73f7c6da2a71bcaec38ce7d6ac")
        (hex! "25f4bf53606e91af79d24a4bb1fd6aecd44414a30c8ebb0a"),
      nistSHA3 sha3_512
        (hex! "4efd629d6c71bf86162658f29943b1c308ce27cdfa6db0d9c3ce81763f9cbce5f7ebe9868031db1a8f8eb7b6b95e5c5e3f657a8996c86a2f6527e307f0213196")
        (hex! "544e257ea2a3e5ea19a590e6a24b724ce6327757723fe2751b75bf007d80f6b360744bf1b7a88ea585f9765b47911976d3191cf83c039f5ffab0d29cc9d9b6da")
        (hex! "5f464f5e5b7848e3885e49b2c385f0694985d0e38966242dc4a5fe3fea4b37d46b65ceced5dcf59438dd840bab22269f0ba7febdb9fcf74602a35666b2a32915")
        (hex! "7bb06d859257b25ce73ca700df34c5cbef5c898bac91029e0b27975d4e526a08")
    ]
    return sha2 ++ (← sha3.mapM id).flatten

/-- RFC 4231 §4. Case 5 truncates to 128 bits. -/
private def rfcCase {k n t u : Nat} (i : Nat) (key : ByteVec k) (msg : ByteVec n)
    (tag256 : ByteVec t) (tag512 : ByteVec u) : IO (List Test) := do
  let actual {l : Nat} (mac : ByteVec l) :=
    if i = 5 then toHex (mac.take 16) else toHex mac
  return [
    check s!"Case {i} SHA-256" (toHex tag256) (actual (← evaluate sha256 key msg)),
    check s!"Case {i} SHA-512" (toHex tag512) (actual (← evaluate sha512 key msg))
  ]

private def rfc4231 : Suite where
  name := "HMAC RFC 4231"
  tests := do
    let cases := [
      rfcCase 1 (Vector.replicate 20 0x0b)
        "Hi There".toUTF8.data.toVector
        (hex! "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
        (hex! "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cdedaa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854"),
      rfcCase 2 "Jefe".toUTF8.data.toVector
        "what do ya want for nothing?".toUTF8.data.toVector
        (hex! "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
        (hex! "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea2505549758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737"),
      rfcCase 3 (Vector.replicate 20 0xaa)
        (Vector.replicate 50 0xdd)
        (hex! "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe")
        (hex! "fa73b0089d56a284efb0f0756c890be9b1b5dbdd8ee81a3655f83e33b2279d39bf3e848279a722c806b485a47e67c807b946a337bee8942674278859e13292fb"),
      rfcCase 4 (hex! "0102030405060708090a0b0c0d0e0f10111213141516171819")
        (Vector.replicate 50 0xcd)
        (hex! "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b")
        (hex! "b0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3dba91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd"),
      rfcCase 5 (Vector.replicate 20 0x0c)
        "Test With Truncation".toUTF8.data.toVector
        (hex! "a3b6167473100ee06e0c796c2955552b")
        (hex! "415fad6271580a531d4179bc891d87a6"),
      rfcCase 6 (Vector.replicate 131 0xaa)
        "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8.data.toVector
        (hex! "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")
        (hex! "80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f3526b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598"),
      rfcCase 7 (Vector.replicate 131 0xaa)
        "This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.".toUTF8.data.toVector
        (hex! "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2")
        (hex! "e37b6a775dc87dbaa4dfa9f96e5e3ffddebd71f8867289865df5a32d20cdc944b6022cac3c4982b10d5eeb55c3e4de15134676fb6de0446065c97440fa8c6a58")
    ]
    return (← cases.mapM id).flatten

private structure MacCase where
  key : Array UInt8
  msg : Array UInt8
  tag : Array UInt8

private def MacCase.ofJson (j : Lean.Json) : Except String MacCase := do
  return { key := ← getHexBytes j "key", msg := ← getHexBytes j "msg",
           tag := ← getHexBytes j "tag" }

/-- Wycheproof tags use the leftmost `tagSize / 8` bytes (FIPS 198-1 §5). -/
private def wycheproof (alg : String) (count : Nat) : Suite where
  name := s!"HMAC-{alg} Wycheproof"
  verbose := false
  tests := do
    let path := s!"Wychelean/MACs/HMAC/TestVectors/hmac_{alg.toLower.replace "-" "_"}_test.json"
    let file ← parseFile MacCase.ofJson path
    unless file.algorithm == s!"HMAC{alg}" && file.numberOfTests == count do
      throw (IO.userError s!"{path}: unexpected algorithm or test count")
    let mut tests := #[]
    for group in file.groups do
      let keySize ← IO.ofExcept (getField Nat group.header "keySize")
      let tagSize ← IO.ofExcept (getField Nat group.header "tagSize")
      unless group.type == "MacTest" && 0 < tagSize && tagSize ≤ H.digestBits do
        throw (IO.userError s!"{path}: unexpected group type or tag size")
      for c in group.cases do
        let { key, msg, tag } := c.data
        unless keySize == 8 * key.size && tagSize == 8 * tag.size do
          throw (IO.userError s!"{c.name}: lengths disagree with group header")
        let mac ← evaluate H key.toVector msg.toVector
        let actual := mac.take tag.size
        match c.result with
        | .valid => tests := tests.push (check c.name (toHex tag.toVector) (toHex actual))
        | .invalid =>
          tests := tests.push { name := c.name, failure :=
            if actual.toArray == tag then some s!"matched modified tag {toHex actual}" else none }
        | .acceptable => throw (IO.userError s!"{c.name}: unexpected acceptable case")
    return tests.toList

public def suites : List Suite :=
  [nist, rfc4231,
   wycheproof sha256 "SHA256" 174, wycheproof sha512 "SHA512" 174,
   wycheproof sha3_224 "SHA3-224" 172, wycheproof sha3_256 "SHA3-256" 174,
   wycheproof sha3_384 "SHA3-384" 174, wycheproof sha3_512 "SHA3-512" 174]

end Wychelean.MACs.HMAC.Tests
