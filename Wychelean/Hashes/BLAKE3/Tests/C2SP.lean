module

public import Wychelean.Hashes.BLAKE3
public import RunTests.Basic

/-!
# BLAKE3 specification known-answer tests

Both examples from the C2SP `BLAKE3@v1.0.0` Appendix
(<https://c2sp.org/BLAKE3@v1.0.0#appendix-test-values>):
- `hash("IETF")`, checking the state after each of the 7 rounds, the compression output and the
  digest
- a 2-chunk `keyed_hash`, checking the chaining value of each chunk and the digest, but not the
  output of every block
-/

namespace Wychelean.Hashes.BLAKE3.Tests
open RunTests

private def wordsToHex (ws : Array UInt32) : String :=
  String.intercalate " " (ws.toList.map fun (w : UInt32) =>
    let hexDigit (n : UInt32) : Char :=
      let d := (n &&& 0xF).toNat
      if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)
    String.ofList [
      hexDigit (w >>> 28), hexDigit (w >>> 24), hexDigit (w >>> 20), hexDigit (w >>> 16),
      hexDigit (w >>> 12), hexDigit (w >>> 8), hexDigit (w >>> 4), hexDigit w
    ])

/-- C2SP `BLAKE3@v1.0.0` Appendix: single-block `hash("IETF")` (7 rounds + digest) and 2-chunk
`keyed_hash` (chunk chaining values + digest). -/
public def c2sp : Suite where
  name := "BLAKE3 (C2SP v1.0.0 appendix)"
  tests := do
    let mut tests := #[]
    -- Example 1: hash("IETF"), checking every intermediate round state and final hash
    let ietf : ByteVec 4 := #v[0x49, 0x45, 0x54, 0x46]
    let m0 := readPaddedBlock ietf.toArray 0
    let flags := Flags.chunkStart ||| Flags.chunkEnd ||| Flags.root
    let expectedRounds : List String := [
      "d7737c52 a0d29b6a d3b4f608 e20caed2 49091c17 b1abb189 961f03ba c3474f4e a7590324 9c110e95 f77c59cc b47c3370 9c1aed89 b7c28f82 bab6db43 e634ca3e",
      "4cce55f2 9cdfa58b 297f68b4 887fd036 4e620c26 321af343 b8e634b0 72737ae9 6f6ecf4a 628788fb df9428c1 a2c42d78 a51ddf7b 6cf97481 72dccb9c 1878acb8",
      "8e99a713 bd202a18 d70c8d18 603ba3ad f411ae76 88ff9580 03db2909 a12e939f 19b81233 69787f12 d2b0c5b7 52034613 21baaea8 84e5fe6d c8c96ae8 422a96d8",
      "eeb6ec2a 22f4289a 64900193 d9f751b3 216a610d f5aadf41 ddf5584d ae312167 c8f40fb3 97f06701 6eee4503 4827825d 3c59d243 473585da 90d24798 c5957f9d",
      "11876617 4a71dc87 23a5b774 185e51fa a1ed35c0 729a3348 6da19311 9716237c f66bbb71 f303cf35 585dd137 e5c9c363 8b2b32ed 6add0d37 12b87a10 f96fde3e",
      "02b010fc 345f4920 ce96e963 018a8afd c0e0faca 651d2baf 0b24a23d d1ffa8fc aa7de2ee d80796c0 ff96b6bd 7cfbf53a 292b8630 8d8e1a78 31c6cb9d b471de23",
      "a4839e1a 064b478f bb47c942 3f4a0350 efd0bb79 61167ed0 356b01f5 b40f5364 ba5d3c99 adadb369 9fcea12a f08a4ddf 7ba07e35 9e94d896 e3dfca24 568e0272"
    ]
    let mut v := initCompressState iv 0 4 flags
    let mut m := m0
    let mut rIdx := 0
    for exp in expectedRounds do
      v := round v m
      m := permute m
      tests := tests.push (check s!"hash(\"IETF\") after round {rIdx}" exp (wordsToHex v.toArray))
      rIdx := rIdx + 1
    let compOut := first8 (compress iv m0 0 4 flags)
    tests := tests.push (check "hash(\"IETF\") compress output"
      "1edea283 abe6f4e6 24896868 cfc04e8f 9470c54c ff82a646 d6b4cbd1 e2815116"
      (wordsToHex compOut.toArray))
    tests := tests.push (check "hash(\"IETF\") digest"
      "83a2de1ee6f4e6ab686889248f4ec0cf4cc5709446a682ffd1cbb4d6165181e2"
      (toHex (hash ietf (by decide))))

    -- Example 2: keyed_hash(0xaa^1024 || 0xbb^1024, key=0xcc^32)
    let keyCC : ByteVec keyLen := Vector.replicate keyLen (0xcc : UInt8)
    let chunkAA : ByteVec chunkLen := Vector.replicate chunkLen (0xaa : UInt8)
    let chunkBB : ByteVec chunkLen := Vector.replicate chunkLen (0xbb : UInt8)
    let chunkCV (chunk : ByteVec chunkLen) (chunkIdx : UInt64) : ChainingValue :=
      processNormalChunk (wordsOfBytesLE (n := 8) keyCC) chunk.toArray chunkIdx Flags.keyedHash
        (by simp)
    tests := tests.push (check "keyed_hash chunk 0 chaining value"
      "29262c25 7bd34920 9f5c3d18 bf3fc32b 3a10e594 9837aef0 67216d78 7384dda8"
      (wordsToHex (chunkCV chunkAA 0).toArray))
    tests := tests.push (check "keyed_hash chunk 1 chaining value"
      "a1df18f4 c3cd10d0 7a695bb0 35f28871 c2e85b18 bf08c8ea d99162be 51be2388"
      (wordsToHex (chunkCV chunkBB 1).toArray))
    tests := tests.push (check "keyed_hash(0xaa^1024 || 0xbb^1024, key=0xcc^32)"
      "34afab3d37b3971642df4b84862c3dfa5c50d5351be79ce33bd924de559f8d05"
      (toHex (keyedHash keyCC (chunkAA ++ chunkBB) (by decide))))
    return tests.toList

end Wychelean.Hashes.BLAKE3.Tests
