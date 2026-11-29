module

public import Wychelean.Utils.Bitwise
public import Wychelean.Utils.Bytes

/-!
# BLAKE3
Specification of the BLAKE3 hashing framework as defined in C2SP `BLAKE3@v1.0.0`:
<https://c2sp.org/BLAKE3@v1.0.0>

Covers the compression function (§3), chunk and binary Merkle tree processing (§4.1–§4.3),
extendable output (§4.4), and all three modes (§1.1):
- `hash` (unkeyed hashing / XOF)
- `keyedHash` (32-byte keyed MAC / PRF)
- `deriveKey` / `deriveKeyStr` (two-phase KDF)
-/

@[expose] public section

namespace Wychelean.Hashes.BLAKE3

/-! ## Constants (§2) -/

/-- Size in bytes of a compression block (§3.1). -/
abbrev blockLen : Nat := 64
/-- Size in bytes of a tree leaf chunk (§4.2). -/
abbrev chunkLen : Nat := 1024
/-- Size in bytes of a key / chaining value (§4.1). -/
abbrev keyLen : Nat := 32
/-- Default output length in bytes (§1.1). -/
abbrev outLen : Nat := 32
/-- Number of rounds in the compression function (§3.3). -/
abbrev numRounds : Nat := 7

/-- An 8-word (256-bit) chaining value or key (§3.1, §4.1). -/
abbrev ChainingValue := Vector UInt32 8
/-- A 16-word (512-bit) message block (§3.1). -/
abbrev BlockWords := Vector UInt32 16
/-- A 16-word (512-bit) internal compression state (§3.3). -/
abbrev State := Vector UInt32 16

/-- Initial value `IV[0..7]` (§2.2), identical to the SHA-256 IV. -/
def iv : ChainingValue :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Message word permutation applied after each round (§2.3). -/
def msgPermutation : Vector (Fin 16) 16 :=
  #v[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-! Domain-separation flags passed to the compression function (§2.4). -/
namespace Flags
def chunkStart : UInt32 := 0x01
def chunkEnd : UInt32 := 0x02
def parent : UInt32 := 0x04
def root : UInt32 := 0x08
def keyedHash : UInt32 := 0x10
def deriveKeyContext : UInt32 := 0x20
def deriveKeyMaterial : UInt32 := 0x40
end Flags

/-! ## Little-endian words and bytes (§2.1) -/

/-- Read `4 * n` bytes as `n` little-endian 32-bit words (§2.1). -/
def wordsOfBytesLE {n : Nat} (v : ByteVec (4 * n)) : Vector UInt32 n :=
  Vector.ofFn fun i =>
    let b0 := v[4 * i.val].toUInt32
    let b1 := v[4 * i.val + 1].toUInt32
    let b2 := v[4 * i.val + 2].toUInt32
    let b3 := v[4 * i.val + 3].toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Write `n` little-endian 32-bit words as `4 * n` bytes (§2.1). -/
def wordsToBytesLE {n : Nat} (ws : Vector UInt32 n) : ByteVec (4 * n) :=
  Vector.ofFn fun i => (ws[i.val / 4] >>> (8 * (i.val % 4)).toUInt32).toUInt8

/-- Read up to `blockLen` bytes starting at `offset` in `input` (clamped at `limit`), zero-padding
any remaining bytes to 64 bytes and decoding as 16 little-endian 32-bit words (§3.1, §4.2). -/
def readPaddedBlock (input : Array Byte) (offset limit : Nat) : BlockWords :=
  let byteAt (j : Nat) : UInt32 :=
    let idx := offset + j
    if h : idx < limit ∧ idx < input.size then input[idx].toUInt32 else 0
  Vector.ofFn fun i =>
    let base := 4 * i.val
    byteAt base ||| (byteAt (base + 1) <<< 8) |||
      (byteAt (base + 2) <<< 16) ||| (byteAt (base + 3) <<< 24)

/-! ## Compression function (§3) -/

/-- Quarter-round mixing function `G(v, a, b, c, d, x, y)` (§3.2). -/
def g (v : State) (a b c d : Fin 16) (x y : UInt32) : State :=
  let va := v[a] + v[b] + x
  let vd := (v[d] ^^^ va).rotr 16
  let vc := v[c] + vd
  let vb := (v[b] ^^^ vc).rotr 12
  let va := va + vb + y
  let vd := (vd ^^^ va).rotr 8
  let vc := vc + vd
  let vb := (vb ^^^ vc).rotr 7
  (((v.set a va).set b vb).set c vc).set d vd

/-- One round of `BLAKE3_COMPRESS`: four column quarter-rounds followed by four diagonal
quarter-rounds (§3.3). -/
def round (v : State) (m : BlockWords) : State :=
  v
  |> fun s => g s 0 4 8 12 m[0] m[1]
  |> fun s => g s 1 5 9 13 m[2] m[3]
  |> fun s => g s 2 6 10 14 m[4] m[5]
  |> fun s => g s 3 7 11 15 m[6] m[7]
  |> fun s => g s 0 5 10 15 m[8] m[9]
  |> fun s => g s 1 6 11 12 m[10] m[11]
  |> fun s => g s 2 7 8 13 m[12] m[13]
  |> fun s => g s 3 4 9 14 m[14] m[15]

/-- Permute a 16-word message block according to `msgPermutation` (§2.3). -/
def permute (m : BlockWords) : BlockWords :=
  Vector.ofFn fun i => m[msgPermutation[i]]

/-- Initial 16-word state of `BLAKE3_COMPRESS` before the 7 rounds (§3.3). -/
def initCompressState (h : ChainingValue) (t : UInt64) (len : UInt32) (flags : UInt32) : State :=
  let tLo : UInt32 := t.toUInt32
  let tHi : UInt32 := (t >>> 32).toUInt32
  #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
     iv[0], iv[1], iv[2], iv[3], tLo, tHi, len, flags]

/-- `BLAKE3_COMPRESS(h, m, t, len, flags)` returning the full 16-word output state (§3.3). -/
def compress (h : ChainingValue) (m : BlockWords) (t : UInt64) (len : UInt32) (flags : UInt32) :
    State :=
  let (v, _) := Fin.foldl numRounds (fun (v, m) _ => (round v m, permute m))
    (initCompressState h t len flags, m)
  Vector.ofFn fun i =>
    if hi : i.val < 8 then
      v[i.val] ^^^ v[i.val + 8]
    else
      v[i.val] ^^^ h[i.val - 8]

/-- Truncate a 16-word compression output to its first 8 words `v[0..7]` (§3.3). -/
def first8 (s : State) : ChainingValue :=
  Vector.ofFn fun i => s[i.val]

/-! ## Tree mode of operation (§4) -/

/-- A deferred compression representing either an internal node (producing a 32-byte chaining value)
or the root node (producing extendable output bytes by incrementing the output block counter
`t`) (§4.2–§4.4). -/
structure Output where
  inputCV : ChainingValue
  blockWords : BlockWords
  counter : UInt64
  dataLen : UInt32
  flags : UInt32

/-- Chaining value of a non-root node: the truncated 8-word compression output (§3.3, §4.2). -/
def Output.chainingValue (o : Output) : ChainingValue :=
  first8 (compress o.inputCV o.blockWords o.counter o.dataLen o.flags)

/-- One 64-byte root output block at output block counter `outputBlockCounter` (§4.4). -/
def Output.rootOutputBlock (o : Output) (outputBlockCounter : UInt64) : ByteVec blockLen :=
  wordsToBytesLE (compress o.inputCV o.blockWords outputBlockCounter o.dataLen
    (o.flags ||| Flags.root))

/-- Produce `len` bytes of extendable output from a root `Output` (§4.4). -/
def Output.rootOutputBytes (o : Output) (len : Nat) : ByteVec len :=
  let numBlocks := (len + blockLen - 1) / blockLen
  let blocks : Array (ByteVec blockLen) :=
    Array.ofFn fun (i : Fin numBlocks) => o.rootOutputBlock i.val.toUInt64
  Vector.ofFn fun (i : Fin len) =>
    have hb : i.val / blockLen < blocks.size := by
      simp only [blocks, Array.size_ofFn, numBlocks, blockLen]
      omega
    blocks[i.val / blockLen][i.val % blockLen]'(Nat.mod_lt _ (by decide))

/-- Process one chunk (`input[start .. stop]`, with `stop - start ≤ chunkLen`) at index
`chunkCounter`, returning its final block as an `Output` (§4.2). -/
def chunkOutput (key : ChainingValue) (input : Array Byte) (start stop : Nat)
    (chunkCounter : UInt64) (modeFlags : UInt32) : Output :=
  let len := stop - start
  let numBlocks := max 1 ((len + blockLen - 1) / blockLen)
  let initCV := Fin.foldl (numBlocks - 1) (fun cv i =>
    let bStart := start + i.val * blockLen
    let bWords := readPaddedBlock input bStart stop
    let flags := modeFlags ||| (if i.val == 0 then Flags.chunkStart else 0)
    first8 (compress cv bWords chunkCounter blockLen.toUInt32 flags)) key
  let lastIdx := numBlocks - 1
  let lastStart := start + lastIdx * blockLen
  let lastLen := if len == 0 then 0 else stop - lastStart
  let lastWords := readPaddedBlock input lastStart stop
  let lastFlags :=
    modeFlags ||| Flags.chunkEnd ||| (if lastIdx == 0 then Flags.chunkStart else 0)
  { inputCV := initCV
    blockWords := lastWords
    counter := chunkCounter
    dataLen := lastLen.toUInt32
    flags := lastFlags }

/-- Combine two 8-word child chaining values into a parent `Output` (§4.3.1). -/
def parentOutput (key : ChainingValue) (leftCV rightCV : ChainingValue) (modeFlags : UInt32) :
    Output :=
  let blockWords : BlockWords :=
    Vector.ofFn fun i => if h : i.val < 8 then leftCV[i.val] else rightCV[i.val - 8]
  { inputCV := key
    blockWords := blockWords
    counter := 0
    dataLen := blockLen.toUInt32
    flags := Flags.parent ||| modeFlags }

/-- Number of chunks in the left subtree of a tree with `numChunks > 1` chunks: the largest power
of two strictly less than `numChunks`, ensuring left subtrees are full and big (§4.3.2). -/
def leftSubtreeChunks (numChunks : Nat) : Nat :=
  2 ^ Nat.log2 (numChunks - 1)

private theorem leftSubtreeChunks_pos {n : Nat} : 0 < leftSubtreeChunks n :=
  Nat.two_pow_pos _

private theorem leftSubtreeChunks_lt {n : Nat} (hn : 1 < n) : leftSubtreeChunks n < n := by
  unfold leftSubtreeChunks
  have h1 : n - 1 ≠ 0 := by omega
  have hle : 2 ^ Nat.log2 (n - 1) ≤ n - 1 := Nat.log2_self_le h1
  omega

/-- Compute the root `Output` of the subtree covering `numChunks` consecutive chunks starting at
chunk index `firstChunk` (§4.3.2). -/
def treeOutput (key : ChainingValue) (input : Array Byte) (modeFlags : UInt32)
    (firstChunk numChunks : Nat) : Output :=
  if h : numChunks ≤ 1 then
    let start := firstChunk * chunkLen
    let stop := min input.size (start + chunkLen)
    chunkOutput key input start stop firstChunk.toUInt64 modeFlags
  else
    have hn : 1 < numChunks := by omega
    have hlt : leftSubtreeChunks numChunks < numChunks := leftSubtreeChunks_lt hn
    have hpos : 0 < leftSubtreeChunks numChunks := leftSubtreeChunks_pos
    let leftN := leftSubtreeChunks numChunks
    let leftCV := (treeOutput key input modeFlags firstChunk leftN).chainingValue
    let rightCV :=
      (treeOutput key input modeFlags (firstChunk + leftN) (numChunks - leftN)).chainingValue
    parentOutput key leftCV rightCV modeFlags
termination_by numChunks

/-- Compute the root `Output` for an arbitrary byte array in a given mode (§4). -/
def rootOutput (key : ChainingValue) (input : Array Byte) (modeFlags : UInt32) : Output :=
  let numChunks := max 1 ((input.size + chunkLen - 1) / chunkLen)
  treeOutput key input modeFlags 0 numChunks

/-! ## Hashing modes (§1.1, §4.1, §4.4) -/

/-- Unkeyed BLAKE3 hashing (`hash`), returning `outputLen` bytes (default 32) (§1.1, §4.4). -/
def hash {n : Nat} (input : ByteVec n) (outputLen : Nat := outLen) : ByteVec outputLen :=
  (rootOutput iv input.toArray 0).rootOutputBytes outputLen

/-- Keyed BLAKE3 hashing (`keyed_hash`) with a 32-byte key, returning `outputLen` bytes
(default 32) (§1.1, §4.1, §4.4). -/
def keyedHash {n : Nat} (key : ByteVec keyLen) (input : ByteVec n) (outputLen : Nat := outLen) :
    ByteVec outputLen :=
  let keyWords := wordsOfBytesLE (n := 8) key
  (rootOutput keyWords input.toArray Flags.keyedHash).rootOutputBytes outputLen

/-- BLAKE3 key derivation (`derive_key`) from a byte-vector context and key material, returning
`outputLen` bytes (default 32) (§1.1, §4.1, §4.4). -/
def deriveKey {c n : Nat} (context : ByteVec c) (keyMaterial : ByteVec n)
    (outputLen : Nat := outLen) : ByteVec outputLen :=
  let contextKey :=
    wordsOfBytesLE (n := 8)
      ((rootOutput iv context.toArray Flags.deriveKeyContext).rootOutputBytes keyLen)
  (rootOutput contextKey keyMaterial.toArray Flags.deriveKeyMaterial).rootOutputBytes outputLen

/-- BLAKE3 key derivation (`derive_key`) with a UTF-8 context string (§1.1, §4.1). -/
def deriveKeyStr {n : Nat} (context : String) (keyMaterial : ByteVec n)
    (outputLen : Nat := outLen) : ByteVec outputLen :=
  deriveKey context.toUTF8.data.toVector keyMaterial outputLen

end Wychelean.Hashes.BLAKE3
