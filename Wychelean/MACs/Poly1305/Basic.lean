module

public import Wychelean.Utils.Bytes

/-!
# Poly1305
Specification of the Poly1305 one-time authenticator as defined in RFC 8439 §2.5.
https://www.rfc-editor.org/rfc/rfc8439.html#section-2.5

The ChaCha20 key generation of §2.6 and the AEAD construction of §2.8 are not specified here.
-/

@[expose] public section

namespace Wychelean.MACs.Poly1305

/-- Size of the one-time key in bytes: `r` followed by `s` (§2.5). -/
abbrev keyBytes : Nat := 32
/-- Size of the tag in bytes (§2.5). -/
abbrev tagBytes : Nat := 16
/-- Size in bytes of a message block; the last one might be shorter (§2.5). -/
abbrev blockBytes : Nat := 16

/-- The constant prime `P = 2^130 - 5` (§2.5). -/
def p : Nat := 2 ^ 130 - 5

/-! ## Conversions -/

/-- `le_bytes_to_num`: read a byte string of any length as a little-endian number (§2.5.1). -/
def leBytesToNum {n : Nat} (bytes : ByteVec n) : Nat := (BitVec.ofBytesLE bytes).toNat

/-- `num_to_16_le_bytes`: the 128 least significant bits of a number, serialized in little-endian
order (§2.5, §2.5.1). -/
def numTo16LEBytes (a : Nat) : ByteVec tagBytes := BitVec.toBytesLE (BitVec.ofNat (8 * tagBytes) a)

/-! ## The MAC -/

/-- `clamp(r)`: clear the top four bits of `r[3]`, `r[7]`, `r[11]` and `r[15]`, and the bottom two
bits of `r[4]`, `r[8]` and `r[12]` (§2.5, §2.5.1). -/
def clamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- Number of blocks in a message of `n` bytes, `ceil(n / 16)` (§2.5.1). -/
abbrev numBlocks (n : Nat) : Nat := (n + blockBytes - 1) / blockBytes

/-- The `i`-th block of the message, counting from zero, with `0x01` appended (§2.5). `extract`
stops at the end of the message, as in erratum 5689 <https://www.rfc-editor.org/errata/eid5689>. -/
def readBlock {n : Nat} (msg : ByteVec n) (i : Nat) : Nat :=
  -- n = le_bytes_to_num(msg[((i-1)*16)..min(i*16-1, msg length in bytes - 1)] | [0x01])
  leBytesToNum ((msg.extract (i * blockBytes) ((i + 1) * blockBytes)).push 0x01)

/-- The accumulator after the loop over all blocks of the message, for a clamped `r` (§2.5.1). -/
def accumulate {n : Nat} (r : Nat) (msg : ByteVec n) : Nat := Id.run do
  let mut a := 0
  for i in [0:numBlocks n] do  -- for i=1 upto ceil(msg length in bytes / 16)
    a := a + readBlock msg i   -- a += n
    a := (r * a) % p           -- a = (r * a) % p
  return a

/-- `poly1305_mac(msg, key)`: the 16-byte tag of a message of any length under a 32-byte one-time
key (§2.5.1). The pair `(r, s)` should be unique and must be unpredictable for each invocation
(§2.5). -/
def poly1305Mac {n : Nat} (msg : ByteVec n) (key : ByteVec keyBytes) : ByteVec tagBytes :=
  let r := clamp (leBytesToNum (key.extract 0 16))  -- r = le_bytes_to_num(key[0..15]); clamp(r)
  let s := leBytesToNum (key.extract 16 32)         -- s = le_bytes_to_num(key[16..31])
  let a := accumulate r msg
  numTo16LEBytes (a + s)                            -- a += s; return num_to_16_le_bytes(a)

end Wychelean.MACs.Poly1305
