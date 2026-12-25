module

public import Wychelean.Hashes.Hash

/-!
# HMAC

HMAC following FIPS 198-1 §2.3 and §4, Table 1.
https://doi.org/10.6028/NIST.FIPS.198-1
-/

@[expose] public section

namespace Wychelean.MACs.HMAC

open Wychelean.Hashes Wychelean.Notations

/-- Block size in bytes (FIPS 198-1 §2.3, FIPS 202 §7, Table 3). -/
abbrev B (H : Hash) := H.blockBits / 8

/-- Digest size in bytes (FIPS 198-1 §2.3). -/
abbrev L (H : Hash) := H.digestBits / 8

/-- FIPS 198-1 §2.3 and §4, steps 2 and 9. -/
class Compatible (H : Hash) : Prop where
  blockAligned : 8 ∣ H.blockBits
  digestAligned : 8 ∣ H.digestBits
  fits : H.digestBits ≤ H.blockBits
  outerValid : H.ValidLength (H.blockBits + H.digestBits)

/-- FIPS 198-1 §4, step 2, for a key of `k` bits. -/
abbrev ValidKey (H : Hash) (k : Nat) : Prop :=
  k > H.blockBits → H.ValidLength k

/-- FIPS 198-1 §2.3 bound on a `text` of `n` bits and the inner hash input constraint. -/
abbrev ValidText (H : Hash) (n : Nat) : Prop :=
  H.blockBits + n < 2 ^ B H ∧ H.ValidLength (H.blockBits + n)

/-- The byte `x` repeated B times (FIPS 198-1 §2.3, ipad and opad). -/
def pad (H : Hash) [hc : Compatible H] (x : Byte) : Vector Bit H.blockBits :=
  (H.ofBytes (Vector.replicate (B H) x)).cast (Nat.mul_div_cancel' hc.blockAligned)

/-- Append zeros to a string of at most one block. -/
def zeroPad (H : Hash) {n : Nat} (x : Vector Bit n) (h : n ≤ H.blockBits) :
    Vector Bit H.blockBits :=
  (x ++ Vector.replicate (H.blockBits - n) (0 : Bit)).cast (Nat.add_sub_of_le h)

/-- FIPS 198-1 §4, steps 1–3. -/
def normalizeKey (H : Hash) [hc : Compatible H] {k : Nat} (K : Vector Bit k)
    (hk : ValidKey H k) : Vector Bit H.blockBits :=
  if h : k = H.blockBits then K.cast h                              -- Step 1
  else if h' : k > H.blockBits then
    zeroPad H (H.hashBits K (hk h')) hc.fits                        -- Step 2
  else zeroPad H K (by omega)                                       -- Step 3

/-- FIPS 198-1 §4 on bit strings. Return the full MAC. -/
def hmac_bits (H : Hash) [hc : Compatible H] {k n : Nat} (K : Vector Bit k)
    (text : Vector Bit n) (hk : ValidKey H k) (ht : ValidText H n) : Vector Bit H.digestBits :=
  let K₀ := normalizeKey H K hk                                     -- Steps 1–3
  let innerKey := K₀ ^^^ pad H 0x36                                 -- Step 4 (ipad)
  let innerInput := innerKey ++ text                                -- Step 5
  let inner := H.hashBits innerInput ht.2                           -- Step 6
  let outerKey := K₀ ^^^ pad H 0x5c                                 -- Step 7 (opad)
  let outerInput := outerKey ++ inner                               -- Step 8
  H.hashBits outerInput hc.outerValid                               -- Step 9

/-- HMAC of a byte string under a byte-string key. Return the full L-byte MAC. -/
def hmac (H : Hash) [hc : Compatible H] {k n : Nat} (K : ByteVec k) (text : ByteVec n)
    (hk : ValidKey H (8 * k)) (ht : ValidText H (8 * n)) : ByteVec (L H) :=
  H.toBytes ((hmac_bits H (H.ofBytes K) (H.ofBytes text) hk ht).cast
    (Nat.mul_div_cancel' hc.digestAligned).symm)

end Wychelean.MACs.HMAC
