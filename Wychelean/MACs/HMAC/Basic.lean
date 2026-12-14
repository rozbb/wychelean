module

public import Wychelean.Utils.Bytes

/-!
# HMAC

Byte-oriented HMAC following FIPS 198-1 §2.3 and §4, Table 1.
https://doi.org/10.6028/NIST.FIPS.198-1
-/

@[expose] public section

namespace Wychelean.MACs.HMAC

/-- A hash with a B-byte block and an L-byte digest. `Valid n` describes its input
length restriction in bytes. -/
structure Hash where
  B : Nat
  L : Nat
  positive : 0 < L
  fits : L ≤ B
  Valid : Nat → Prop
  outerValid : Valid (B + L)
  hash : {n : Nat} → ByteVec n → Valid n → ByteVec L

/-- FIPS 198-1 §2.3 bounds the message by `8 * n < 2 ^ B - 8 * B` for `n` bytes.
For SHA-2 this coincides with the inner hash input bound. It also applies to HMAC
with SHA-3, even though SHA-3 itself accepts arbitrary input lengths. -/
abbrev Hash.ValidText (H : Hash) (n : Nat) : Prop :=
  8 * (H.B + n) < 2 ^ H.B ∧ H.Valid (H.B + n)

/-- Right-pad a string of at most B bytes with zeros. -/
def zeroPad {n B : Nat} (x : ByteVec n) (h : n ≤ B) : ByteVec B :=
  (x ++ Vector.replicate (B - n) (0 : Byte)).cast (Nat.add_sub_of_le h)

/-- FIPS 198-1 §4, steps 1–3. -/
def normalizeKey (H : Hash) {k : Nat} (K : ByteVec k) (hk : k > H.B → H.Valid k) : ByteVec H.B :=
  if h : k = H.B then K.cast h                                      -- Step 1
  else if h' : k > H.B then zeroPad (H.hash K (hk h')) H.fits       -- Step 2
  else zeroPad K (by omega)                                         -- Step 3

/-- FIPS 198-1 §4. Return the full L-byte MAC. -/
def hmac (H : Hash) {k n : Nat} (K : ByteVec k) (text : ByteVec n)
    (hk : k > H.B → H.Valid k) (ht : H.ValidText n) : ByteVec H.L :=
  let K₀ := normalizeKey H K hk                                     -- Steps 1–3
  let innerKey := K₀.map (· ^^^ 0x36)                               -- Step 4 (ipad)
  let innerInput := innerKey ++ text                                -- Step 5
  let inner := H.hash innerInput ht.2                               -- Step 6
  let outerKey := K₀.map (· ^^^ 0x5c)                               -- Step 7 (opad)
  let outerInput := outerKey ++ inner                               -- Step 8
  H.hash outerInput H.outerValid                                    -- Step 9

end Wychelean.MACs.HMAC
