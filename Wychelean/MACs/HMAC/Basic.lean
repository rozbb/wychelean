module

public import Wychelean.Hashes.Hash

/-!
# HMAC

Byte-oriented HMAC following FIPS 198-1 §2.3 and §4, Table 1.
https://doi.org/10.6028/NIST.FIPS.198-1
-/

@[expose] public section

namespace Wychelean.MACs.HMAC

open Wychelean.Hashes

/-- Block size in bytes (FIPS 198-1 §2.3, FIPS 202 §7, Table 3). -/
abbrev B (H : Hash) := H.blockBits / 8

/-- Digest size in bytes (FIPS 198-1 §2.3). -/
abbrev L (H : Hash) := H.digestBits / 8

/-- FIPS 198-1 §2.3 and §4, steps 2 and 9. -/
class Compatible (H : Hash) : Prop where
  blockAligned : 8 ∣ H.blockBits
  digestAligned : 8 ∣ H.digestBits
  fits : L H ≤ B H
  outerValid : Hash.BelowLimit H.inputLimitBits (8 * (B H + L H))

/-- FIPS 198-1 §4, step 2. -/
abbrev ValidKey (H : Hash) (k : Nat) : Prop :=
  k > B H → Hash.BelowLimit H.inputLimitBits (8 * k)

/-- FIPS 198-1 §2.3 message bound and the inner hash input constraint. -/
abbrev ValidText (H : Hash) (n : Nat) : Prop :=
  8 * (B H + n) < 2 ^ B H ∧ Hash.BelowLimit H.inputLimitBits (8 * (B H + n))

/-- Right-pad a string of at most B bytes with zeros. -/
def zeroPad {n B : Nat} (x : ByteVec n) (h : n ≤ B) : ByteVec B :=
  (x ++ Vector.replicate (B - n) (0 : Byte)).cast (Nat.add_sub_of_le h)

/-- FIPS 198-1 §4, steps 1–3. -/
def normalizeKey (H : Hash) [hc : Compatible H] {k : Nat} (K : ByteVec k)
    (hk : ValidKey H k) : ByteVec (B H) :=
  if h : k = B H then K.cast h                                      -- Step 1
  else if h' : k > B H then
    zeroPad (H.hashBytes hc.digestAligned K (hk h')) hc.fits        -- Step 2
  else zeroPad K (by omega)                                         -- Step 3

/-- FIPS 198-1 §4. Return the full L-byte MAC. -/
def hmac (H : Hash) [hc : Compatible H] {k n : Nat} (K : ByteVec k) (text : ByteVec n)
    (hk : ValidKey H k) (ht : ValidText H n) : ByteVec (L H) :=
  let K₀ := normalizeKey H K hk                                     -- Steps 1–3
  let innerKey := K₀.map (· ^^^ 0x36)                               -- Step 4 (ipad)
  let innerInput := innerKey ++ text                                -- Step 5
  let inner := H.hashBytes hc.digestAligned innerInput ht.2         -- Step 6
  let outerKey := K₀.map (· ^^^ 0x5c)                               -- Step 7 (opad)
  let outerInput := outerKey ++ inner                               -- Step 8
  H.hashBytes hc.digestAligned outerInput hc.outerValid             -- Step 9

end Wychelean.MACs.HMAC
