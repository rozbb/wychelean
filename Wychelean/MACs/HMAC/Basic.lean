module

public import Mathlib.Basic.Logic.Basic
public import Wychelean.Hashes.Hash

/-!
# HMAC

Byte-oriented HMAC following FIPS 198-1 §2.3 and §4, Table 1.
https://doi.org/10.6028/NIST.FIPS.198-1
-/

@[expose] public section

namespace Wychelean.MACs.HMAC

open Wychelean.Hashes

/-- FIPS 198-1 §4, steps 2 and 9. -/
abbrev Compatible (H : Hash) : Prop :=
  H.L ≤ H.B ∧ H.Valid (H.B + H.L)

/-- FIPS 198-1 §4, step 2. -/
abbrev ValidKey (H : Hash) (k : Nat) : Prop := k > H.B → H.Valid k

/-- FIPS 198-1 §2.3 message bound and the inner hash input constraint. -/
abbrev ValidText (H : Hash) (n : Nat) : Prop :=
  8 * (H.B + n) < 2 ^ H.B ∧ H.Valid (H.B + n)

/-- Right-pad a string of at most B bytes with zeros. -/
def zeroPad {n B : Nat} (x : ByteVec n) (h : n ≤ B) : ByteVec B :=
  (x ++ Vector.replicate (B - n) (0 : Byte)).cast (Nat.add_sub_of_le h)

/-- FIPS 198-1 §4, steps 1–3. -/
def normalizeKey (H : Hash) {k : Nat} (K : ByteVec k) (hk : ValidKey H k)
    (fits : H.L ≤ H.B) : ByteVec H.B :=
  if h : k = H.B then K.cast h                                      -- Step 1
  else if h' : k > H.B then zeroPad (H.hash K (hk h')) fits         -- Step 2
  else zeroPad K (by omega)                                         -- Step 3

/-- FIPS 198-1 §4. Return the full L-byte MAC. -/
def hmac (H : Hash) [hc : Fact (Compatible H)] {k n : Nat} (K : ByteVec k) (text : ByteVec n)
    (hk : ValidKey H k) (ht : ValidText H n) : ByteVec H.L :=
  let ⟨fits, outerValid⟩ := hc.out
  let K₀ := normalizeKey H K hk fits                                -- Steps 1–3
  let innerKey := K₀.map (· ^^^ 0x36)                               -- Step 4 (ipad)
  let innerInput := innerKey ++ text                                -- Step 5
  let inner := H.hash innerInput ht.2                               -- Step 6
  let outerKey := K₀.map (· ^^^ 0x5c)                               -- Step 7 (opad)
  let outerInput := outerKey ++ inner                               -- Step 8
  H.hash outerInput outerValid                                      -- Step 9

end Wychelean.MACs.HMAC
