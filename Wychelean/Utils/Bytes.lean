module

public import Mathlib.Data.List.Defs
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Wychelean

abbrev Bit := Bool
abbrev Byte := UInt8
abbrev ByteVec (n : Nat) := Vector Byte n

/-- A fixed layout of `n` bytes: `pack` writes the parts in order, `unpack` reads them back. -/
class ByteLayout (α : Type) (n : outParam Nat) where
  pack : α → ByteVec n
  unpack : ByteVec n → α

export ByteLayout (pack unpack)

end Wychelean

namespace BitVec
open Wychelean

/-- The number whose binary digits are bits `lo, …, lo + len - 1` of `v`, least significant
first, computed by halving the range so that the intermediate numbers stay small until the final
joins; packing bit by bit costs a bignum operation per bit. -/
def ofBitsLE.go (v : Vector Bit n) (lo len : Nat) (h : lo + len ≤ n) : Nat :=
  if hl : len ≤ 1 then
    if h0 : 0 < len then v[lo].toNat else 0
  else
    let m := len / 2
    go v (lo + m) (len - m) (by omega) <<< m ||| go v lo m (by omega)
termination_by len

/-- Pack a Boolean vector with index zero as the least significant bit. -/
def ofBitsLE (v : Vector Bit n) : BitVec n := BitVec.ofNat n (ofBitsLE.go v 0 n (by omega))

/-- Unpack a word, least significant bit first. -/
def toBitsLE (v : BitVec n) : Vector Bit n := Vector.ofFn fun i => v.getLsbD i

theorem ofBitsLE.go_lt (v : Vector Bit n) (lo len : Nat) (h : lo + len ≤ n) :
    ofBitsLE.go v lo len h < 2 ^ len := by
  unfold ofBitsLE.go
  split
  · split
    · obtain rfl : len = 1 := by omega
      cases v[lo] <;> decide
    · exact Nat.two_pow_pos _
  · rename_i hl
    have ha := ofBitsLE.go_lt v (lo + len / 2) (len - len / 2) (by omega)
    have hb := ofBitsLE.go_lt v lo (len / 2) (by omega)
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq]
      calc _ < 2 ^ (len - len / 2) * 2 ^ (len / 2) := (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 ha
        _ = 2 ^ len := by rw [← Nat.pow_add]; congr 1; omega
    · exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
termination_by len

theorem ofBitsLE.testBit_go (v : Vector Bit n) (lo len : Nat) (h : lo + len ≤ n) (i : Nat)
    (hi : i < len) : (ofBitsLE.go v lo len h).testBit i = v[lo + i] := by
  unfold ofBitsLE.go
  split
  · obtain rfl : len = 1 := by omega
    obtain rfl : i = 0 := by omega
    cases hb : v[lo] <;> simp [hb]
  · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases him : i < len / 2
    · rw [ofBitsLE.testBit_go _ _ _ _ _ him]
      simp [Nat.not_le.2 him]
    · rw [ofBitsLE.testBit_go _ _ _ _ _ (by omega),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ofBitsLE.go_lt _ _ _ _)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt him)))]
      simp only [Nat.le_of_not_lt him, decide_true, Bool.true_and, Bool.or_false]
      congr 1
      omega
termination_by len

@[simp] theorem getLsbD_ofBitsLE (v : Vector Bit n) (i : Nat) (hi : i < n) :
    (ofBitsLE v).getLsbD i = v[i] := by
  rw [ofBitsLE, getLsbD_ofNat, ofBitsLE.testBit_go _ _ _ _ _ hi]
  simp [hi]

@[simp] theorem getElem_ofBitsLE (v : Vector Bit n) (i : Nat) (hi : i < n) :
    (ofBitsLE v)[i] = v[i] := getLsbD_ofBitsLE v i hi

@[simp] theorem toBitsLE_ofBitsLE (v : Vector Bit n) : toBitsLE (ofBitsLE v) = v := by
  apply Vector.ext
  intro i hi
  simp [toBitsLE]

@[simp] theorem ofBitsLE_toBitsLE (v : BitVec n) : ofBitsLE (toBitsLE v) = v := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp [hi, toBitsLE]

/-- `hi ++ lo` puts `lo` in the low bits, so its bits come first. -/
theorem toList_toBitsLE_append {n m : Nat} (hi : BitVec m) (lo : BitVec n) :
    (toBitsLE (hi ++ lo)).toList = (toBitsLE lo).toList ++ (toBitsLE hi).toList := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [toBitsLE, Vector.toList_ofFn, List.getElem_ofFn, List.getElem_append,
      List.length_ofFn, getLsbD_append]
    split <;> simp_all

theorem toList_toBitsLE_cast {n m : Nat} (v : BitVec n) (h : n = m) :
    (toBitsLE (v.cast h)).toList = (toBitsLE v).toList := by
  subst h; rfl

/-- Byte zero holds bits 0–7. This convention is used by FIPS 202, Appendix B.1. -/
def ofBytesLE (v : ByteVec n) : BitVec (8 * n) :=
  ofBitsLE (Vector.ofFn fun (i : Fin (8 * n)) =>
    v[i.val / 8]'(by omega) |>.toBitVec.getLsbD (i.val % 8))

/-- Decode a whole number of bytes; no truncation or padding is performed. -/
def toBytesLE (v : BitVec (8 * n)) : ByteVec n :=
  Vector.ofFn fun i => ⟨ofBitsLE (Vector.ofFn fun (j : Fin 8) => v.getLsbD (8 * i.val + j.val))⟩

@[simp] theorem getLsbD_ofBytesLE (v : ByteVec n) (i : Nat) (hi : i < 8 * n) :
    (ofBytesLE v).getLsbD i = (v[i / 8]'(by omega)).toBitVec.getLsbD (i % 8) := by
  simp [ofBytesLE, hi]

@[simp] theorem getLsbD_toBytesLE (v : BitVec (8 * n)) (i : Nat) (hi : i < n)
    (j : Nat) (hj : j < 8) :
    (toBytesLE v)[i].toBitVec.getLsbD j = v.getLsbD (8 * i + j) := by
  simp [toBytesLE, hj]

@[simp] theorem ofBytesLE_toBytesLE (v : BitVec (8 * n)) :
    ofBytesLE (toBytesLE v) = v := by
  apply eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofBytesLE _ _ hi, getLsbD_toBytesLE _ _ (by omega) _ (by omega)]
  congr 1
  omega

@[simp] theorem toBytesLE_ofBytesLE (v : ByteVec n) :
    toBytesLE (ofBytesLE v) = v := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_toBytesLE _ _ hi _ hj, getLsbD_ofBytesLE _ _ (by omega)]
  have hdiv : (8 * i + j) / 8 = i := by omega
  have hmod : (8 * i + j) % 8 = j := by omega
  simp [hdiv, hmod]

/-- Split into `n / m` consecutive chunks of `m` bits; chunk zero is the most significant. -/
def toChunksBE (m : Nat) (v : BitVec n) (_ : n % m = 0) : Vector (BitVec m) (n / m) :=
  Vector.ofFn fun (i : Fin (n / m)) => v.extractLsb' (n - (i.val + 1) * m) m

@[simp] theorem getLsbD_toChunksBE (m : Nat) (v : BitVec n) (h : n % m = 0)
    (i : Nat) (hi : i < n / m) (j : Nat) :
    ((v.toChunksBE m h)[i]).getLsbD j = (decide (j < m) && v.getLsbD (n - (i + 1) * m + j)) := by
  simp [toChunksBE, getLsbD_extractLsb']

/-- `ofBytesLE` by halving: quasilinear big-integer work instead of a quadratic bit-by-bit fold,
and bounded recursion depth. Used at run time through `ofBytesLE_eq_ofBytesLEFast`. -/
def ofBytesLEFast {n : Nat} (v : ByteVec n) : BitVec (8 * n) :=
  if h1 : n ≤ 1 then
    if h0 : n = 0 then (0#0).cast (by omega)
    else (v[0]'(by omega)).toBitVec.cast (by omega)
  else
    let k := n / 2
    let hi : ByteVec (n - k) := v.drop k
    let lo : ByteVec k := (v.take k).cast (by omega)
    (ofBytesLEFast hi ++ ofBytesLEFast lo).cast (by omega)
termination_by n
decreasing_by all_goals omega

theorem ofBytesLEFast_eq {n : Nat} (v : ByteVec n) : ofBytesLEFast v = ofBytesLE v := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    apply eq_of_getLsbD_eq; intro i hi
    unfold ofBytesLEFast
    by_cases h1 : n ≤ 1
    · by_cases h0 : n = 0
      · omega
      · have hn : n = 1 := by omega
        subst hn
        rw [getLsbD_ofBytesLE _ _ hi]
        have e1 : i / 8 = 0 := by omega
        have e2 : i % 8 = i := by omega
        simp only [h1, h0, ↓reduceDIte, getLsbD_cast, e1, e2]
    · simp only [h1, ↓reduceDIte, getLsbD_cast, getLsbD_append]
      rw [ih (n / 2) (by omega), ih (n - n / 2) (by omega), getLsbD_ofBytesLE _ _ hi]
      split
      · rw [getLsbD_ofBytesLE _ _ (by omega)]
        simp only [Vector.getElem_cast, Vector.getElem_take]
      · rw [getLsbD_ofBytesLE _ _ (by omega)]
        simp only [Vector.getElem_drop]
        have e1 : n / 2 + (i - 8 * (n / 2)) / 8 = i / 8 := by omega
        have e2 : (i - 8 * (n / 2)) % 8 = i % 8 := by omega
        simp only [e1, e2]

@[csimp] theorem ofBytesLE_eq_ofBytesLEFast : @ofBytesLE = @ofBytesLEFast := by
  funext n v; exact (ofBytesLEFast_eq v).symm

/-- Byte zero is most significant, as in FIPS 180-4 §3.1. -/
def ofBytesBE (v : ByteVec n) : BitVec (8 * n) := ofBytesLE v.reverse
/-- Whole-byte big-endian decoding, inverse to ofBytesBE. -/
def toBytesBE (v : BitVec (8 * n)) : ByteVec n := (toBytesLE v).reverse

@[simp] theorem ofBytesBE_toBytesBE (v : BitVec (8 * n)) :
    ofBytesBE (toBytesBE v) = v := by simp [ofBytesBE, toBytesBE]
@[simp] theorem toBytesBE_ofBytesBE (v : ByteVec n) :
    toBytesBE (ofBytesBE v) = v := by simp [ofBytesBE, toBytesBE]
/-- Bit i is in byte n-1-i/8, with the same bit position within that byte. -/
theorem getLsbD_ofBytesBE (v : ByteVec n) (i : Nat) (hi : i < 8 * n) :
    (ofBytesBE v).getLsbD i = (v[n - 1 - i / 8]'(by omega)).toBitVec.getLsbD (i % 8) := by
  rw [ofBytesBE, getLsbD_ofBytesLE _ _ hi]
  simp [Vector.getElem_reverse]

/-- The first `n` bits of a byte string, read most significant bit first (FIPS 180-4 §3.1); the
unused low bits of the last byte are dropped. This is how SHAVS packs bit-oriented messages. -/
def ofBytesBEPrefix (n : Nat) (v : ByteVec len) : BitVec n :=
  (ofBytesBE v).extractLsb' (8 * len - n) n

/-- Encoding commutes with XOR, pointwise on the Boolean representation. -/
theorem ofBitsLE_xor (a b : Vector Bit n) :
    ofBitsLE (a.zipWith (· ^^ ·) b) = ofBitsLE a ^^^ ofBitsLE b := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_xor, getLsbD_ofBitsLE _ _ hi, Vector.getElem_zipWith]

theorem ofBitsLE_and (a b : Vector Bit n) :
    ofBitsLE (a.zipWith (· && ·) b) = ofBitsLE a &&& ofBitsLE b := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_and, getLsbD_ofBitsLE _ _ hi, Vector.getElem_zipWith]

theorem ofBitsLE_not (a : Vector Bit n) :
    ofBitsLE (a.map (!·)) = ~~~ofBitsLE a := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp [hi]

end BitVec

namespace Wychelean
/-- Expand bytes in FIPS 202 Appendix B.1 order, least significant bit first within each byte. -/
def bytesToBits (v : ByteVec n) : Vector Bit (8 * n) :=
  Vector.ofFn fun i => (v[i.val / 8]'(by omega)).toBitVec.getLsbD (i.val % 8)
/-- Pack complete bytes in FIPS 202 Appendix B.1 order. -/
def bitsToBytes (v : Vector Bit (8 * n)) : ByteVec n :=
  Vector.ofFn fun i => ⟨BitVec.ofBitsLE (Vector.ofFn fun (j : Fin 8) => v[8 * i.val + j.val]'(by omega))⟩

@[simp] theorem bitsToBytes_getLsbD (v : Vector Bit (8 * n)) (i : Nat) (hi : i < n)
    (j : Nat) (hj : j < 8) :
    (bitsToBytes v)[i].toBitVec.getLsbD j = v[8 * i + j]'(by omega) := by
  simp [bitsToBytes, hj]

@[simp] theorem bytesToBits_bitsToBytes (v : Vector Bit (8 * n)) :
    bytesToBits (bitsToBytes v) = v := by
  apply Vector.ext
  intro i hi
  simp only [bytesToBits, Vector.getElem_ofFn]
  rw [bitsToBytes_getLsbD _ _ (by omega) _ (by omega)]
  congr 1
  omega

@[simp] theorem bitsToBytes_bytesToBits (v : ByteVec n) :
    bitsToBytes (bytesToBits v) = v := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bitsToBytes_getLsbD _ _ hi _ hj]
  simp only [bytesToBits, Vector.getElem_ofFn]
  have hdiv : (8 * i + j) / 8 = i := by omega
  have hmod : (8 * i + j) % 8 = j := by omega
  simp [hdiv, hmod]

theorem bytesToBits_eq_toBitsLE (v : ByteVec n) :
    bytesToBits v = BitVec.toBitsLE (BitVec.ofBytesLE v) := by
  apply Vector.ext
  intro i hi
  simp [bytesToBits, BitVec.toBitsLE, -BitVec.getLsbD_eq_getElem]

theorem bitsToBytes_eq_toBytesLE (v : Vector Bit (8 * n)) :
    bitsToBytes v = BitVec.toBytesLE (BitVec.ofBitsLE v) := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bitsToBytes_getLsbD _ _ hi _ hj, BitVec.getLsbD_toBytesLE _ _ hi _ hj,
    BitVec.getLsbD_ofBitsLE _ _ (by omega)]

/-- Read `4 * n` bytes as `n` little-endian 32-bit words. -/
def wordsOfBytesLE {n : Nat} (v : ByteVec (4 * n)) : Vector UInt32 n :=
  Vector.ofFn fun i => ⟨BitVec.ofBytesLE (Vector.ofFn fun (j : Fin 4) => v[4 * i.val + j.val])⟩

/-- Write `n` 32-bit words as `4 * n` bytes, each word little-endian. -/
def wordsToBytesLE {n : Nat} (ws : Vector UInt32 n) : ByteVec (4 * n) :=
  Vector.ofFn fun i => (ws[i.val / 4] >>> (8 * (i.val % 4)).toUInt32).toUInt8
end Wychelean
