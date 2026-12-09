module

public import Wychelean.Signatures.MLDSA.Convert
public import Wychelean.Signatures.MLDSA.Properties.Loops

/-! FIPS 204 §7.1: the unpacking algorithms invert the packing algorithms on inputs in range. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations

/-- `Vector.unflatten` inverts `Vector.flatten`. -/
theorem unflatten_flatten {α : Type} {n m : ℕ} (v : Vector (Vector α m) n) :
    v.flatten.unflatten = v := by
  ext i hi j hj
  simp only [Vector.unflatten, Vector.getElem_ofFn, Vector.getElem_flatten]
  have hm : 0 < m := by omega
  have h1 : (i * m + j) / m = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : (i * m + j) % m = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [h1, h2]

/-- Algorithm 9 writes the bits of `x` in little-endian order. -/
theorem IntegerToBits_eq (x α : ℕ) :
    IntegerToBits x α = Vector.ofFn fun i : Fin α => Bool.ofNat (x / 2 ^ i.val % 2) := by
  unfold IntegerToBits
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', bind_pure_comp,
    List.forIn'_pure_yield_eq_foldl, Id.run_pure, map_pure]
  rw [foldl_attach_range' (n' := α) (hn := by simp [Std.Legacy.Range.size])]
  let P (t : ℕ) (b : Vector Bit α × ℕ) : Prop :=
    b.2 = x / 2 ^ t ∧ ∀ (j : ℕ) (hj : j < α), j < t → b.1[j] = Bool.ofNat (x / 2 ^ j % 2)
  have step (i : Fin α) (b : Vector Bit α × ℕ) (h : P i.val b) :
      P (i.val + 1) (b.1.set (0 + 1 * i.val) (Bool.ofNat (b.2 % 2)) (by omega), b.2 / 2) := by
    obtain ⟨hx, hy⟩ := h
    refine ⟨?_, fun j hj hlt => ?_⟩
    · change b.2 / 2 = _
      rw [hx, Nat.div_div_eq_div_mul, pow_succ]
    · change (b.1.set (0 + 1 * i.val) (Bool.ofNat (b.2 % 2)) (by omega))[j] = _
      by_cases hji : j = i.val
      · subst hji
        simp only [zero_add, one_mul, Vector.getElem_set_self, hx]
      · rw [Vector.getElem_set_ne _ _ (by omega)]
        exact hy j hj (by omega)
  have h := NTT.foldl_invariant (n := α) _ P (Vector.replicate α 0, x) ⟨by simp, by omega⟩ step
  ext j hj
  rw [Vector.getElem_ofFn]
  exact h.2 j hj hj

theorem toNat_ofNat_mod_two (n : ℕ) : (Bool.ofNat (n % 2)).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Bool.ofNat]

/-- Algorithm 10 after Algorithm 9 reduces modulo `2^α`, so it inverts Algorithm 9 on integers
below `2^α`. -/
theorem BitsToInteger_IntegerToBits (x α : ℕ) :
    BitsToInteger (IntegerToBits x α) = x % 2 ^ α := by
  rw [IntegerToBits_eq]
  unfold BitsToInteger
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl]
  rw [foldl_attach_range' (n' := α) (hn := by simp [Std.Legacy.Range.size])]
  simp only [Id.run, pure, bind, Vector.getElem_ofFn, toNat_ofNat_mod_two]
  let P (t : ℕ) (b : ℕ) : Prop := t ≤ α ∧ b = x / 2 ^ (α - t) % 2 ^ t
  have h := NTT.foldl_invariant (n := α)
    (fun b (i : Fin α) => 2 * b + x / 2 ^ (α - (1 + 1 * i.val)) % 2) P 0
    ⟨by omega, by simp [Nat.mod_one]⟩ (by
      intro i b ⟨_, hb⟩
      refine ⟨by omega, ?_⟩
      have hi := i.isLt
      have he : α - i.val = (α - (1 + 1 * i.val)) + 1 := by omega
      have he' : α - (i.val + 1) = α - (1 + 1 * i.val) := by omega
      rw [hb, he, he', pow_succ, ← Nat.div_div_eq_div_mul, pow_succ', Nat.mod_mul]
      omega)
  simpa only [P, Nat.sub_self, pow_zero, Nat.div_one] using h.2

theorem lt_two_pow_bitlen (b : ℕ) : b < 2 ^ bitlen b := Nat.lt_log2_self

/-- Algorithm 18 inverts Algorithm 16 on polynomials with coefficients in `[0, b]`. -/
theorem SimpleBitUnpack_SimpleBitPack (w : R) (b : ℕ)
    (hw : ∀ (i : ℕ) (hi : i < 256), 0 ≤ w[i] ∧ w[i] ≤ b) :
    SimpleBitUnpack (SimpleBitPack w b) b = w := by
  ext i hi
  have hb := lt_two_pow_bitlen b
  obtain ⟨h0, h1⟩ := hw i hi
  simp only [SimpleBitUnpack, SimpleBitPack, bytesToBits_bitsToBytes, Vector.cast_cast,
    Vector.cast_rfl, unflatten_flatten, Polynomial.ofFn]
  rw [Polynomial.getElem_mk, Vector.getElem_ofFn]
  · simp only [Fin.getElem_fin, Vector.getElem_ofFn, BitsToInteger_IntegerToBits]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact hi

/-- Algorithm 19 inverts Algorithm 17 on polynomials with coefficients in `[−a, b]`. -/
theorem BitUnpack_BitPack (w : R) (a b : ℕ)
    (hw : ∀ (i : ℕ) (hi : i < 256), -(a : ℤ) ≤ w[i] ∧ w[i] ≤ b) :
    BitUnpack (BitPack w a b) a b = w := by
  ext i hi
  have hb := lt_two_pow_bitlen (a + b)
  obtain ⟨h0, h1⟩ := hw i hi
  simp only [BitUnpack, BitPack, bytesToBits_bitsToBytes, Vector.cast_cast,
    Vector.cast_rfl, unflatten_flatten, Polynomial.ofFn]
  rw [Polynomial.getElem_mk, Vector.getElem_ofFn]
  · simp only [Fin.getElem_fin, Vector.getElem_ofFn, BitsToInteger_IntegerToBits]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact hi

end Wychelean.Signatures.MLDSA
