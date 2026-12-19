module

public import Wychelean.Signatures.MLDSA.Encode
public import Wychelean.Signatures.MLDSA.Properties.Convert

/-! FIPS 204 §7.2: decoding inverts encoding on keys and signatures with coefficients in
range. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations

/-- `split` inverts `‖`. -/
theorem split_append {α : Type} {a b : ℕ} (x : Vector α a) (y : Vector α b) :
    split (x ‖ y) a b = (x, y) := by
  simp only [split, slice]
  refine Prod.ext ?_ ?_ <;> ext i hi
  · change (Vector.ofFn fun j : Fin a => (x ++ y)[0 + j.val])[i] = _
    simp
  · change (Vector.ofFn fun j : Fin b => (x ++ y)[a + j.val])[i] = _
    simp

theorem splits_cast {α : Type} {n m : ℕ} (v : Vector α n) (e : n = m) (ls : List ℕ)
    (h : m = ls.sum) :
    splits (v.cast e) ls h = splits v ls (e.trans h) := by
  subst e; rfl

theorem splits_singleton {α : Type} {n a : ℕ} (v : Vector α n) (h : n = [a].sum) :
    splits v [a] h = v.cast (by simp [h]) := rfl

/-- `splits` inverts `‖`, one piece at a time. -/
theorem splits_append {α : Type} {a m : ℕ} (x : Vector α a) (y : Vector α m) (b : ℕ)
    (ls : List ℕ) (h : a + m = (a :: b :: ls).sum) :
    splits (x ‖ y) (a :: b :: ls) h = (x, splits y (b :: ls) (by simp at h ⊢; omega)) := by
  have hm : m = (b :: ls).sum := by simp at h ⊢; omega
  subst hm
  simp only [splits, split_append]

/-- `‖` reassociated to the right, so that `splits` can peel off the front piece. -/
theorem append_assoc {α : Type} {a b c : ℕ} (x : Vector α a) (y : Vector α b)
    (z : Vector α c) :
    x ‖ y ‖ z = (x ‖ (y ‖ z)).cast (Nat.add_assoc a b c).symm :=
  Vector.append_assoc

theorem append_cast {α : Type} {a b b' : ℕ} (x : Vector α a) (y : Vector α b) (e : b = b') :
    x ‖ y.cast e = (x ‖ y).cast (by omega) := by
  subst e; rfl

theorem cast_append {α : Type} {a a' b : ℕ} (x : Vector α a) (y : Vector α b) (e : a = a') :
    x.cast e ‖ y = (x ‖ y).cast (by omega) := by
  subst e; rfl

/-- Every coefficient of every polynomial of `v` lies in `[a, b]`. -/
def InRange {n : ℕ} (v : Vector R n) (a b : ℤ) : Prop :=
  ∀ (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < 256), a ≤ v[j][i] ∧ v[j][i] ≤ b

theorem map_simpleBitUnpack_simpleBitPack {n : ℕ} (v : Vector R n) (b : ℕ)
    (h : InRange v 0 b) :
    v.map ((fun z => SimpleBitUnpack z b) ∘ fun w => SimpleBitPack w b) = v := by
  ext j hj : 1
  rw [Vector.getElem_map]
  exact SimpleBitUnpack_SimpleBitPack _ _ (h j hj)

theorem map_bitUnpack_bitPack {n : ℕ} (v : Vector R n) (a b : ℕ)
    (h : InRange v (-(a : ℤ)) b) :
    v.map ((fun z => BitUnpack z a b) ∘ fun w => BitPack w a b) = v := by
  ext j hj : 1
  rw [Vector.getElem_map]
  exact BitUnpack_BitPack _ _ _ (h j hj)

/-- Algorithm 23 inverts Algorithm 22. -/
theorem pkDecode_pkEncode (p : ParameterSet) (ρ : Seed) (t₁ : Vector R (k p))
    (h : InRange t₁ 0 (2 ^ (bitlen (q - 1) - d) - 1 : ℕ)) :
    pkDecode p (pkEncode p ρ t₁) = (ρ, t₁) := by
  simp only [pkDecode, pkEncode, Vector.cast_cast, Vector.cast_rfl, split_append,
    unflatten_flatten, Vector.map_map]
  rw [map_simpleBitUnpack_simpleBitPack _ _ h]

/-- Algorithm 25 inverts Algorithm 24. -/
theorem skDecode_skEncode (p : ParameterSet) (ρ K : Seed) (tr : ByteVec 64)
    (s₁ : Vector R (ℓ p)) (s₂ t₀ : Vector R (k p))
    (h₁ : InRange s₁ (-(η p : ℤ)) (η p)) (h₂ : InRange s₂ (-(η p : ℤ)) (η p))
    (h₀ : InRange t₀ (-((2 ^ (d - 1) - 1 : ℕ) : ℤ)) (2 ^ (d - 1) : ℕ)) :
    skDecode p (skEncode p ρ K tr s₁ s₂ t₀) = (ρ, K, tr, s₁, s₂, t₀) := by
  simp only [skDecode, skEncode, Vector.cast_cast, append_assoc, append_cast, cast_append,
    splits_cast, splits_append, splits_singleton, Vector.cast_rfl,
    unflatten_flatten, Vector.map_map]
  rw [map_bitUnpack_bitPack _ _ _ h₁, map_bitUnpack_bitPack _ _ _ h₂,
    map_bitUnpack_bitPack _ _ _ h₀]

/-- Algorithm 27 inverts Algorithm 26, up to the hint. -/
theorem sigDecode_sigEncode (p : ParameterSet) («c̃» : ByteVec («λ» p / 4))
    (z : Vector R (ℓ p)) (h : Vector R₂ (k p))
    (hz : InRange z (-((γ₁ p - 1 : ℕ) : ℤ)) (γ₁ p)) :
    sigDecode p (sigEncode p «c̃» z h) = («c̃», z, HintBitUnpack p (HintBitPack p h)) := by
  simp only [sigDecode, sigEncode, Vector.cast_cast, append_assoc, splits_cast, splits_append,
    splits_singleton, Vector.cast_rfl, unflatten_flatten, Vector.map_map]
  rw [map_bitUnpack_bitPack _ _ _ hz]

end Wychelean.Signatures.MLDSA
