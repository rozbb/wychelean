module

public import Wychelean.Signatures.MLDSA.Properties.Hint
public import Wychelean.Signatures.MLDSA.Properties.Encode
public import Wychelean.Signatures.MLDSA.Round
public import Mathlib.Algebra.BigOperators.Fin
import Std.Tactic.Do

/-! FIPS 204 §7.1: `HintBitUnpack` (Algorithm 21) inverts `HintBitPack` (Algorithm 20) on
hints with at most `ω` 1's. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations
open Wychelean.Utils.Linear (Mat)
open Std.Do

section Count

variable {k : ℕ} (h : Vector R₂ k)

/-- Without 1's in `[J, j)` the count does not change. -/
theorem onesBelow_const (i : ℕ) {J j : ℕ} (hJ : J ≤ j)
    (hnone : ∀ j', J ≤ j' → j' < j → ¬ hintAt h i j') : onesBelow h i j = onesBelow h i J := by
  induction j, hJ using Nat.le_induction with
  | base => rfl
  | succ j hJj ih =>
    rw [onesBelow_succ, ih (fun j' h1 h2 => hnone j' h1 (by omega))]
    simp only [hnone j hJj (by omega), ite_false, add_zero]

/-- If 1's remain from `J` on, the next one is at some `j ≥ J`. -/
theorem next_one (i : ℕ) {J : ℕ} (hJ : J ≤ 256) (hlt : onesBelow h i J < onesBelow h i 256) :
    ∃ j, J ≤ j ∧ hintAt h i j ∧ onesBelow h i j = onesBelow h i J := by
  have hex : ∃ j, J ≤ j ∧ hintAt h i j := by
    by_contra hne
    have := onesBelow_const h i hJ (fun j' h1 _ hij => hne ⟨j', h1, hij⟩)
    omega
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  exact onesBelow_const h i (Nat.find_spec hex).1
    (fun j' h1 h2 hij => Nat.find_min hex h2 ⟨h1, hij⟩)

/-- Once the count is complete no 1's remain. -/
theorem no_more (i : ℕ) {J j : ℕ} (he : onesBelow h i J = onesBelow h i 256) (hJ : J ≤ j) :
    ¬ hintAt h i j := by
  intro hij
  obtain ⟨_, hj, _⟩ := id hij
  have h1 := onesBelow_succ h i j
  simp only [hij, ite_true] at h1
  have h2 := onesBelow_mono h i hJ
  have h3 := onesBelow_mono h i (show j + 1 ≤ 256 by omega)
  omega

end Count

/-- The state of Algorithm 21 while reading the positions of `𝐡[i]`: the hint is rebuilt up to
coefficient `J` of polynomial `i`. -/
structure UnpackInv (p : ParameterSet) (h : Vector R₂ (k p)) (y : ByteVec (ω p + k p)) (i : ℕ)
    (H : Mat Bit (k p) 256) (Index J : ℕ) : Prop where
  index : Index = onesBefore h i + onesBelow h i J
  le : J ≤ 256
  prev : onesBefore h i < Index → ∀ (ht : Index - 1 < ω p + k p), y[Index - 1].toNat < J
  rows : ∀ (i' : ℕ) (hi' : i' < k p) (j : ℕ) (hj : j < 256),
    H[i'][j] = (decide (i' < i ∨ (i' = i ∧ j < J)) && h[i'][j])

theorem bit_one' : (1 : Bit) = true := rfl

theorem mat_set_getElem {k : ℕ} (H : Mat Bit k 256) {i : ℕ} (hi : i < k) {j : ℕ} (x : Bit)
    {i' : ℕ} (hi' : i' < k) {j' : ℕ} (hj' : j' < 256) :
    (H.set i j x)[i'][j'] = if i' = i ∧ j' = j then x else H[i'][j'] := by
  unfold Mat.set
  simp only [hi, dite_true]
  by_cases h1 : i' = i
  · subst h1
    simp only [Vector.getElem_set_self, Vector.getElem_setIfInBounds, true_and]
    by_cases h2 : j' = j
    · simp [h2]
    · simp only [h2, ite_false]
      have h2' : ¬ j = j' := fun e => h2 e.symm
      simp only [h2', ite_false]
  · have h1' : ¬ i = i' := fun e => h1 e.symm
    simp [h1, h1']

section Unpack

variable {p : ParameterSet} {h : Vector R₂ (k p)} {y : ByteVec (ω p + k p)}

theorem UnpackInv.init :
    UnpackInv p h y 0 (Vector.replicate _ (Vector.replicate _ 0)) 0 0 where
  index := by rw [onesBefore_zero, onesBelow_zero]
  le := by omega
  prev := by intro hlt; rw [onesBefore_zero] at hlt; omega
  rows := by intro i' hi' j hj; simp; rfl

theorem UnpackInv.step {Idx i Index J : ℕ} {H : Mat Bit (k p) 256}
    (hy : PackInv p h (k p) 0 y Idx) (hω : onesBefore h (k p) ≤ ω p)
    (inv : UnpackInv p h y i H Index J) (hi : i < k p) (hlt : Index < onesBefore h (i + 1)) :
    ∃ (ht : Index < ω p + k p), J ≤ y[Index].toNat ∧
      UnpackInv p h y i (H.set i y[Index].toNat 1) (Index + 1) (y[Index].toNat + 1) := by
  have hI := inv.index
  have hsucc := onesBefore_succ h i
  obtain ⟨j, hJj, hij, hc⟩ := next_one h i inv.le (by omega)
  obtain ⟨_, hj, hb⟩ := id hij
  have hpos := pos_lt_succ h hij
  have hmono := onesBefore_mono h (show i + 1 ≤ k p by omega)
  have ht : Index < ω p + k p := by omega
  have hyj : y[Index].toNat = j := hy.ones i j (Or.inl hi) hij Index ht (by omega)
  refine ⟨ht, by omega, ?_⟩
  rw [hyj]
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [onesBelow_succ]
    simp only [hij, ite_true]
    omega
  · intro _ ht'
    simp only [Nat.add_sub_cancel]
    omega
  · intro i' hi' j' hj'
    rw [mat_set_getElem H hi 1 hi' hj', inv.rows i' hi' j' hj']
    by_cases hii : i' = i
    · subst hii
      by_cases hjj : j' = j
      · subst hjj
        simp [hb, bit_one']
      · by_cases hlt' : j' < J
        · simp [hjj, hlt', show j' < j + 1 by omega]
        · by_cases hjlt : j' < j
          · have hnone : h[i'][j'] = false := by
              by_contra hne
              have hij' : hintAt h i' j' := ⟨hi', hj', by simpa using hne⟩
              have h1 := onesBelow_succ h i' j'
              simp only [hij', ite_true] at h1
              have h2 := onesBelow_mono h i' (show J ≤ j' by omega)
              have h3 := onesBelow_mono h i' (show j' + 1 ≤ j by omega)
              omega
            simp [hjj, hnone]
          · simp [hjj, hlt', show ¬ j' < j + 1 by omega]
    · simp [hii]

theorem UnpackInv.exit {i Index J : ℕ} {H : Mat Bit (k p) 256}
    (inv : UnpackInv p h y i H Index J) (hge : onesBefore h (i + 1) ≤ Index) :
    UnpackInv p h y (i + 1) H Index 0 := by
  have hI := inv.index
  have hsucc := onesBefore_succ h i
  have hmono := onesBelow_mono h i inv.le
  refine ⟨by rw [onesBelow_zero]; omega, by omega, by intro hlt; omega, ?_⟩
  intro i' hi' j hj
  rw [inv.rows i' hi' j hj]
  by_cases h1 : i' < i
  · simp [h1, show i' < i + 1 by omega]
  · by_cases h2 : i' = i
    · subst h2
      by_cases h3 : j < J
      · simp [h3]
      · have hnone : h[i'][j] = false := by
          by_contra hne
          exact no_more h i' (J := J) (by omega) (by omega) ⟨hi', hj, by simpa using hne⟩
        simp [hnone]
    · simp [h1, h2, show ¬ i' < i + 1 by omega]

theorem UnpackInv.final {Index : ℕ} {H : Mat Bit (k p) 256}
    (inv : UnpackInv p h y (k p) H Index 0) : H.map Polynomial.mk = h := by
  ext i hi j hj
  rw [Vector.getElem_map, Polynomial.getElem_mk, inv.rows i hi j hj]
  · simp [hi]
  · exact hj

end Unpack

set_option linter.deprecated.syntax false in
/-- Algorithm 21 inverts Algorithm 20 on hints with at most `ω` 1's. -/
theorem HintBitUnpack_HintBitPack_of_onesBefore (p : ParameterSet) (h : Vector R₂ (k p))
    (hω : onesBefore h (k p) ≤ ω p) : HintBitUnpack p (HintBitPack p h) = some h := by
  obtain ⟨Idx, hy⟩ := HintBitPack_inv p h hω
  generalize HintBitPack p h = y at hy
  generalize hr : HintBitUnpack p y = r
  apply Id.of_wp_run_eq hr
  mvcgen
  case inv1 =>
    exact ⇓⟨xs, ret, H, Index⟩ => ⌜ret = none ∧ UnpackInv p h y xs.prefix.length H Index 0⌝
  case inv2 => exact fun s => ⟨onesBefore h (k p) - s.2.2⟩
  case inv3 pref cur suff hs b s H Index hcond hinv =>
    exact ⇓ x => ⌜match x with
      | .inl (ret, H, Index) => ret = none ∧ ∃ J, UnpackInv p h y cur H Index J
      | .inr (ret, H, Index) => ret = none ∧ UnpackInv p h y (cur + 1) H Index 0⌝
  case inv4 => exact ⇓⟨xs, ret, _⟩ => ⌜ret = none⌝
  case vc1.step.isTrue =>
    rename_i pref cur suff hs b s H Index hcond hinv
    obtain ⟨e, l, -⟩ := range_cursor hs
    rw [zero_add] at e
    subst e
    obtain ⟨-, inv⟩ : b.1 = none ∧ UnpackInv p h y pref.length b.2.1 b.2.2 0 := hinv
    have hc := hy.counts pref.length l l
    have hI := inv.index
    have hsucc := onesBefore_succ h pref.length
    have hmono := onesBefore_mono h (show pref.length + 1 ≤ k p by omega)
    have hcond' : y[ω p + pref.length].toNat < b.2.2 ∨ y[ω p + pref.length].toNat > ω p := hcond
    rw [onesBelow_zero] at hI
    exfalso
    omega
  case vc2.step.isTrue.isTrue.isTrue =>
    rename_i pref cur suff hs b1 s1 H1 Index1 hcond hinv1 b mb s H Index hlt jp hgt hge hinv
    obtain ⟨e, l, -⟩ := range_cursor hs
    rw [zero_add] at e
    subst e
    obtain ⟨-, inv1⟩ : b1.1 = none ∧ UnpackInv p h y pref.length b1.2.1 b1.2.2 0 := hinv1
    obtain ⟨-, J, inv⟩ : b.1 = none ∧ ∃ J, UnpackInv p h y pref.length b.2.1 b.2.2 J := hinv.2
    have hc := hy.counts pref.length l l
    have hlt' : b.2.2 < y[ω p + pref.length].toNat := hlt
    have hgt' : b.2.2 > b1.2.2 := hgt
    have hI1 := inv1.index
    rw [onesBelow_zero] at hI1
    obtain ⟨ht, hJ, -⟩ := inv.step hy hω l (by omega)
    have hprev := inv.prev (by omega) (by omega)
    have hge' : y[b.2.2 - 1].toNat ≥ y[b.2.2].toNat := UInt8.le_iff_toNat_le.1 hge
    exfalso
    omega
  case vc3.step.isTrue.isTrue.isFalse =>
    rename_i pref cur suff hs b1 s1 H1 Index1 hcond hinv1 b mb s H Index hlt jp hgt hge hinv
    obtain ⟨e, l, -⟩ := range_cursor hs
    rw [zero_add] at e
    subst e
    obtain ⟨-, J, inv⟩ : b.1 = none ∧ ∃ J, UnpackInv p h y pref.length b.2.1 b.2.2 J := hinv.2
    have hm : mb = onesBefore h (k p) - b.2.2 := congrArg ULift.down hinv.1
    have hc := hy.counts pref.length l l
    have hlt' : b.2.2 < y[ω p + pref.length].toNat := hlt
    have hmono := onesBefore_mono h (show pref.length + 1 ≤ k p by omega)
    obtain ⟨ht, hJ, inv'⟩ := inv.step hy hω l (by omega)
    exact ⟨onesBefore h (k p) - (b.2.2 + 1), rfl, by omega, rfl, _, inv'⟩
  case vc4.step.isTrue.isFalse =>
    rename_i pref cur suff hs b1 s1 H1 Index1 hcond hinv1 b mb s H Index hlt jp hgt hinv
    obtain ⟨e, l, -⟩ := range_cursor hs
    rw [zero_add] at e
    subst e
    obtain ⟨-, J, inv⟩ : b.1 = none ∧ ∃ J, UnpackInv p h y pref.length b.2.1 b.2.2 J := hinv.2
    have hm : mb = onesBefore h (k p) - b.2.2 := congrArg ULift.down hinv.1
    have hc := hy.counts pref.length l l
    have hlt' : b.2.2 < y[ω p + pref.length].toNat := hlt
    have hmono := onesBefore_mono h (show pref.length + 1 ≤ k p by omega)
    obtain ⟨ht, hJ, inv'⟩ := inv.step hy hω l (by omega)
    exact ⟨onesBefore h (k p) - (b.2.2 + 1), rfl, by omega, rfl, _, inv'⟩
  case vc5.step.isFalse =>
    rename_i pref cur suff hs b1 s1 H1 Index1 hcond hinv1 b mb s H Index hlt hinv
    obtain ⟨e, l, -⟩ := range_cursor hs
    rw [zero_add] at e
    subst e
    obtain ⟨-, J, inv⟩ : b.1 = none ∧ ∃ J, UnpackInv p h y pref.length b.2.1 b.2.2 J := hinv.2
    have hc := hy.counts pref.length l l
    have hlt' : ¬ b.2.2 < y[ω p + pref.length].toNat := hlt
    exact ⟨rfl, inv.exit (by omega)⟩
  case vc6.step.isFalse.pre =>
    rename_i pref cur suff hs b s H Index hcond hinv
    obtain ⟨e, l, -⟩ := range_cursor hs
    rw [zero_add] at e
    subst e
    obtain ⟨-, inv⟩ : b.1 = none ∧ UnpackInv p h y pref.length b.2.1 b.2.2 0 := hinv
    exact ⟨rfl, 0, inv⟩
  case vc7.step.isFalse.post.success.h_1 =>
    rename_i pref cur suff hs b s1 H1 Index1 hcond hinv1 r s H Index a hx hinv
    obtain ⟨e, -⟩ : r.1 = none ∧ UnpackInv p h y (cur + 1) r.2.1 r.2.2 0 := hinv
    rw [e] at hx
    exact absurd hx (by simp)
  case vc8.step.isFalse.post.success.h_2 =>
    rename_i pref cur suff hs b s1 H1 Index1 hcond hinv1 r s H Index hx hinv
    obtain ⟨e, l, el⟩ := range_cursor hs
    rw [zero_add] at e
    subst e
    obtain ⟨-, inv⟩ : r.1 = none ∧ UnpackInv p h y (pref.length + 1) r.2.1 r.2.2 0 := hinv
    change none = none ∧ UnpackInv p h y (pref ++ [pref.length]).length r.2.1 r.2.2 0
    rw [el]
    exact ⟨rfl, inv⟩
  case vc9.pre => exact ⟨rfl, UnpackInv.init⟩
  case vc10.post.success.h_1 =>
    rename_i r s H Index a hx hinv
    obtain ⟨e, -⟩ : r.1 = none ∧ UnpackInv p h y ([0:k p].toList).length r.2.1 r.2.2 0 := hinv
    rw [e] at hx
    exact absurd hx (by simp)
  case vc11.step.isTrue =>
    rename_i r s H Index hx hinv pref cur suff hs b hne hinv4
    obtain ⟨-, inv⟩ : r.1 = none ∧ UnpackInv p h y ([0:k p].toList).length r.2.1 r.2.2 0 := hinv
    rw [range_length, Nat.sub_zero] at inv
    have hs' : [r.2.2:ω p].toList = pref ++ cur :: suff := hs
    obtain ⟨e, l, -⟩ := range_cursor hs'
    have hI := inv.index
    have hIdx := hy.index
    exact absurd (hy.zeros cur l (by omega)) hne
  case vc12.step.isFalse => rfl
  case vc13.post.success.h_2.pre => rfl
  case vc14.post.success.h_2.post.success.h_1 =>
    rename_i r1 s H Index hx1 hinv1 r a hx hinv
    have e : r.1 = none := hinv
    rw [e] at hx
    exact absurd hx (by simp)
  case vc15.post.success.h_2.post.success.h_2 =>
    rename_i r1 s H Index hx1 hinv1 r hx hinv
    obtain ⟨-, inv⟩ : r1.1 = none ∧ UnpackInv p h y ([0:k p].toList).length r1.2.1 r1.2.2 0 :=
      hinv1
    rw [range_length, Nat.sub_zero] at inv
    exact congrArg some inv.final

theorem vector_sum_eq {n : ℕ} (v : Vector ℕ n) : v.sum = ∑ i : Fin n, v[i.val] := by
  rw [← Vector.sum_toList, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- The count of Algorithm 7, step 28 is the number of recorded positions. -/
theorem numberOfOnes_eq {k : ℕ} (h : Vector R₂ k) :
    PolyVector.numberOfOnes h = onesBefore h k := by
  unfold PolyVector.numberOfOnes onesBefore onesBelow
  rw [vector_sum_eq, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Vector.getElem_map, vector_sum_eq, Nat.count_eq_card_filter_range, Finset.card_filter,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Vector.getElem_map]
  have hiff := hintAt_iff h i.isLt j.isLt
  change (h[i.val][j.val]).toNat = _
  cases hb : h[i.val][j.val] <;> simp [hb, hiff, show (0 : Bit) = false from rfl] at hiff ⊢

/-- Algorithm 21 inverts Algorithm 20 on the hints that Algorithm 7 accepts. -/
theorem HintBitUnpack_HintBitPack (p : ParameterSet) (h : Vector R₂ (k p))
    (hω : PolyVector.numberOfOnes h ≤ ω p) : HintBitUnpack p (HintBitPack p h) = some h :=
  HintBitUnpack_HintBitPack_of_onesBefore p h (by rw [← numberOfOnes_eq]; exact hω)

/-- Algorithm 27 inverts Algorithm 26 on the signatures that Algorithm 26 accepts as input. -/
theorem sigDecode_sigEncode_some (p : ParameterSet) («c̃» : ByteVec («λ» p / 4))
    (z : Vector R (ℓ p)) (h : Vector R₂ (k p))
    (hz : InRange z (-((γ₁ p - 1 : ℕ) : ℤ)) (γ₁ p)) (hω : PolyVector.numberOfOnes h ≤ ω p) :
    sigDecode p (sigEncode p «c̃» z h) = («c̃», z, some h) := by
  rw [sigDecode_sigEncode p «c̃» z h hz, HintBitUnpack_HintBitPack p h hω]

end Wychelean.Signatures.MLDSA
