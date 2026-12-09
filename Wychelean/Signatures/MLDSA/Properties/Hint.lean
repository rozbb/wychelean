module

public import Wychelean.Signatures.MLDSA.Convert
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Count
import Std.Tactic.Do

/-! FIPS 204 §7.1: the positions that `HintBitPack` (Algorithm 20) writes. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations
open Std.Do

/-- `(𝐡[i])ⱼ = 1`. -/
def hintAt {k : ℕ} (h : Vector R₂ k) (i j : ℕ) : Prop :=
  ∃ (hi : i < k) (hj : j < 256), h[i][j] = true

instance {k : ℕ} (h : Vector R₂ k) (i : ℕ) : DecidablePred (hintAt h i) := fun j => by
  unfold hintAt; infer_instance

/-- The number of 1's among the first `J` coefficients of `𝐡[i]`. -/
def onesBelow {k : ℕ} (h : Vector R₂ k) (i J : ℕ) : ℕ := Nat.count (hintAt h i) J

/-- The number of 1's in `𝐡[0], …, 𝐡[i − 1]`. -/
def onesBefore {k : ℕ} (h : Vector R₂ k) (i : ℕ) : ℕ :=
  ∑ i' ∈ Finset.range i, onesBelow h i' 256

section Count

variable {k : ℕ} (h : Vector R₂ k)

theorem onesBelow_zero (i : ℕ) : onesBelow h i 0 = 0 := Nat.count_zero _

theorem onesBelow_succ (i J : ℕ) :
    onesBelow h i (J + 1) = onesBelow h i J + if hintAt h i J then 1 else 0 := Nat.count_succ ..

theorem onesBelow_mono (i : ℕ) {J J' : ℕ} (hJ : J ≤ J') : onesBelow h i J ≤ onesBelow h i J' :=
  Nat.count_monotone _ hJ

theorem onesBefore_zero : onesBefore h 0 = 0 := Finset.sum_range_zero _

theorem onesBefore_succ (i : ℕ) : onesBefore h (i + 1) = onesBefore h i + onesBelow h i 256 :=
  Finset.sum_range_succ ..

theorem onesBefore_mono {i i' : ℕ} (hi : i ≤ i') : onesBefore h i ≤ onesBefore h i' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hi)

/-- The position of a 1 lies before the positions of the next polynomial. -/
theorem pos_lt_succ {i j : ℕ} (hij : hintAt h i j) :
    onesBefore h i + onesBelow h i j < onesBefore h (i + 1) := by
  obtain ⟨_, hj, _⟩ := id hij
  have h1 := onesBelow_succ h i j
  have h2 := onesBelow_mono h i (show j + 1 ≤ 256 by omega)
  simp only [hij, ite_true] at h1
  rw [onesBefore_succ]
  omega

/-- Positions increase in row-major order. -/
theorem pos_lt {i j i' j' : ℕ} (hlt : i' < i ∨ (i' = i ∧ j' < j)) (hij : hintAt h i' j') :
    onesBefore h i' + onesBelow h i' j' < onesBefore h i + onesBelow h i j := by
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · have h1 := pos_lt_succ h hij
    have h2 := onesBefore_mono h (show i' + 1 ≤ i by omega)
    omega
  · have h1 := onesBelow_succ h i' j'
    have h2 := onesBelow_mono h i' (show j' + 1 ≤ j by omega)
    simp only [hij, ite_true] at h1
    omega

end Count

theorem ω_le (p : ParameterSet) : ω p ≤ 255 := by cases p <;> decide

theorem byte_toNat (n : ℕ) (hn : n ≤ 255) : (n : Byte).toNat = n := by
  change (UInt8.ofNat n).toNat = n
  rw [UInt8.toNat_ofNat']
  omega

/-- The state of Algorithm 20 before coefficient `j` of `𝐡[i]`: every 1 seen so far is recorded
at its position, the rest of the index area is zero, and the counts of the finished polynomials
are written. -/
structure PackInv (p : ParameterSet) (h : Vector R₂ (k p)) (i j : ℕ)
    (y : ByteVec (ω p + k p)) (Index : ℕ) : Prop where
  index : Index = onesBefore h i + onesBelow h i j
  ones : ∀ i' j', (i' < i ∨ (i' = i ∧ j' < j)) → hintAt h i' j' →
    ∀ (t : ℕ) (ht : t < ω p + k p), t = onesBefore h i' + onesBelow h i' j' → y[t].toNat = j'
  zeros : ∀ (t : ℕ) (ht : t < ω p), Index ≤ t → y[t] = 0
  counts : ∀ (i' : ℕ) (hi : i' < k p), i' < i → y[ω p + i'].toNat = onesBefore h (i' + 1)

section Pack

variable {p : ParameterSet} {h : Vector R₂ (k p)}

theorem PackInv.init : PackInv p h 0 0 (Vector.replicate _ 0) 0 where
  index := by rw [onesBefore_zero, onesBelow_zero]
  ones := by intro i' j' hlt; omega
  zeros := by intro t ht _; simp
  counts := by intro i' _ hlt; omega

theorem PackInv.skip {i j : ℕ} {y : ByteVec (ω p + k p)} {Index : ℕ}
    (inv : PackInv p h i j y Index) (hij : ¬ hintAt h i j) : PackInv p h i (j + 1) y Index where
  index := by rw [onesBelow_succ]; simp only [hij, ite_false, add_zero]; exact inv.index
  ones := by
    intro i' j' hlt hij'
    refine inv.ones i' j' ?_ hij'
    rcases hlt with hlt | ⟨rfl, hlt⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨rfl, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
      · exact hlt
      · exact absurd hij' hij
  zeros := inv.zeros
  counts := inv.counts

theorem PackInv.write {i j : ℕ} {y : ByteVec (ω p + k p)} {Index : ℕ}
    (hω : onesBefore h (k p) ≤ ω p) (inv : PackInv p h i j y Index) (hij : hintAt h i j) :
    PackInv p h i (j + 1) (y.setIfInBounds Index (j : Byte)) (Index + 1) := by
  obtain ⟨hi, hj, _⟩ := id hij
  have hlt := pos_lt_succ h hij
  have hmono := onesBefore_mono h (show i + 1 ≤ k p by omega)
  have hIndex : Index < ω p := by rw [inv.index]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [onesBelow_succ, inv.index]
    simp only [hij, ite_true]
    omega
  · intro i' j' hlt' hij' t ht et
    by_cases hnew : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hnew
      have : t = Index := by rw [et, inv.index]
      subst this
      rw [Vector.getElem_setIfInBounds_self]
      exact byte_toNat j' (by omega)
    · have hold : i' < i ∨ (i' = i ∧ j' < j) := by omega
      have := pos_lt h (i := i) (j := j) hold hij'
      rw [Vector.getElem_setIfInBounds_ne _ (by rw [inv.index]; omega)]
      exact inv.ones i' j' hold hij' t ht et
  · intro t ht hle
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
    exact inv.zeros t ht (by omega)
  · intro i' hi' hlt'
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
    exact inv.counts i' hi' hlt'

theorem PackInv.row {i : ℕ} {y : ByteVec (ω p + k p)} {Index : ℕ}
    (hω : onesBefore h (k p) ≤ ω p) (inv : PackInv p h i 256 y Index) (hi : i < k p) :
    PackInv p h (i + 1) 0 (y.set (ω p + i) (Index : Byte)) Index := by
  have hmono := onesBefore_mono h (show i + 1 ≤ k p by omega)
  have hsucc := onesBefore_succ h i
  have hI := inv.index
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [onesBelow_zero]; omega
  · intro i' j' hlt' hij' t ht et
    obtain ⟨hi', hj', _⟩ := id hij'
    have h1 := pos_lt_succ h hij'
    have h2 := onesBefore_mono h (show i' + 1 ≤ k p by omega)
    rw [Vector.getElem_set_ne _ _ (by omega)]
    exact inv.ones i' j' (by omega) hij' t ht et
  · intro t ht hle
    rw [Vector.getElem_set_ne _ _ (by omega)]
    exact inv.zeros t ht hle
  · intro i' hi' hlt'
    by_cases he : i' = i
    · subst he
      rw [Vector.getElem_set_self]
      have := ω_le p
      rw [byte_toNat _ (by omega)]
      omega
    · rw [Vector.getElem_set_ne _ _ (by omega)]
      exact inv.counts i' hi' (by omega)

end Pack

/-- The cursor of a loop over `[a:n]` is the first element not yet visited. -/
theorem range_cursor {a n cur : ℕ} {pref suff : List ℕ}
    (hs : [a:n].toList = pref ++ cur :: suff) :
    cur = a + pref.length ∧ cur < n ∧ (pref ++ [cur]).length = pref.length + 1 := by
  have hl := congrArg List.length hs
  have hg : ([a:n].toList)[pref.length]? = some cur := by rw [hs]; simp
  simp only [Std.Legacy.Range.toList, List.length_range', List.length_append, List.length_cons,
    Nat.add_sub_cancel, Nat.div_one] at hl hg
  rw [List.getElem?_eq_getElem (by rw [List.length_range']; omega), List.getElem_range'] at hg
  have := Option.some.inj hg
  refine ⟨by omega, by omega, by simp⟩

theorem range_length (a n : ℕ) : [a:n].toList.length = n - a := by
  simp [Std.Legacy.Range.toList]

theorem hintAt_iff {k : ℕ} (h : Vector R₂ k) {i j : ℕ} (hi : i < k) (hj : j < 256) :
    hintAt h i j ↔ h[i][j] ≠ 0 := by
  have h0 : (0 : Bit) = false := rfl
  rw [h0]
  constructor
  · rintro ⟨_, _, e⟩; simp [e]
  · intro e; exact ⟨hi, hj, by simpa using e⟩

set_option linter.deprecated.syntax false in
/-- Algorithm 20 records every 1 of `𝐡` at its position. -/
theorem HintBitPack_inv (p : ParameterSet) (h : Vector R₂ (k p))
    (hω : onesBefore h (k p) ≤ ω p) :
    ∃ Index, PackInv p h (k p) 0 (HintBitPack p h) Index := by
  generalize hr : HintBitPack p h = r
  apply Id.of_wp_run_eq hr
  mvcgen
  case inv1 => exact ⇓⟨xs, y, Index⟩ => ⌜PackInv p h xs.prefix.length 0 y Index⌝
  case inv2 pref cur suff hs b hinv =>
    exact ⇓⟨xs, y, Index⟩ => ⌜PackInv p h pref.length xs.prefix.length y Index⌝
  case vc1.step.isTrue =>
    rename_i pref1 cur1 suff1 hs1 b1 hinv1 pref cur suff hs b y Index hne hinv
    obtain ⟨e1, l1, -⟩ := range_cursor hs1
    obtain ⟨e2, l2, el⟩ := range_cursor hs
    rw [zero_add] at e1 e2
    subst e1 e2
    have inv : PackInv p h pref1.length pref.length y Index := hinv
    change PackInv p h pref1.length (pref ++ [pref.length]).length _ _
    rw [el]
    exact inv.write hω ((hintAt_iff h l1 l2).2 hne)
  case vc2.step.isFalse =>
    rename_i pref1 cur1 suff1 hs1 b1 hinv1 pref cur suff hs b y Index hne hinv
    obtain ⟨e1, l1, -⟩ := range_cursor hs1
    obtain ⟨e2, l2, el⟩ := range_cursor hs
    rw [zero_add] at e1 e2
    subst e1 e2
    have inv : PackInv p h pref1.length pref.length y Index := hinv
    change PackInv p h pref1.length (pref ++ [pref.length]).length _ _
    rw [el]
    exact inv.skip (fun hij => hne ((hintAt_iff h l1 l2).1 hij))
  case vc3.step.pre =>
    rename_i pref cur suff hs b hinv
    exact hinv
  case vc4.step.post.success =>
    rename_i pref cur suff hs b hinv r Index y hinv2
    obtain ⟨e1, l1, el⟩ := range_cursor hs
    rw [zero_add] at e1
    subst e1
    have inv : PackInv p h pref.length ([0:256].toList).length r.1 r.2 := hinv2
    rw [range_length] at inv
    change PackInv p h (pref ++ [pref.length]).length 0 _ _
    rw [el]
    exact inv.row hω l1
  case vc5.pre => exact PackInv.init
  case vc6.post.success =>
    rename_i r hinv
    have inv : PackInv p h ([0:k p].toList).length 0 r.1 r.2 := hinv
    rw [range_length] at inv
    exact ⟨r.2, inv⟩

end Wychelean.Signatures.MLDSA
