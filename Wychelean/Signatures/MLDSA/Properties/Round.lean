module

public import Wychelean.Signatures.MLDSA.Round
public import Wychelean.Signatures.MLDSA.Encode
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs

/-! FIPS 204 §7.4: the rounding algorithms decompose their input, and hints recover the high
bits of a perturbed value. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open scoped Wychelean.Notations

theorem Polynomial.getElem_map {α β : Type} (f : α → β) (w : Polynomial α) (j : ℕ)
    (hj : j < 256) : (w.map f)[j] = f w[j] := Vector.getElem_map ..

theorem Polynomial.getElem_zipWith {α β γ : Type} (f : α → β → γ) (v : Polynomial α)
    (w : Polynomial β) (j : ℕ) (hj : j < 256) : (v.zipWith f w)[j] = f v[j] w[j] :=
  Vector.getElem_zipWith ..

/-- `r mod± α` on integers, with the reduction written out. -/
theorem modPM_int (m : ℤ) (α : ℕ) :
    m mod± α = if m % α ≤ α / 2 then m % α else m % α - α := rfl

/-- `r mod± α` for `r ∈ ℤ_q` reduces the representative of `r`. -/
theorem modPM_zmod (r : Zq) (α : ℕ) : r mod± α = (r.val : ℤ) mod± α := rfl

theorem val_lt (r : Zq) : (r.val : ℤ) < 8380417 := by
  exact_mod_cast ZMod.val_lt r

theorem val_nonneg (r : Zq) : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _

/-! ### Algorithm 35 -/

/-- `r = r₁ ⋅ 2^d + r₀`. -/
theorem power2Round_eq (r : Zq) :
    (r.val : ℤ) = (Power2Round r).1 * 2 ^ d + (Power2Round r).2 := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  simp only [Power2Round, modPM_int]
  generalize (r.val : ℤ) = x at h0 h1 ⊢
  norm_num
  split_ifs <;> omega

/-- `−2^{d−1} < r₀ ≤ 2^{d−1}`, the range that `skEncode` packs. -/
theorem power2Round_snd (r : Zq) :
    -2 ^ (d - 1) < (Power2Round r).2 ∧ (Power2Round r).2 ≤ 2 ^ (d - 1) := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  simp only [Power2Round, modPM_int]
  generalize (r.val : ℤ) = x at h0 h1 ⊢
  norm_num
  split_ifs <;> omega

/-- `0 ≤ r₁ ≤ 2^{bitlen (q−1) − d} − 1`, the range that `pkEncode` packs. -/
theorem power2Round_fst (r : Zq) :
    0 ≤ (Power2Round r).1 ∧ (Power2Round r).1 ≤ 1023 := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  simp only [Power2Round, modPM_int]
  generalize (r.val : ℤ) = x at h0 h1 ⊢
  norm_num
  split_ifs <;> omega

theorem power2Round_getElem {n : ℕ} (t : Vector Rq n) (i : ℕ) (hi : i < n) (j : ℕ)
    (hj : j < 256) :
    (PolyVector.Power2Round t).1[i][j] = (Power2Round t[i][j]).1 ∧
      (PolyVector.Power2Round t).2[i][j] = (Power2Round t[i][j]).2 := by
  simp only [PolyVector.Power2Round, Polynomial.Power2Round, Vector.getElem_map]
  rw [Polynomial.getElem_map _ _ _ hj, Polynomial.getElem_map _ _ _ hj]
  exact ⟨rfl, rfl⟩

/-- `𝐭₁` is in the range that `pkEncode` packs. -/
theorem power2Round_fst_inRange {n : ℕ} (t : Vector Rq n) :
    InRange (PolyVector.Power2Round t).1 0 (2 ^ (bitlen (q - 1) - d) - 1 : ℕ) := by
  intro i hi j hj
  rw [(power2Round_getElem t i hi j hj).1]
  have h := power2Round_fst t[i][j]
  have e : ((2 ^ (bitlen (q - 1) - d) - 1 : ℕ) : ℤ) = 1023 := by decide
  rw [e]
  exact h

/-- `𝐭₀` is in the range that `skEncode` packs. -/
theorem power2Round_snd_inRange {n : ℕ} (t : Vector Rq n) :
    InRange (PolyVector.Power2Round t).2 (-((2 ^ (d - 1) - 1 : ℕ) : ℤ)) (2 ^ (d - 1) : ℕ) := by
  intro i hi j hj
  rw [(power2Round_getElem t i hi j hj).2]
  have h := power2Round_snd t[i][j]
  norm_num at h ⊢
  omega

/-- `(𝐭₁, 𝐭₀) = Power2Round(𝐭)` are in the ranges that `pkEncode` and `skEncode` pack. -/
theorem power2Round_inRange {n : ℕ} {t : Vector Rq n} {t₁ t₀ : Vector R n}
    (ht : PolyVector.Power2Round t = (t₁, t₀)) :
    InRange t₁ 0 (2 ^ (bitlen (q - 1) - d) - 1 : ℕ) ∧
      InRange t₀ (-((2 ^ (d - 1) - 1 : ℕ) : ℤ)) (2 ^ (d - 1) : ℕ) := by
  have h₁ := power2Round_fst_inRange t
  have h₀ := power2Round_snd_inRange t
  rw [ht] at h₁ h₀
  exact ⟨h₁, h₀⟩

/-! ### Algorithm 36 -/

/-- `r ≡ r₁ ⋅ 2γ₂ + r₀ (mod q)`. -/
theorem decompose_eq (p : ParameterSet) (r : Zq) :
    (((Decompose p r).1 * (2 * γ₂ p) + (Decompose p r).2 : ℤ) : Zq) = r := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  have hr : ((r.val : ℤ) : Zq) = r := by simp
  have key : (Decompose p r).1 * (2 * γ₂ p) + (Decompose p r).2 = r.val ∨
      (Decompose p r).1 * (2 * γ₂ p) + (Decompose p r).2 = (r.val : ℤ) - q := by
    simp only [Decompose, modPM_int, Id.run, pure]
    generalize (r.val : ℤ) = x at h0 h1 ⊢
    cases p <;> norm_num <;> split_ifs <;> omega
  rcases key with h | h
  · rw [h, hr]
  · rw [h, Int.cast_sub, hr, Int.cast_natCast, ZMod.natCast_self, sub_zero]

/-- `−γ₂ ≤ r₀ ≤ γ₂`; the lower bound is attained only when `r⁺ − r₀ = q − 1`. -/
theorem decompose_snd (p : ParameterSet) (r : Zq) :
    -(γ₂ p : ℤ) ≤ (Decompose p r).2 ∧ (Decompose p r).2 ≤ γ₂ p := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  simp only [Decompose, modPM_int, Id.run, pure]
  generalize (r.val : ℤ) = x at h0 h1 ⊢
  cases p <;> norm_num <;> split_ifs <;> omega

/-- `0 ≤ r₁ ≤ (q − 1)/(2γ₂) − 1`, the range that `w1Encode` packs. -/
theorem decompose_fst (p : ParameterSet) (r : Zq) :
    0 ≤ (Decompose p r).1 ∧ (Decompose p r).1 ≤ ((q - 1) / (2 * γ₂ p) - 1 : ℕ) := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  simp only [Decompose, modPM_int, Id.run, pure]
  generalize (r.val : ℤ) = x at h0 h1 ⊢
  cases p <;> norm_num <;> split_ifs <;> omega

theorem highBits_range (p : ParameterSet) (r : Zq) :
    0 ≤ HighBits p r ∧ HighBits p r ≤ ((q - 1) / (2 * γ₂ p) - 1 : ℕ) := decompose_fst p r

theorem lowBits_range (p : ParameterSet) (r : Zq) :
    -(γ₂ p : ℤ) ≤ LowBits p r ∧ LowBits p r ≤ γ₂ p := decompose_snd p r

/-! ### Algorithms 39 and 40 -/

theorem val_add (r z : Zq) : (((r + z).val : ℕ) : ℤ) = ((r.val : ℤ) + z.val) % 8380417 := by
  rw [ZMod.val_add]
  norm_num

/-- `‖z‖∞` for `z ∈ ℤ_q`, with the reduction written out. -/
theorem norm_zmod (z : Zq) : ‖z‖∞ = ((z.val : ℤ) mod± q).natAbs := rfl

/-- `0 ≤ UseHint(h, r) ≤ (q − 1)/(2γ₂) − 1`, the range that `w1Encode` packs. -/
theorem useHint_range (p : ParameterSet) (h : Bit) (r : Zq) :
    0 ≤ UseHint p h r ∧ UseHint p h r ≤ ((q - 1) / (2 * γ₂ p) - 1 : ℕ) := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  simp only [UseHint, Decompose, modPM_int, Id.run, pure]
  generalize (r.val : ℤ) = x at h0 h1 ⊢
  cases p <;> norm_num <;> split_ifs <;> omega

/-- `𝐰₁ = HighBits(𝐰)` is in the range that `w1Encode` packs. -/
theorem PolyVector.highBits_inRange (p : ParameterSet) {n : ℕ} (w : Vector Rq n) :
    InRange (PolyVector.HighBits p w) 0 ((q - 1) / (2 * γ₂ p) - 1 : ℕ) := by
  intro j hj i hi
  have e : (PolyVector.HighBits p w)[j][i] = MLDSA.HighBits p w[j][i] := by
    simp only [PolyVector.HighBits, Vector.getElem_map]
    exact Vector.getElem_map ..
  rw [e]
  exact highBits_range p _

/-- `𝐰₁' = UseHint(𝐡, 𝐰')` is in the range that `w1Encode` packs. -/
theorem PolyVector.useHint_inRange (p : ParameterSet) {n : ℕ} (h : Vector R₂ n)
    (w : Vector Rq n) :
    InRange (PolyVector.UseHint p h w) 0 ((q - 1) / (2 * γ₂ p) - 1 : ℕ) := by
  intro j hj i hi
  have e : (PolyVector.UseHint p h w)[j][i] = MLDSA.UseHint p h[j][i] w[j][i] := by
    simp only [PolyVector.UseHint, Vector.getElem_zipWith]
    exact Vector.getElem_zipWith ..
  rw [e]
  exact useHint_range p _ _

/-- `HighBits` in closed form. -/
theorem highBits_eq (p : ParameterSet) (r : Zq) :
    HighBits p r = if (r.val : ℤ) - (r.val : ℤ) mod± (2 * γ₂ p) = q - 1 then 0
      else ((r.val : ℤ) - (r.val : ℤ) mod± (2 * γ₂ p)) / (2 * γ₂ p) := by
  simp only [HighBits, Decompose, Id.run, pure]
  split <;> rfl

/-- `LowBits` in closed form. -/
theorem lowBits_eq (p : ParameterSet) (r : Zq) :
    LowBits p r = if (r.val : ℤ) - (r.val : ℤ) mod± (2 * γ₂ p) = q - 1
      then (r.val : ℤ) mod± (2 * γ₂ p) - 1 else (r.val : ℤ) mod± (2 * γ₂ p) := by
  simp only [LowBits, Decompose, Id.run, pure]
  split <;> rfl

theorem bit_one : (1 : Bit) = true := rfl

/-- `UseHint(0, r) = HighBits(r)`. -/
theorem useHint_false (p : ParameterSet) (r : Zq) : UseHint p false r = HighBits p r := by
  simp [UseHint, HighBits, bit_one]

/-- `UseHint(1, r)` moves the high bits of `r` up or down by one, modulo `m`. -/
theorem useHint_true (p : ParameterSet) (r : Zq) :
    UseHint p true r =
      if 0 < LowBits p r then (HighBits p r + 1) % (((q : ℤ) - 1) / (2 * (γ₂ p : ℤ)))
      else (HighBits p r - 1) % (((q : ℤ) - 1) / (2 * (γ₂ p : ℤ))) := by
  simp only [UseHint, HighBits, LowBits, bit_one, true_and]
  split_ifs <;> omega

/-- FIPS 204 §7.4: if `‖z‖∞ ≤ γ₂`, the hint `MakeHint(z, r)` lets `UseHint` recover the high
bits of `r + z` from `r`. -/
theorem useHint_makeHint (p : ParameterSet) (z r : Zq) (hz : ‖z‖∞ ≤ γ₂ p) :
    UseHint p (MakeHint p z r) r = HighBits p (r + z) := by
  by_cases he : HighBits p r = HighBits p (r + z)
  · have hm : MakeHint p z r = false := by simp [MakeHint, he]
    rw [hm, useHint_false, he]
  · have hm : MakeHint p z r = true := by simp [MakeHint, he]
    rw [hm, useHint_true]
    have h1 := val_lt r
    have h0 := val_nonneg r
    have h3 := val_lt z
    have h2 := val_nonneg z
    have hz' : -(γ₂ p : ℤ) ≤ (z.val : ℤ) mod± q ∧ (z.val : ℤ) mod± q ≤ γ₂ p := by
      rw [norm_zmod] at hz
      omega
    clear hz hm
    have hsum : ((r + z).val : ℤ) = r.val + z.val ∨ ((r + z).val : ℤ) = r.val + z.val - 8380417 := by
      rw [val_add]
      omega
    rw [modPM_int, Int.emod_eq_of_lt h2 (by exact_mod_cast h3)] at hz'
    simp only [highBits_eq, lowBits_eq, modPM_int] at he ⊢
    have h5 := val_lt (r + z)
    have h4 := val_nonneg (r + z)
    generalize ((r + z).val : ℤ) = w at h4 h5 hsum he ⊢
    generalize (r.val : ℤ) = x at h0 h1 hsum he ⊢
    generalize (z.val : ℤ) = y at h2 h3 hz' hsum
    rcases hsum with rfl | rfl <;> cases p <;> norm_num at hz' he ⊢ <;>
      split_ifs at hz' he ⊢ <;> omega

/-- `‖−z‖∞ = ‖z‖∞`. -/
theorem norm_neg (z : Zq) : ‖-z‖∞ = ‖z‖∞ := by
  have h3 := val_lt z
  have h2 := val_nonneg z
  have hneg : ((-z).val : ℤ) = if z.val = 0 then 0 else 8380417 - (z.val : ℤ) := by
    rw [ZMod.neg_val]
    by_cases h : z = 0
    · simp [h]
    · have hv : z.val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero z).mp h0)
      have hlt : z.val < 8380417 := ZMod.val_lt z
      simp only [h, hv, ↓reduceIte]
      change ((8380417 - z.val : ℕ) : ℤ) = _
      omega
  simp only [norm_zmod, modPM_int, hneg]
  generalize hy : (z.val : ℤ) = y at h2 h3
  have hy' : z.val = 0 ↔ y = 0 := by omega
  simp only [hy']
  norm_num
  split_ifs <;> omega

/-- FIPS 204 §7.4: adding `z` with `‖z‖∞ ≤ b` to `r` does not change the high bits of `r` when
the low bits of `r` are more than `b` away from `±γ₂`. -/
theorem highBits_add (p : ParameterSet) (r z : Zq) (b : ℕ) (hz : ‖z‖∞ ≤ b)
    (hr : ‖LowBits p r‖∞ + b < γ₂ p) : HighBits p (r + z) = HighBits p r := by
  have h1 := val_lt r
  have h0 := val_nonneg r
  have h3 := val_lt z
  have h2 := val_nonneg z
  have h5 := val_lt (r + z)
  have h4 := val_nonneg (r + z)
  have hz' : -(b : ℤ) ≤ (z.val : ℤ) mod± q ∧ (z.val : ℤ) mod± q ≤ b := by
    rw [norm_zmod] at hz
    omega
  have hr' : -(γ₂ p : ℤ) + b < LowBits p r ∧ LowBits p r + b < γ₂ p := by
    change (LowBits p r).natAbs + b < γ₂ p at hr
    omega
  clear hz hr
  have hsum : ((r + z).val : ℤ) = r.val + z.val ∨ ((r + z).val : ℤ) = r.val + z.val - 8380417 := by
    rw [val_add]
    omega
  rw [modPM_int, Int.emod_eq_of_lt h2 (by exact_mod_cast h3)] at hz'
  simp only [highBits_eq, lowBits_eq, modPM_int] at hr' ⊢
  generalize ((r + z).val : ℤ) = w at h4 h5 hsum ⊢
  generalize (r.val : ℤ) = x at h0 h1 hsum hr' ⊢
  generalize (z.val : ℤ) = y at h2 h3 hz' hsum
  rcases hsum with rfl | rfl <;> cases p <;> norm_num at hz' hr' ⊢ <;>
    split_ifs at hz' hr' ⊢ <;> omega

end Wychelean.Signatures.MLDSA
