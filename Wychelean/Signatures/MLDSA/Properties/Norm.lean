module

public import Wychelean.Signatures.MLDSA.Properties.Round
public import Wychelean.Signatures.MLDSA.Properties.Encode

/-! FIPS 204 §2.3, §2.4.1: the infinity norm and the typecast between `R` and `R_q`, coefficient
by coefficient. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations

theorem Polynomial.getElem_map {α β : Type} (f : α → β) (w : Polynomial α) (j : ℕ)
    (hj : j < 256) : (w.map f)[j] = f w[j] := Vector.getElem_map ..

theorem Polynomial.getElem_zipWith {α β γ : Type} (f : α → β → γ) (v : Polynomial α)
    (w : Polynomial β) (j : ℕ) (hj : j < 256) : (v.zipWith f w)[j] = f v[j] w[j] :=
  Vector.getElem_zipWith ..

/-! ### The infinity norm -/

theorem foldl_max_le {α : Type} [InfNorm α] (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun m w => max m (‖w‖∞)) init ∧
      ∀ x ∈ l, ‖x‖∞ ≤ l.foldl (fun m w => max m (‖w‖∞)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (max init (‖a‖∞))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

/-- Every entry is bounded by the norm of the vector. -/
theorem norm_getElem_le {α : Type} [InfNorm α] {n : ℕ} (v : Vector α n) (i : ℕ) (hi : i < n) :
    ‖v[i]‖∞ ≤ ‖v‖∞ := by
  change _ ≤ v.foldl (fun m w => max m (‖w‖∞)) 0
  rw [← Vector.foldl_toList]
  exact (foldl_max_le v.toList 0).2 _ (by simp)

/-- Every coefficient is bounded by the norm of the polynomial. -/
theorem Polynomial.norm_getElem_le {α : Type} [InfNorm α] (w : Polynomial α) (j : ℕ)
    (hj : j < 256) : ‖w[j]‖∞ ≤ ‖w‖∞ := MLDSA.norm_getElem_le w.coeffs j hj

/-- Every coefficient of every entry is bounded by the norm of the vector. -/
theorem norm_coeff_le {α : Type} [InfNorm α] {n : ℕ} (v : Vector (Polynomial α) n) (i : ℕ)
    (hi : i < n) (j : ℕ) (hj : j < 256) : ‖v[i][j]‖∞ ≤ ‖v‖∞ :=
  le_trans (Polynomial.norm_getElem_le _ j hj) (norm_getElem_le v i hi)

theorem norm_map {α β : Type} [InfNorm α] [InfNorm β] {n : ℕ} (f : α → β)
    (hf : ∀ x, ‖f x‖∞ = ‖x‖∞) (v : Vector α n) : ‖v.map f‖∞ = ‖v‖∞ := by
  change (v.map f).foldl (fun m w => max m (‖w‖∞)) 0 = v.foldl (fun m w => max m (‖w‖∞)) 0
  rw [Vector.foldl_map]
  simp only [hf]

/-- `‖𝐳 mod± q‖∞ = ‖𝐳‖∞`: the norm on `R_q` is the norm of the centred representative. -/
theorem norm_modPM {n : ℕ} (z : Vector Rq n) : ‖(z mod± q : Vector R n)‖∞ = ‖z‖∞ :=
  norm_map _ (fun w => norm_map (α := Zq) (β := ℤ) _ (fun _ => rfl) w.coeffs) z

/-! ### Typecasts -/

theorem modPM_getElem {n : ℕ} (z : Vector Rq n) (a : ℕ) (i : ℕ) (hi : i < n) (j : ℕ)
    (hj : j < 256) : (z mod± a : Vector R n)[i][j] = z[i][j] mod± a := by
  change ((z.map fun w : Rq => w.map (· mod± a))[i])[j] = _
  rw [Vector.getElem_map, Polynomial.getElem_map _ _ _ hj]

theorem cast_getElem {n : ℕ} (v : Vector R n) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 256) :
    (v : Vector Rq n)[i][j] = ((v[i][j] : ℤ) : Zq) := by
  change ((v.map (Polynomial.map Int.cast))[i])[j] = _
  rw [Vector.getElem_map, Polynomial.getElem_map _ _ _ hj]

theorem cast_modPM_coeff (x : Zq) : (((x mod± q : ℤ)) : Zq) = x := by
  have h : (x.val : ℤ) % (q : ℕ) = x.val := Int.emod_eq_of_lt (val_nonneg x) (val_lt x)
  rw [modPM_zmod, modPM_int, h]
  split_ifs
  · simp
  · have hq : (8380417 : Zq) = 0 := ZMod.natCast_self q
    push_cast
    rw [hq, sub_zero, ZMod.natCast_zmod_val]

/-- Typecasting `𝐳 mod± q` back to `R_q` gives `𝐳`. -/
theorem cast_modPM {n : ℕ} (z : Vector Rq n) : ((z mod± q : Vector R n) : Vector Rq n) = z := by
  ext i hi : 1
  ext j hj : 1
  rw [cast_getElem _ _ hi _ hj, modPM_getElem _ _ _ hi _ hj, cast_modPM_coeff]

/-- Coefficients of `𝐳 mod± q` are within the norm of `𝐳`, as `sigEncode` requires. -/
theorem inRange_modPM (p : ParameterSet) {n : ℕ} (z : Vector Rq n) (hz : ‖z‖∞ < γ₁ p - β p) :
    InRange (z mod± q : Vector R n) (-((γ₁ p - 1 : ℕ) : ℤ)) (γ₁ p) := by
  intro i hi j hj
  have h := norm_coeff_le z i hi j hj
  rw [modPM_getElem _ _ _ hi _ hj]
  change (z[i][j] mod± q : ℤ).natAbs ≤ _ at h
  omega

end Wychelean.Signatures.MLDSA
