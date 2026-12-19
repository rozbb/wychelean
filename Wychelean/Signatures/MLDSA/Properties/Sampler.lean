module

public import Wychelean.Signatures.MLDSA.Sample
public import Wychelean.Signatures.MLDSA.Convert
public import Mathlib.Tactic.SplitIfs

/-! FIPS 204 §7.3: the secret vectors of Algorithm 33 have coefficients in `[−η, η]`. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean Wychelean.Hashes
open scoped Wychelean.Notations

/-- A `for` loop over a list whose body never exits early maintains an invariant indexed by the
number of iterations. -/
theorem forIn'_list_invariant {α β : Type} (P : ℕ → β → Prop) (l : List α) (init : β)
    (f : (a : α) → a ∈ l → β → Id (ForInStep β)) (n : ℕ) (h0 : P n init)
    (hstep : ∀ a h b m, P m b → ∃ b', f a h b = ForInStep.yield b' ∧ P (m + 1) b') :
    P (n + l.length) (forIn' (m := Id) l init f) := by
  induction l generalizing init n with
  | nil => exact h0
  | cons a l ih =>
    obtain ⟨b', hb, hP⟩ := hstep a List.mem_cons_self init n h0
    rw [List.forIn'_cons]
    change P _ (match f a List.mem_cons_self init with
      | ForInStep.done b => b
      | ForInStep.yield b => forIn' (m := Id) l b fun a' m b => f a' (List.mem_cons_of_mem a m) b)
    rw [hb]
    have := ih b' (fun a' m b => f a' (List.mem_cons_of_mem a m) b) (n + 1) hP
      (fun a' h b m => hstep a' _ b m)
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact this

/-! ### Algorithm 15 -/

/-- The integers that Algorithm 15 returns. -/
theorem CoeffFromHalfByte_val (p : ParameterSet) (b : ℕ) :
    (CoeffFromHalfByte p b).map (·.val) =
      if η p = 2 ∧ b < 15 then some ((2 : ℤ) - ((b % 5 : ℕ) : ℤ))
      else if η p = 4 ∧ b < 9 then some ((4 : ℤ) - (b : ℤ)) else none := by
  unfold CoeffFromHalfByte
  split_ifs <;> rfl

/-! ### Algorithm 31 -/

/-- Algorithm 31 returns coefficients in `[−η, η]`. -/
theorem RejBoundedPoly_range (p : ParameterSet) (ρ : ByteVec 66) (i : ℕ) (hi : i < 256) :
    -(η p : ℤ) ≤ (RejBoundedPoly p ρ)[i] ∧ (RejBoundedPoly p ρ)[i] ≤ η p := by
  change -(η p : ℤ) ≤ (RejBoundedPoly p ρ).coeffs[i] ∧ (RejBoundedPoly p ρ).coeffs[i] ≤ η p
  unfold RejBoundedPoly
  simp only [Id.run, bind, pure, Vector.getElem_map]
  exact Subtype.property (p := fun z : ℤ => -(η p : ℤ) ≤ z ∧ z ≤ η p) _

/-! ### Algorithm 33 -/

/-- A `for` loop that writes in-range polynomials keeps every entry in range. -/
theorem InRange.set {n : ℕ} {v : Vector R n} {a b : ℤ} (hv : InRange v a b) (r : ℕ) (hr : r < n)
    (w : R) (hw : ∀ (i : ℕ) (hi : i < 256), a ≤ w[i] ∧ w[i] ≤ b) : InRange (v.set r w) a b := by
  intro j hj i hi
  rw [Vector.getElem_set]
  split
  · exact hw i hi
  · exact hv j hj i hi

theorem InRange.zero (p : ParameterSet) (n : ℕ) :
    InRange (Vector.replicate n (0 : R)) (-(η p : ℤ)) (η p) := by
  intro j hj i hi
  rw [Vector.getElem_replicate]
  change -(η p : ℤ) ≤ (Vector.replicate 256 (0 : ℤ))[i] ∧ (Vector.replicate 256 (0 : ℤ))[i] ≤ η p
  rw [Vector.getElem_replicate]
  omega

/-- Algorithm 33 returns vectors with coefficients in `[−η, η]`. -/
theorem ExpandS_range (p : ParameterSet) (ρ : ByteVec 64) :
    InRange (ExpandS p ρ).1 (-(η p : ℤ)) (η p) ∧ InRange (ExpandS p ρ).2 (-(η p : ℤ)) (η p) := by
  unfold ExpandS
  simp only [Id.run, bind, pure, Std.Legacy.Range.forIn'_eq_forIn'_range']
  refine ⟨?_, ?_⟩
  · refine forIn'_list_invariant (β := Vector R (ℓ p)) (fun _ v => InRange v (-(η p : ℤ)) (η p))
      _ _ _ 0 (InRange.zero p _) (fun a ha v m hv => ⟨_, rfl, ?_⟩)
    have hmem := List.mem_range'_1.1 ha
    simp only [Std.Legacy.Range.size] at hmem
    exact hv.set _ (by omega) _ (RejBoundedPoly_range p _)
  · refine forIn'_list_invariant (β := Vector R (k p)) (fun _ v => InRange v (-(η p : ℤ)) (η p))
      _ _ _ 0 (InRange.zero p _) (fun a ha v m hv => ⟨_, rfl, ?_⟩)
    have hmem := List.mem_range'_1.1 ha
    simp only [Std.Legacy.Range.size] at hmem
    exact hv.set _ (by omega) _ (RejBoundedPoly_range p _)

/-- `(𝐬₁, 𝐬₂) = ExpandS(ρ)` have coefficients in `[−η, η]`, the range that `skEncode` packs. -/
theorem ExpandS_inRange (p : ParameterSet) {ρ : ByteVec 64} {s₁ : Vector R (ℓ p)}
    {s₂ : Vector R (k p)} (hs : ExpandS p ρ = (s₁, s₂)) :
    InRange s₁ (-(η p : ℤ)) (η p) ∧ InRange s₂ (-(η p : ℤ)) (η p) := by
  have h := ExpandS_range p ρ
  rw [hs] at h
  exact h

end Wychelean.Signatures.MLDSA
