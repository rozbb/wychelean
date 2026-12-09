module

public import Wychelean.Signatures.MLDSA.Properties.Linear
public import Wychelean.Signatures.MLDSA.Properties.Norm
public import Wychelean.Signatures.MLDSA.Sample
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! FIPS 204 §6.2, §7.3: `‖c𝐬‖∞ ≤ τ ⋅ η = β` for a challenge `c` of Algorithm 29 and `𝐬` with
coefficients in `[−η, η]`.

Algorithm 29 writes one `±1` per iteration, so the absolute values of the coefficients of `c` sum
to at most `τ`. This holds for whatever index the rejection loop of step 8 returns, so it needs no
assumption on that loop. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean Wychelean.Hashes
open scoped Wychelean.Notations Wychelean.Utils.Linear
open Wychelean.Utils.PolyRing
open _root_.Wychelean.Signatures.MLDSA.Polynomial (NTT)
open PolyVector (NTT)
open Tq (NTTInv)
open NTTVector (NTTInv)

/-! ### The sum of the absolute values of the coefficients -/

/-- `∑ᵢ |cᵢ|`. -/
def ell1 (c : Vector ℤ 256) : ℕ := ∑ i : Fin 256, c[i.val].natAbs

theorem ell1_replicate : ell1 (Vector.replicate 256 0) = 0 := by
  simp [ell1]

theorem ell1_set (c : Vector ℤ 256) (i : ℕ) (hi : i < 256) (x : ℤ) :
    ell1 (c.set i x) + c[i].natAbs = ell1 c + x.natAbs := by
  unfold ell1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin 256)),
    ← Finset.add_sum_erase (f := fun a : Fin 256 => c[a.val].natAbs) _
      (Finset.mem_univ (⟨i, hi⟩ : Fin 256))]
  have h : ∑ a ∈ Finset.univ.erase (⟨i, hi⟩ : Fin 256), (c.set i x)[a.val].natAbs =
      ∑ a ∈ Finset.univ.erase (⟨i, hi⟩ : Fin 256), c[a.val].natAbs := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : i ≠ a.val := fun h => (Finset.mem_erase.1 ha).1 (Fin.ext h.symm)
    rw [Vector.getElem_set_ne _ _ hne]
  rw [h]
  simp only [Vector.getElem_set_self]
  omega

/-- Algorithm 29, steps 11–12 add at most one to the sum, for every `j`. -/
theorem ell1_step (c : Vector ℤ 256) (i j : ℕ) (hi : i < 256) (hj : j < 256) (x : ℤ)
    (hx : x.natAbs = 1) : ell1 ((c.set i c[j]).set j x) ≤ ell1 c + 1 := by
  have h1 := ell1_set c i hi c[j]
  have h2 := ell1_set (c.set i c[j]) j hj x
  have h3 : (c.set i c[j])[j] = c[j] := by
    rw [Vector.getElem_set]
    split <;> rfl
  rw [h3] at h2
  omega

theorem natAbs_neg_one_pow (n : ℕ) : ((-1 : ℤ) ^ n).natAbs = 1 := by
  rw [Int.natAbs_pow]
  simp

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

set_option maxRecDepth 8192 in
/-- Algorithm 29: the absolute values of the coefficients of the challenge sum to at most `τ`. -/
theorem ell1_SampleInBall (p : ParameterSet) (ρ : ByteVec («λ» p / 4)) :
    ell1 (SampleInBall p ρ).coeffs ≤ τ p := by
  unfold SampleInBall
  simp only [Id.run, bind, pure, Std.Legacy.Range.forIn'_eq_forIn'_range']
  refine le_trans (forIn'_list_invariant (β := Vector ℤ 256 × _) (fun n b => ell1 b.1 ≤ n) _ _ _ 0 ?_ ?_) ?_
  · exact le_of_eq ell1_replicate
  · intro a h b m hm
    refine ⟨_, rfl, ?_⟩
    dsimp only
    refine le_trans (ell1_step _ _ _ ?_ ?_ _ (natAbs_neg_one_pow _)) (Nat.add_le_add_right hm 1)
    · have hmem := List.mem_range'_1.1 h
      simp only [Std.Legacy.Range.size] at hmem
      omega
    · exact UInt8.toNat_lt _
  · simp only [List.length_range', Std.Legacy.Range.size]
    omega

/-! ### Multiplication in `R_q` -/

/-- The product in `R_q` is the negacyclic convolution. -/
theorem Polynomial.getElem_mul (f g : Rq) (k : ℕ) (hk : k < 256) :
    (f * g)[k] = ∑ i : Fin 256, ∑ j : Fin 256,
      if i.val + j.val = k then f[i.val] * g[j.val]
      else if i.val + j.val = k + 256 then -1 * (f[i.val] * g[j.val])
      else 0 := by
  change (Polynomial.ofPolyMod (f.toPolyMod * g.toPolyMod))[k] = _
  rw [Polynomial.getElem_ofPolyMod, ← PolyQuot.poly_getElem, PolyQuot.poly_mul_binomial,
    Poly.getElem_mulMod]
  rfl

/-- `‖x‖∞ ≤ |x|` for the image in `ℤ_q` of an integer `x`. -/
theorem norm_intCast_le (x : ℤ) : ‖(x : Zq)‖∞ ≤ x.natAbs := by
  change ((x : Zq) mod± q : ℤ).natAbs ≤ _
  have h : (((x : Zq).val : ℕ) : ℤ) = x % 8380417 := ZMod.val_intCast x
  rw [modPM_zmod, modPM_int, h, show ((q : ℕ) : ℤ) = 8380417 from rfl]
  split_ifs <;> omega

/-- The negacyclic convolution of integer coefficient arrays. -/
def conv (c s : R) (k : ℕ) : ℤ :=
  ∑ i : Fin 256, ∑ j : Fin 256,
    if i.val + j.val = k then c[i.val] * s[j.val]
    else if i.val + j.val = k + 256 then -(c[i.val] * s[j.val])
    else 0

theorem conv_natAbs_le (c s : R) (e : ℕ) (hs : ∀ (j : ℕ) (hj : j < 256), s[j].natAbs ≤ e)
    (k : ℕ) (hk : k < 256) : (conv c s k).natAbs ≤ ell1 c.coeffs * e := by
  unfold conv ell1
  rw [Finset.sum_mul]
  refine le_trans (Finset.le_sum_of_subadditive _ (le_of_eq Int.natAbs_zero) Int.natAbs_add_le _ _)
    (Finset.sum_le_sum fun i _ => ?_)
  by_cases hik : i.val ≤ k
  · rw [Finset.sum_eq_single (⟨k - i.val, by omega⟩ : Fin 256)]
    · have h1 : i.val + (k - i.val) = k := by omega
      simp only [h1, ite_true, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hs _ (by omega))
    · intro j _ hj
      have hne : j.val ≠ k - i.val := fun h => hj (Fin.ext h)
      have h1 : ¬ i.val + j.val = k := by omega
      have h2 : ¬ i.val + j.val = k + 256 := by omega
      simp only [h1, h2, ite_false]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (⟨k + 256 - i.val, by omega⟩ : Fin 256)]
    · have h1 : ¬ k + 256 = k := by omega
      have h2 : i.val + (k + 256 - i.val) = k + 256 := by omega
      simp only [h2, h1, ite_false, ite_true, Int.natAbs_neg, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hs _ (by omega))
    · intro j _ hj
      have hne : j.val ≠ k + 256 - i.val := fun h => hj (Fin.ext h)
      have h1 : ¬ i.val + j.val = k := by omega
      have h2 : ¬ i.val + j.val = k + 256 := by omega
      simp only [h1, h2, ite_false]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ### The challenge bound -/

/-- `‖c𝐬‖∞ ≤ (∑ᵢ |cᵢ|) ⋅ e` for `𝐬` with coefficients in `[−e, e]`. -/
theorem norm_mul_le (c : R) {n : ℕ} (s : Vector R n) (e : ℕ) (hs : InRange s (-(e : ℤ)) e)
    (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 256) :
    ‖(NTTInv (NTT (c : Rq) ∘ NTT (s : Vector Rq n)))[i][j]‖∞ ≤ ell1 c.coeffs * e := by
  have hc (a : ℕ) (ha : a < 256) : (c : Rq)[a] = ((c[a] : ℤ) : Zq) :=
    Polynomial.getElem_map _ _ _ ha
  have hsi (b : ℕ) (hb : b < 256) : (s : Vector Rq n)[i][b] = ((s[i][b] : ℤ) : Zq) :=
    cast_getElem s i hi b hb
  have key : (NTTInv (NTT (c : Rq) ∘ NTT (s : Vector Rq n)))[i][j] = ((conv c s[i] j : ℤ) : Zq) := by
    rw [nttInv_scalar_ntt _ _ i hi, Polynomial.getElem_mul _ _ j hj]
    simp only [conv, Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> push_cast <;> 
      first
      | rfl
      | (rw [hc _ a.isLt, hsi _ b.isLt]; exact neg_one_mul _)
      | rw [hc _ a.isLt, hsi _ b.isLt]
  rw [key]
  refine le_trans (norm_intCast_le _) (conv_natAbs_le c s[i] e (fun b hb => ?_) j hj)
  have := hs i hi b hb
  omega

/-- Algorithm 7, step 19: `‖c𝐬‖∞ ≤ β` for a challenge of Algorithm 29 and `𝐬` with coefficients in
`[−η, η]`. -/
theorem norm_challenge_mul_le (p : ParameterSet) (ρ : ByteVec («λ» p / 4)) {n : ℕ}
    (s : Vector R n) (hs : InRange s (-(η p : ℤ)) (η p)) (i : ℕ) (hi : i < n) (j : ℕ)
    (hj : j < 256) :
    ‖(NTTInv (NTT (SampleInBall p ρ : Rq) ∘ NTT (s : Vector Rq n)))[i][j]‖∞ ≤ β p :=
  le_trans (norm_mul_le _ s _ hs i hi j hj) (Nat.mul_le_mul_right _ (ell1_SampleInBall p ρ))

end Wychelean.Signatures.MLDSA
