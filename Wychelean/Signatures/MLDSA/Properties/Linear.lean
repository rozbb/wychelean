module

public import Wychelean.Signatures.MLDSA.Properties.NTT
public import Mathlib.Algebra.BigOperators.Fin

/-! FIPS 204 §2.5, §7.6: arithmetic on vectors and matrices over `T_q` (Algorithms 46–48), entry
by entry. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean
open scoped Wychelean.Notations Wychelean.Utils.Linear
open Wychelean.Utils.Linear (Mat)

theorem ScalarVectorNTT_eq {l : ℕ} (c : Tq) (v : Vector Tq l) :
    ScalarVectorNTT c v = Vector.ofFn fun i : Fin l => c * v[i.val] := by
  unfold ScalarVectorNTT
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl]
  rw [foldl_attach_range' (n' := l) (hn := by simp [Std.Legacy.Range.size])]
  ext i hi : 1
  simp only [zero_add, one_mul, Vector.getElem_ofFn]
  exact foldl_set_all (fun _ (i : Fin l) => MultiplyNTT c v[i.val]) (fun _ _ _ _ => rfl) _ ⟨i, hi⟩

/-- Algorithm 47, entry by entry. -/
theorem ScalarVectorNTT_getElem {l : ℕ} (c : Tq) (v : Vector Tq l) (i : ℕ) (hi : i < l) :
    (ScalarVectorNTT c v)[i] = c * v[i] := by
  rw [ScalarVectorNTT_eq, Vector.getElem_ofFn]

theorem AddVectorNTT_eq {l : ℕ} (v w : Vector Tq l) :
    AddVectorNTT v w = Vector.ofFn fun i : Fin l => v[i.val] + w[i.val] := by
  unfold AddVectorNTT
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl]
  rw [foldl_attach_range' (n' := l) (hn := by simp [Std.Legacy.Range.size])]
  ext i hi : 1
  simp only [zero_add, one_mul, Vector.getElem_ofFn]
  exact foldl_set_all (fun _ (i : Fin l) => AddNTT v[i.val] w[i.val]) (fun _ _ _ _ => rfl) _
    ⟨i, hi⟩

/-- Algorithm 46, entry by entry. -/
theorem AddVectorNTT_getElem {l : ℕ} (v w : Vector Tq l) (i : ℕ) (hi : i < l) :
    (AddVectorNTT v w)[i] = v[i] + w[i] := by
  rw [AddVectorNTT_eq, Vector.getElem_ofFn]

/-- Accumulating `g j` into entry `i` for every `j`. -/
theorem foldl_accumulate {k l : ℕ} (g : Fin l → Tq) (a : Vector Tq k) (i : ℕ) (hi : i < k) :
    Fin.foldl l (fun (a : Vector Tq k) j => a.set i (a[i] + g j)) a =
      a.set i (a[i] + ∑ j, g j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc]
    simp only [Vector.getElem_set_self, Vector.set_set, add_assoc]

theorem MatrixVectorNTT_eq {k l : ℕ} (M : Mat Tq k l) (v : Vector Tq l) :
    MatrixVectorNTT M v =
      Vector.ofFn fun i : Fin k => ∑ j : Fin l, M[i.val][j.val] * v[j.val] := by
  unfold MatrixVectorNTT
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', bind_pure_comp,
    List.forIn'_pure_yield_eq_foldl, map_pure]
  rw [foldl_attach_range' (n' := k) (hn := by simp [Std.Legacy.Range.size])]
  have hF (b : Vector Tq k) (i : Fin k) :
      Fin.foldl l (fun (b : Vector Tq k) (j : Fin l) =>
        b.set i.val (AddNTT b[i.val] (MultiplyNTT M[i.val][j.val] v[j.val]))) b =
      b.set i.val (b[i.val] + ∑ j : Fin l, M[i.val][j.val] * v[j.val]) :=
    foldl_accumulate (fun j => M[i.val][j.val] * v[j.val]) b i.val i.isLt
  change Fin.foldl k _ _ = _
  conv_lhs =>
    arg 2
    ext b i
    rw [foldl_attach_range' (n' := l) (hn := by simp [Std.Legacy.Range.size])]
    simp only [zero_add, one_mul]
    rw [hF]
  ext i hi : 1
  rw [Vector.getElem_ofFn]
  refine (foldl_set_all (fun (a : Vector Tq k) (i : Fin k) =>
    a[i.val] + ∑ j : Fin l, M[i.val][j.val] * v[j.val]) (fun a b i h => by rw [h]) _
    ⟨i, hi⟩).trans ?_
  rw [Vector.getElem_replicate, zero_add]

/-- Algorithm 48, entry by entry: `(𝐌̂ ∘ 𝐯̂)[i] = ∑ⱼ 𝐌̂[i, j] ∘ 𝐯̂[j]`. -/
theorem MatrixVectorNTT_getElem {k l : ℕ} (M : Mat Tq k l) (v : Vector Tq l) (i : ℕ)
    (hi : i < k) : (MatrixVectorNTT M v)[i] = ∑ j : Fin l, M[i][j.val] * v[j.val] := by
  rw [MatrixVectorNTT_eq, Vector.getElem_ofFn]

open _root_.Wychelean.Signatures.MLDSA.Polynomial (NTT)
open PolyVector (NTT)
open Tq (NTTInv)
open NTTVector (NTTInv)

/-- FIPS 204 §2.5: `NTT⁻¹(𝐀̂ ∘ NTT(𝐲))` is the product of the matrix `NTT⁻¹(𝐀̂)` with `𝐲`. -/
theorem nttInv_matrix_ntt {k l : ℕ} (A : Mat Tq k l) (y : Vector Rq l) (i : ℕ) (hi : i < k) :
    (NTTInv (A ∘ NTT y))[i] = ∑ j : Fin l, NTTInv A[i][j.val] * y[j.val] := by
  change ((MatrixVectorNTT A (y.map Polynomial.NTT)).map Tq.NTTInv)[i] = _
  rw [Vector.getElem_map, MatrixVectorNTT_getElem, ← nttEquiv_symm_apply, map_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Vector.getElem_map, nttEquiv_symm_apply, nttEquiv_symm_apply, nttInv_ntt]
  · exact hi

/-- FIPS 204 §2.5: `NTT⁻¹(ĉ ∘ NTT(𝐬))` is the product of `c` with every entry of `𝐬`. -/
theorem nttInv_scalar_ntt {l : ℕ} (c : Rq) (s : Vector Rq l) (i : ℕ) (hi : i < l) :
    (NTTInv (NTT c ∘ NTT s))[i] = c * s[i] := by
  change ((ScalarVectorNTT (Polynomial.NTT c) (s.map Polynomial.NTT)).map Tq.NTTInv)[i] = _
  rw [Vector.getElem_map, ScalarVectorNTT_getElem, Vector.getElem_map, ← ntt_mul, nttInv_ntt]
  exact hi

end Wychelean.Signatures.MLDSA
