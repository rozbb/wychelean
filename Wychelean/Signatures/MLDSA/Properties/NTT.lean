module

public import Wychelean.Signatures.MLDSA.Properties.NTTEquivalence

/-! FIPS 204 §2.5, §7.5: the NTT is a ring isomorphism `R_q ≃ T_q` that evaluates at the roots
`ζ^(2·BitRev₈(i) + 1)` of `X^256 + 1`. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Utils.PolyRing
open _root_.Wychelean.Signatures.MLDSA.Polynomial (NTT)
open Tq (NTTInv)

-- The FIPS loops are related to the folds by `Properties/Loops.lean`, never by unfolding.
attribute [local irreducible] Polynomial.NTT Tq.NTTInv MultiplyNTT AddNTT

/-- Algorithm 41 computes the ordered residues modulo `X - ζ^(2·BitRev₈(i) + 1)`. -/
theorem ntt_eq_nttSpec (f : Rq) : Tq.toAbstract (NTT f) =
    Utils.PolyRing.NTT.nttSpec ζRoot f.toPolyMod (by decide) :=
  (toAbstract_ntt f).trans (Utils.PolyRing.NTT.ntt_eq_nttSpec 8 ζRoot f.toPolyMod (by decide))

/-- FIPS 204 §2.5: multiplication in `T_q` (Algorithm 45) implements multiplication in `R_q`,
`a ⋅ b = NTT⁻¹(NTT(a) ∘ NTT(b))`. -/
theorem nttInv_mul (f g : Rq) : NTTInv (NTT f ∘ NTT g) = f * g := by
  rw [Tq.circ_eq_mul, ← nttEquiv_apply f, ← nttEquiv_apply g, ← map_mul, nttEquiv_apply,
    nttInv_ntt]

/-- FIPS 204 §2.5: `ŵ[i] = w(ζ^(2·BitRev₈(i) + 1))`, as a sum over the coefficients of `w`. -/
theorem ntt_eq_iff (f : Rq) (a : Tq) :
    NTT f = a ↔ ∀ i : Fin 256,
      a[i.val] = ∑ t : Fin 256, f[t.val] * (ζ ^ (2 * bitRev 8 i + 1)) ^ t.val := by
  have h : NTT f = a ↔ Tq.toAbstract (NTT f) = Tq.toAbstract a :=
    Tq.toAbstract_injective.eq_iff.symm
  rw [toAbstract_ntt] at h
  refine h.trans ?_
  have hc := Utils.PolyRing.NTT.ntt_eq_iff' (n := 256) (levels := 8) ζRoot (d := 1)
    rfl f.toPolyMod (by decide) (Tq.toAbstract a)
  have e (i : Fin 256) : Residues.residue a.toAbstract i = a i := Tq.toAbstract_apply a i
  simp only [e, Polynomial.getElem_toPolyMod, Utils.PolyRing.NTT.point, ζRoot_val] at hc
  refine hc.trans ⟨fun h i => ?_, fun h i x hx => ?_⟩
  · simpa using h i 0 (by omega)
  · obtain rfl : x = 0 := by omega
    simpa using h i

theorem nttInv_eq_iff (a : Tq) (f : Rq) : NTTInv a = f ↔ NTT f = a := by
  constructor
  · intro h; rw [← h, ntt_nttInv]
  · intro h; rw [← h, nttInv_ntt]

@[simp] theorem ntt_add (f g : Rq) : NTT (f + g) = NTT f + NTT g := by
  have h := map_add nttEquiv f g
  rw [nttEquiv_apply, nttEquiv_apply, nttEquiv_apply] at h
  exact h
@[simp] theorem ntt_sub (f g : Rq) : NTT (f - g) = NTT f - NTT g := by
  have h := map_sub nttEquiv f g
  rw [nttEquiv_apply, nttEquiv_apply, nttEquiv_apply] at h
  exact h
@[simp] theorem ntt_neg (f : Rq) : NTT (-f) = -NTT f := by
  have h := map_neg nttEquiv f
  rw [nttEquiv_apply, nttEquiv_apply] at h
  exact h
@[simp] theorem ntt_zero : NTT 0 = 0 := by
  have h := map_zero nttEquiv
  rw [nttEquiv_apply] at h
  exact h
@[simp] theorem ntt_one : NTT 1 = 1 := by
  have h := map_one nttEquiv
  rw [nttEquiv_apply] at h
  exact h
@[simp] theorem ntt_mul (f g : Rq) : NTT (f * g) = NTT f * NTT g := by
  have h := map_mul nttEquiv f g
  rw [nttEquiv_apply, nttEquiv_apply, nttEquiv_apply] at h
  exact h

theorem ntt_smul (c : Zq) (f : Rq) : NTT (c • f) = c • NTT f := by
  apply Tq.toAbstract_injective
  simp only [toAbstract_ntt, Tq.toAbstract_smul, abstractNTT, Polynomial.toPolyMod_smul,
    Utils.PolyRing.NTT.ntt_eq_nttSpec, Utils.PolyRing.NTT.nttSpec]
  exact Residues.split_smul ..

end Wychelean.Signatures.MLDSA
