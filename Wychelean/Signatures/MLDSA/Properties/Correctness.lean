module

public import Wychelean.Signatures.MLDSA.Properties.Linear
public import Wychelean.Signatures.MLDSA.Properties.Norm
public import Wychelean.Signatures.MLDSA.Properties.Sign
public import Wychelean.Signatures.MLDSA.Properties.HintUnpack
public import Wychelean.Signatures.MLDSA.Properties.Challenge
public import Wychelean.Signatures.MLDSA.Properties.Sampler

/-! FIPS 204 §5–§6: verification accepts the signatures that signing returns.

The value `𝐰′_Approx` that verification computes from a signature is `𝐰 − c𝐬₂ + c𝐭₀` for the `𝐰`
of the signing attempt that produced it, and the hint recovers the high bits of `𝐰` from it. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean Wychelean.Hashes
open scoped Wychelean.Notations Wychelean.Utils.Linear
open Wychelean.Utils.Linear (Mat)
open _root_.Wychelean.Signatures.MLDSA.Polynomial (NTT)
open PolyVector (NTT)
open Tq (NTTInv)
open NTTVector (NTTInv)

theorem nttInv_getElem {n : ℕ} (v : Vector Tq n) (i : ℕ) (hi : i < n) :
    (NTTInv v)[i] = Tq.NTTInv v[i] := Vector.getElem_map ..

/-- Algorithm 8, step 9 against Algorithm 6, step 5 and Algorithm 7, steps 12 and 18–20:
`𝐀𝐳 − c(𝐭 − 𝐭₀) = 𝐰 − c𝐬₂ + c𝐭₀` for `𝐭 = 𝐀𝐬₁ + 𝐬₂`, `𝐰 = 𝐀𝐲` and `𝐳 = 𝐲 + c𝐬₁`. -/
theorem wApprox_eq {k l : ℕ} (A : Mat Tq k l) (s₁ y : Vector Rq l) (s₂ t₀ T : Vector Rq k)
    (c : Rq) (hT : T + t₀ = NTTInv (A ∘ NTT s₁) + s₂) :
    NTTInv (A ∘ NTT (y + NTTInv (NTT c ∘ NTT s₁)) - NTT c ∘ NTT T) =
      NTTInv (A ∘ NTT y) - NTTInv (NTT c ∘ NTT s₂) + NTTInv (NTT c ∘ NTT t₀) := by
  ext i hi : 1
  have hTi := congrArg (fun v : Vector Rq k => v[i]) hT
  simp only [Vector.getElem_add] at hTi
  rw [nttInv_matrix_ntt _ _ _ hi] at hTi
  have hT' : T[i] = ∑ j : Fin l, NTTInv A[i][j.val] * s₁[j.val] + s₂[i] - t₀[i] :=
    eq_sub_of_add_eq hTi
  have hsub : (A ∘ NTT (y + NTTInv (NTT c ∘ NTT s₁)) - NTT c ∘ NTT T)[i] =
      (A ∘ NTT (y + NTTInv (NTT c ∘ NTT s₁)))[i] - (NTT c ∘ NTT T)[i] := Vector.getElem_sub ..
  rw [nttInv_getElem _ _ hi, hsub, ← nttEquiv_symm_apply, map_sub, nttEquiv_symm_apply,
    nttEquiv_symm_apply, ← nttInv_getElem _ _ hi, ← nttInv_getElem (NTT c ∘ NTT T) _ hi,
    nttInv_matrix_ntt _ _ _ hi, nttInv_scalar_ntt _ _ _ hi, Vector.getElem_add,
    Vector.getElem_sub, nttInv_matrix_ntt _ _ _ hi, nttInv_scalar_ntt _ _ _ hi,
    nttInv_scalar_ntt _ _ _ hi, hT']
  simp only [Vector.getElem_add, mul_add, Finset.sum_add_distrib]
  have hsum : ∑ j : Fin l, NTTInv A[i][j.val] * (NTTInv (NTT c ∘ NTT s₁))[j.val] =
      c * ∑ j : Fin l, NTTInv A[i][j.val] * s₁[j.val] := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [nttInv_scalar_ntt _ _ _ j.isLt]; ring
  rw [hsum]
  ring

/-- Algorithm 8, step 10 against Algorithm 7, steps 13, 21–28: the hint recovers `𝐰₁` from
`𝐰 − c𝐬₂ + c𝐭₀`, when `‖c𝐭₀‖∞ ≤ γ₂`, `‖c𝐬₂‖∞ ≤ β` and `‖LowBits(𝐰 − c𝐬₂)‖∞ < γ₂ − β`. -/
theorem useHint_makeHint_vector (p : ParameterSet) {n : ℕ} (w cs₂ ct₀ : Vector Rq n) (b : ℕ)
    (hct₀ : ∀ (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 256), ‖ct₀[i][j]‖∞ ≤ γ₂ p)
    (hcs₂ : ∀ (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 256), ‖cs₂[i][j]‖∞ ≤ b)
    (hr₀ : ∀ (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 256),
      ‖LowBits p (w - cs₂)[i][j]‖∞ + b < γ₂ p) :
    PolyVector.UseHint p (PolyVector.MakeHint p (-ct₀) (w - cs₂ + ct₀)) (w - cs₂ + ct₀) =
      PolyVector.HighBits p w := by
  ext i hi : 1
  ext j hj : 1
  simp only [PolyVector.UseHint, PolyVector.MakeHint, PolyVector.HighBits, Polynomial.UseHint,
    Polynomial.MakeHint, Polynomial.HighBits, Vector.getElem_zipWith, Vector.getElem_map,
    Vector.getElem_add, Vector.getElem_sub, Vector.getElem_neg]
  have h1 := hct₀ i hi j hj
  have h2 := hcs₂ i hi j hj
  have h3 := hr₀ i hi j hj
  simp only [Vector.getElem_sub, Polynomial.getElem_sub] at h3
  rw [Polynomial.getElem_zipWith _ _ _ _ hj, Polynomial.getElem_zipWith _ _ _ _ hj,
    Polynomial.getElem_map _ _ _ hj]
  simp only [Polynomial.getElem_add, Polynomial.getElem_sub, Polynomial.getElem_neg]
  rw [useHint_makeHint p _ _ (by rw [norm_neg]; exact h1)]
  have e1 : w[i][j] - cs₂[i][j] + ct₀[i][j] + -ct₀[i][j] = w[i][j] - cs₂[i][j] := by ring
  have e2 : w[i][j] = w[i][j] - cs₂[i][j] + cs₂[i][j] := by ring
  rw [e1]
  conv_rhs => rw [e2]
  exact (highBits_add p _ _ b h2 h3).symm

/-! ### Key generation -/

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

/-- `𝐭₁ ⋅ 2^d + 𝐭₀ = 𝐭` in `R_q`. -/
theorem power2Round_cast {n : ℕ} (t : Vector Rq n) :
    ((((PolyVector.Power2Round t).1 * (2 ^ d : ℤ) : Vector R n)) : Vector Rq n) +
      ((PolyVector.Power2Round t).2 : Vector Rq n) = t := by
  ext i hi : 1
  ext j hj : 1
  rw [Vector.getElem_add, Polynomial.getElem_add, cast_getElem _ _ hi _ hj,
    cast_getElem _ _ hi _ hj, (power2Round_getElem t i hi j hj).2]
  have hm : ((PolyVector.Power2Round t).1 * (2 ^ d : ℤ) : Vector R n)[i][j] =
      (Power2Round t[i][j]).1 * 2 ^ d := by
    rw [← (power2Round_getElem t i hi j hj).1]
    change (((PolyVector.Power2Round t).1.map fun w : R => w.map (· * (2 ^ d : ℤ)))[i])[j] = _
    rw [Vector.getElem_map, Polynomial.getElem_map _ _ _ hj]
  rw [hm, ← Int.cast_add, ← power2Round_eq, Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### Correctness -/

/-- FIPS 204 §6: `Verify_internal` accepts what `Sign_internal` returns, for every key built as in
`KeyGen_internal` from a seed `ρ`, a seed `K` and secret vectors with coefficients in `[−η, η]`.

The rejection loop of Algorithm 7 is unbounded, so the statement is about the signing runs in
which some attempt is accepted. -/
theorem Internal.verify_sign (p : ParameterSet) (ρ K : Seed) (s₁ : Vector R (ℓ p))
    (s₂ : Vector R (k p)) {n : ℕ} (M' : Vector Bit n) (rnd : Seed)
    (hs₁ : InRange s₁ (-(η p : ℤ)) (η p)) (hs₂ : InRange s₂ (-(η p : ℤ)) (η p)) :
    let t := NTTInv (ExpandA p ρ ∘ NTT (s₁ : Vector Rq (ℓ p))) + (s₂ : Vector Rq (k p))
    let t₁ := (PolyVector.Power2Round t).1
    let t₀ := (PolyVector.Power2Round t).2
    let pk := pkEncode p ρ t₁
    let sk := skEncode p ρ K (H pk 64) s₁ s₂ t₀
    let μ := H.bits (bytesToBits (H pk 64) ‖ M') 64
    let step := Sign.step p (ExpandA p ρ) (NTT (s₁ : Vector Rq (ℓ p)))
      (NTT (s₂ : Vector Rq (k p))) (NTT (t₀ : Vector Rq (k p))) μ (H (K ‖ rnd ‖ μ) 64)
    let init : Sign.State p := (0, none, Vector.replicate _ 0)
    (∃ a, (step^[a] init).2.1 ≠ none) →
    Internal.Verify p pk M' (Internal.Sign p sk M' rnd) = true := by
  intro t t₁ t₀ pk sk μ step init hex
  classical
  have hlt : ∀ m < Nat.find hex, (step^[m] init).2.1 = none :=
    fun m hm => not_not.mp (Nat.find_min hex hm)
  obtain ⟨⟨z, h⟩, ha⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec hex)
  generalize Nat.find hex = a at hlt ha
  have hβ (i : ℕ) (hi : i < k p) (j : ℕ) (hj : j < 256) :
      ‖(NTTInv (NTT (SampleInBall p (step^[a] init).2.2 : Rq) ∘
        NTT (s₂ : Vector Rq (k p))))[i][j]‖∞ ≤ β p :=
    norm_challenge_mul_le p _ s₂ hs₂ i hi j hj
  have hsk : skDecode p sk = (ρ, K, H pk 64, s₁, s₂, t₀) :=
    skDecode_skEncode p ρ K _ s₁ s₂ t₀ hs₁ hs₂ (power2Round_snd_inRange t)
  rw [Internal.Sign_eq p sk M' rnd a ρ K (H pk 64) s₁ s₂ t₀ hsk hlt z h ha]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    cases a with
    | zero => simp [init] at ha
    | succ b => exact ⟨b, rfl⟩
  rw [Function.iterate_succ_apply'] at ha hβ ⊢
  obtain ⟨hc, hz, hh, hzn, hr₀, hct₀, hones⟩ := Sign.step_some p _ _ _ _ _ _ _ z h ha
  have hc' : (step (step^[b] init)).2.2 = _ := hc
  rw [hc'] at hβ ⊢
  clear hc hc' ha hlt
  generalize (ExpandMask p (H (K ‖ rnd ‖ μ) 64) (step^[b] init).1 : Vector Rq (ℓ p)) = y at *
  generalize hcdef : (SampleInBall p (H (μ ‖ w1Encode p (PolyVector.HighBits p
    (NTTInv (ExpandA p ρ ∘ NTT y)))) («λ» p / 4)) : Rq) = c at *
  have hhint := HintBitUnpack_HintBitPack p h hones
  subst hz hh
  unfold Internal.Verify
  rw [pkDecode_pkEncode p ρ t₁ (power2Round_fst_inRange t),
    sigDecode_sigEncode p _ _ _ (inRange_modPM p _ (lt_of_lt_of_le hzn (Nat.sub_le _ _))), hhint]
  dsimp only
  rw [cast_modPM, norm_modPM, hcdef]
  have hT : ((t₁ * (2 ^ d : ℤ) : Vector R (k p)) : Vector Rq (k p)) + (t₀ : Vector Rq (k p)) =
      NTTInv (ExpandA p ρ ∘ NTT (s₁ : Vector Rq (ℓ p))) + (s₂ : Vector Rq (k p)) :=
    power2Round_cast t
  have h1 (i : ℕ) (hi : i < k p) (j : ℕ) (hj : j < 256) :
      ‖(NTTInv (NTT c ∘ NTT (t₀ : Vector Rq (k p))))[i][j]‖∞ ≤ γ₂ p :=
    le_of_lt (lt_of_le_of_lt (norm_coeff_le _ i hi j hj) hct₀)
  have h3 (i : ℕ) (hi : i < k p) (j : ℕ) (hj : j < 256) :
      ‖LowBits p (NTTInv (ExpandA p ρ ∘ NTT y) -
        NTTInv (NTT c ∘ NTT (s₂ : Vector Rq (k p))))[i][j]‖∞ + β p < γ₂ p := by
    have hle := norm_coeff_le (PolyVector.LowBits p (NTTInv (ExpandA p ρ ∘ NTT y) -
      NTTInv (NTT c ∘ NTT (s₂ : Vector Rq (k p))))) i hi j hj
    have he : (PolyVector.LowBits p (NTTInv (ExpandA p ρ ∘ NTT y) -
        NTTInv (NTT c ∘ NTT (s₂ : Vector Rq (k p)))))[i][j] =
        LowBits p (NTTInv (ExpandA p ρ ∘ NTT y) -
          NTTInv (NTT c ∘ NTT (s₂ : Vector Rq (k p))))[i][j] := by
      simp only [PolyVector.LowBits, Polynomial.LowBits, Vector.getElem_map]
      rw [Polynomial.getElem_map _ _ _ hj]
    rw [he] at hle
    omega
  rw [wApprox_eq _ _ y _ _ _ c hT, useHint_makeHint_vector p _ _ _ (β p) h1 hβ h3]
  simp [hzn, μ]

/-- An attempt of Algorithm 7 is accepted when signing `M'` with randomness `rnd` under the key
pair of Algorithm 6 for the seed `ξ`. -/
def Internal.Accepts (p : ParameterSet) (ξ : Seed) {n : ℕ} (M' : Vector Bit n) (rnd : Seed) :
    Prop :=
  let seed := H (ξ ‖ IntegerToBytes (k p) 1 ‖ IntegerToBytes (ℓ p) 1) 128
  let ρ : Seed := slice seed 0 32
  let K : Seed := slice seed 96 32
  let s := ExpandS p (slice seed 32 64)
  let t := NTTInv (ExpandA p ρ ∘ NTT (s.1 : Vector Rq (ℓ p))) + (s.2 : Vector Rq (k p))
  let t₀ := (PolyVector.Power2Round t).2
  let μ := H.bits (bytesToBits (H (Internal.KeyGen p ξ).1 64) ‖ M') 64
  let step := Sign.step p (ExpandA p ρ) (NTT (s.1 : Vector Rq (ℓ p)))
    (NTT (s.2 : Vector Rq (k p))) (NTT (t₀ : Vector Rq (k p))) μ (H (K ‖ rnd ‖ μ) 64)
  let init : Sign.State p := (0, none, Vector.replicate _ 0)
  ∃ a, (step^[a] init).2.1 ≠ none

/-- The loop of Algorithm 31 exits on each of the `ℓ + k` seeds that Algorithm 33 derives in
Algorithm 6 for the seed `ξ`. -/
def Internal.SamplesSecret (p : ParameterSet) (ξ : Seed) : Prop :=
  let seed := H (ξ ‖ IntegerToBytes (k p) 1 ‖ IntegerToBytes (ℓ p) 1) 128
  ∀ r < ℓ p + k p, RejBoundedPoly.Terminates p ((slice seed 32 64 : ByteVec 64) ‖ IntegerToBytes r 2)

/-- FIPS 204 §6: `Verify_internal` accepts what `Sign_internal` returns under the key pair of
`KeyGen_internal`.

The two hypotheses say that the rejection loops exit: the sampler of the secret (Algorithm 31)
on the seeds of key generation, and the signing loop (Algorithm 7). -/
theorem Internal.verify_sign_keyGen (p : ParameterSet) (ξ : Seed) {n : ℕ} (M' : Vector Bit n)
    (rnd : Seed) (hs : Internal.SamplesSecret p ξ) (ha : Internal.Accepts p ξ M' rnd) :
    Internal.Verify p (Internal.KeyGen p ξ).1 M' (Internal.Sign p (Internal.KeyGen p ξ).2 M' rnd) =
      true := by
  obtain ⟨hs₁, hs₂⟩ := ExpandS_range p _ hs
  exact Internal.verify_sign p _ _ _ _ M' rnd hs₁ hs₂ ha

/-- FIPS 204 §5: `ML-DSA.Verify` accepts what `ML-DSA.Sign` returns under the key pair of
`ML-DSA.KeyGen`, for a context string of at most 255 bytes. -/
theorem verify_sign (p : ParameterSet) (ξ : Seed) {n : ℕ} (M : Vector Bit n) {c : ℕ}
    (ctx : ByteVec c) (hc : c ≤ 255) (rnd : Seed) (hs : Internal.SamplesSecret p ξ)
    (ha : Internal.Accepts p ξ
      (bytesToBits (IntegerToBytes 0 1 ‖ IntegerToBytes c 1 ‖ ctx) ‖ M) rnd) :
    (Sign p (KeyGen p ξ).2 M ctx rnd).bind (fun σ => Verify p (KeyGen p ξ).1 M σ ctx) =
      some true := by
  have h := Internal.verify_sign_keyGen p ξ _ rnd hs ha
  have hc' : ¬ c > 255 := Nat.not_lt.mpr hc
  simp only [Sign, Verify, hc', ite_false, Option.bind_some]
  exact congrArg some h

end Wychelean.Signatures.MLDSA
