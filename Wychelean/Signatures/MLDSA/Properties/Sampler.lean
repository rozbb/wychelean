module

public import Wychelean.Signatures.MLDSA.Properties.Challenge
public import Mathlib.Logic.Function.Iterate
import Init.Internal.Order.While

/-! FIPS 204 §7.3: the secret vectors of Algorithm 33 have coefficients in `[−η, η]`.

Algorithm 31 is a rejection loop. A loop that never exits has no specified value, so the range is
proved for the seeds on which the loop exits. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean Wychelean.Hashes
open scoped Wychelean.Notations

/-- A `while` loop whose body is `step` while `c` holds returns the `n`-th iterate once `c` fails
after `n` iterations. -/
theorem loop_eq_iterate {β : Type} (f : Unit → β → Id (ForInStep β)) (c : β → Prop)
    (step : β → β) (hy : ∀ b, c b → f () b = ForInStep.yield (step b))
    (hd : ∀ b, ¬ c b → f () b = ForInStep.done b) (n : ℕ) (b : β)
    (hlt : ∀ m < n, c (step^[m] b)) (hn : ¬ c (step^[n] b)) :
    forIn (m := Id) Lean.Loop.mk b f = step^[n] b := by
  induction n generalizing b with
  | zero =>
    change Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail, hd b hn]
    rfl
  | succ n ih =>
    change Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail, hy b (hlt 0 (Nat.succ_pos n))]
    exact ih (step b) (fun m hm => by simpa using hlt (m + 1) (Nat.succ_lt_succ hm))
      (by simpa using hn)

/-! ### Algorithm 15 -/

/-- Algorithm 15 returns a coefficient in `[−η, η]`. -/
theorem CoeffFromHalfByte_range (p : ParameterSet) (b : ℕ) (z : ℤ)
    (h : CoeffFromHalfByte p b = some z) : -(η p : ℤ) ≤ z ∧ z ≤ η p := by
  unfold CoeffFromHalfByte at h
  split_ifs at h with h2 h4
  · obtain rfl := Option.some.inj h
    rw [h2.1]
    omega
  · obtain rfl := Option.some.inj h
    rw [h4.1]
    omega

/-! ### Algorithm 31 -/

/-- The state of the loop of Algorithm 31: the coefficients `a`, the index `j` and the XOF
context. -/
abbrev RejBoundedPoly.State :=
  Vector ℤ 256 × ℕ × SHA3.Incremental.sponge.squeezingState (SHA3.Internal.b - 512)

/-- One iteration of the loop of Algorithm 31, steps 5–15. -/
def RejBoundedPoly.step (p : ParameterSet) (s : RejBoundedPoly.State) : RejBoundedPoly.State :=
  if h : s.2.1 < 256 then
    match CoeffFromHalfByte p ((H.Squeeze s.2.2 1).2[0].toNat % 16) with
    | some z₀ =>
      match CoeffFromHalfByte p ((H.Squeeze s.2.2 1).2[0].toNat / 16) with
      | some z₁ =>
        if h1 : s.2.1 + 1 < 256 then
          ((s.1.set s.2.1 z₀).set (s.2.1 + 1) z₁, s.2.1 + 1 + 1, (H.Squeeze s.2.2 1).1)
        else (s.1.set s.2.1 z₀, s.2.1 + 1, (H.Squeeze s.2.2 1).1)
      | none => (s.1.set s.2.1 z₀, s.2.1 + 1, (H.Squeeze s.2.2 1).1)
    | none =>
      match CoeffFromHalfByte p ((H.Squeeze s.2.2 1).2[0].toNat / 16) with
      | some z₁ => (s.1.set s.2.1 z₁, s.2.1 + 1, (H.Squeeze s.2.2 1).1)
      | none => (s.1, s.2.1, (H.Squeeze s.2.2 1).1)
  else s

/-- The state of Algorithm 31 before its loop. -/
def RejBoundedPoly.init (ρ : ByteVec 66) : RejBoundedPoly.State :=
  (Vector.replicate 256 0, 0, H.Finalize (H.Absorb H.Init ρ))

/-- The loop of Algorithm 31 exits on the seed `ρ`: some iteration fills the last coefficient. -/
def RejBoundedPoly.Terminates (p : ParameterSet) (ρ : ByteVec 66) : Prop :=
  ∃ n, 256 ≤ ((RejBoundedPoly.step p)^[n] (RejBoundedPoly.init ρ)).2.1

/-- Algorithm 31 with its loop as iteration of `RejBoundedPoly.step`. -/
theorem RejBoundedPoly_eq (p : ParameterSet) (ρ : ByteVec 66) (n : ℕ)
    (hlt : ∀ m < n, ((RejBoundedPoly.step p)^[m] (RejBoundedPoly.init ρ)).2.1 < 256)
    (hn : ¬ ((RejBoundedPoly.step p)^[n] (RejBoundedPoly.init ρ)).2.1 < 256) :
    RejBoundedPoly p ρ = ⟨((RejBoundedPoly.step p)^[n] (RejBoundedPoly.init ρ)).1⟩ := by
  unfold RejBoundedPoly
  simp only [Id.run, bind, pure]
  congr 2
  refine loop_eq_iterate _ (fun s => s.2.1 < 256) (RejBoundedPoly.step p) (fun s hs => ?_)
    (fun s hs => ?_) n _ hlt hn
  · simp only [RejBoundedPoly.step, hs, dite_true]
    generalize CoeffFromHalfByte p ((H.Squeeze s.2.2 1).2[0].toNat % 16) = o₀
    generalize CoeffFromHalfByte p ((H.Squeeze s.2.2 1).2[0].toNat / 16) = o₁
    cases o₀ <;> cases o₁ <;> try rfl
    by_cases h1 : s.2.1 + 1 < 256 <;> simp only [h1, dite_true, dite_false]
  · simp only [hs, dite_false]

/-- Every coefficient lies in `[−η, η]`. -/
def CoeffsInRange (p : ParameterSet) (a : Vector ℤ 256) : Prop :=
  ∀ (i : ℕ) (hi : i < 256), -(η p : ℤ) ≤ a[i] ∧ a[i] ≤ η p

theorem CoeffsInRange.set {p : ParameterSet} {a : Vector ℤ 256} (ha : CoeffsInRange p a)
    (j : ℕ) (hj : j < 256) (z : ℤ) (hz : -(η p : ℤ) ≤ z ∧ z ≤ η p) :
    CoeffsInRange p (a.set j z) := by
  intro i hi
  rw [Vector.getElem_set]
  split
  · exact hz
  · exact ha i hi

theorem RejBoundedPoly.step_range (p : ParameterSet) (s : RejBoundedPoly.State)
    (hs : CoeffsInRange p s.1) : CoeffsInRange p (RejBoundedPoly.step p s).1 := by
  unfold RejBoundedPoly.step
  split
  · split <;> split
    · split
      · rename_i h0 _ _ hz₀ _ _ hz₁ h1
        exact (hs.set _ h0 _ (CoeffFromHalfByte_range p _ _ hz₀)).set _ h1 _
          (CoeffFromHalfByte_range p _ _ hz₁)
      · rename_i h0 _ _ hz₀ _ _ _ _
        exact hs.set _ h0 _ (CoeffFromHalfByte_range p _ _ hz₀)
    · rename_i h0 _ _ hz₀ _ _
      exact hs.set _ h0 _ (CoeffFromHalfByte_range p _ _ hz₀)
    · rename_i h0 _ _ _ _ hz₁
      exact hs.set _ h0 _ (CoeffFromHalfByte_range p _ _ hz₁)
    · exact hs
  · exact hs

/-- Algorithm 31 returns coefficients in `[−η, η]` on the seeds on which its loop exits. -/
theorem RejBoundedPoly_range (p : ParameterSet) (ρ : ByteVec 66)
    (h : RejBoundedPoly.Terminates p ρ) : CoeffsInRange p (RejBoundedPoly p ρ).coeffs := by
  classical
  have hmin : ∀ m < Nat.find h,
      ((RejBoundedPoly.step p)^[m] (RejBoundedPoly.init ρ)).2.1 < 256 :=
    fun m hm => Nat.lt_of_not_le (Nat.find_min h hm)
  rw [RejBoundedPoly_eq p ρ (Nat.find h) hmin (Nat.not_lt.2 (Nat.find_spec h))]
  generalize Nat.find h = n
  induction n with
  | zero =>
    intro i hi
    simp [RejBoundedPoly.init]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact RejBoundedPoly.step_range p _ ih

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

/-- Algorithm 33 returns vectors with coefficients in `[−η, η]` when the loop of Algorithm 31
exits on each of its `ℓ + k` seeds. -/
theorem ExpandS_range (p : ParameterSet) (ρ : ByteVec 64)
    (h : ∀ r < ℓ p + k p, RejBoundedPoly.Terminates p (ρ ‖ IntegerToBytes r 2)) :
    InRange (ExpandS p ρ).1 (-(η p : ℤ)) (η p) ∧ InRange (ExpandS p ρ).2 (-(η p : ℤ)) (η p) := by
  unfold ExpandS
  simp only [Id.run, bind, pure, Std.Legacy.Range.forIn'_eq_forIn'_range']
  refine ⟨?_, ?_⟩
  · refine forIn'_list_invariant (β := Vector R (ℓ p)) (fun _ v => InRange v (-(η p : ℤ)) (η p))
      _ _ _ 0 (InRange.zero p _) (fun a ha v m hv => ⟨_, rfl, ?_⟩)
    have hmem := List.mem_range'_1.1 ha
    simp only [Std.Legacy.Range.size] at hmem
    exact hv.set _ (by omega) _ (RejBoundedPoly_range p _ (h a (by omega)))
  · refine forIn'_list_invariant (β := Vector R (k p)) (fun _ v => InRange v (-(η p : ℤ)) (η p))
      _ _ _ 0 (InRange.zero p _) (fun a ha v m hv => ⟨_, rfl, ?_⟩)
    have hmem := List.mem_range'_1.1 ha
    simp only [Std.Legacy.Range.size] at hmem
    exact hv.set _ (by omega) _ (RejBoundedPoly_range p _ (h (a + ℓ p) (by omega)))

end Wychelean.Signatures.MLDSA
