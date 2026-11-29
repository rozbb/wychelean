module

public import Wychelean.Signatures.MLDSA.Scheme
public import Mathlib.Logic.Function.Iterate
import Init.Internal.Order.While

/-! FIPS 204 §6.2: the rejection sampling loop of Algorithm 7 returns the first accepted
attempt. A loop that never accepts has no specified value, so every statement here is about a
signing run in which some attempt is accepted. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Wychelean Wychelean.Hashes
open scoped Wychelean.Notations Wychelean.Utils.Linear
open Wychelean.Utils.Linear (Mat)
open _root_.Wychelean.Signatures.MLDSA.Polynomial (NTT)
open PolyVector (NTT numberOfOnes)
open Tq (NTTInv)
open NTTVector (NTTInv)

/-- A `while c s do s := step s` loop that leaves `c` after `n` iterations returns the `n`-th
iterate. -/
theorem while_eq_iterate {β : Type} (c : β → Prop) [DecidablePred c] (step : β → β) (n : ℕ)
    (b : β) (hlt : ∀ m < n, c (step^[m] b)) (hn : ¬ c (step^[n] b)) :
    (forIn (m := Id) Lean.Loop.mk b fun _ s =>
      if c s then pure (ForInStep.yield (step s)) else pure (ForInStep.done s)) = step^[n] b := by
  induction n generalizing b with
  | zero =>
    change Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [Function.iterate_zero, id_eq] at hn
    simp only [hn, ite_false, pure_bind]
    rfl
  | succ n ih =>
    change Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have h0 : c b := hlt 0 (Nat.succ_pos n)
    simp only [h0, ite_true, pure_bind, Function.iterate_succ, Function.comp_apply]
    exact ih (step b) (fun m hm => by simpa using hlt (m + 1) (Nat.succ_lt_succ hm))
      (by simpa using hn)

/-- The state of the loop of Algorithm 7: `κ`, `(𝐳, 𝐡)` and `c̃`. -/
abbrev Sign.State (p : ParameterSet) :=
  ℕ × Option (Vector Rq (ℓ p) × Vector R₂ (k p)) × ByteVec («λ» p / 4)

/-- One signing attempt: Algorithm 7, steps 11–31. -/
def Sign.step (p : ParameterSet) («Â» : Mat Tq (k p) (ℓ p)) («ŝ₁» : Vector Tq (ℓ p))
    («ŝ₂» «t̂₀» : Vector Tq (k p)) (μ ρ'' : ByteVec 64) (s : Sign.State p) : Sign.State p :=
  let κ := s.1
  let y : Vector Rq (ℓ p) := ExpandMask p ρ'' κ
  let w := NTTInv («Â» ∘ NTT y)
  let w₁ := PolyVector.HighBits p w
  let «c̃» := H (μ ‖ w1Encode p w₁) («λ» p / 4)
  let c : Rq := SampleInBall p «c̃»
  let «ĉ» := NTT c
  let cs₁ := NTTInv («ĉ» ∘ «ŝ₁»)
  let cs₂ := NTTInv («ĉ» ∘ «ŝ₂»)
  let z := y + cs₁
  let r₀ := PolyVector.LowBits p (w - cs₂)
  let ct₀ := NTTInv («ĉ» ∘ «t̂₀»)
  let h := PolyVector.MakeHint p (-ct₀) (w - cs₂ + ct₀)
  if ‖z‖∞ ≥ γ₁ p - β p ∨ ‖r₀‖∞ ≥ γ₂ p - β p then (κ + ℓ p, none, «c̃»)
  else if ‖ct₀‖∞ ≥ γ₂ p ∨ numberOfOnes h > ω p then (κ + ℓ p, none, «c̃»)
  else (κ + ℓ p, some (z, h), «c̃»)

/-- Algorithm 7 with its loop as iteration of `Sign.step`. -/
theorem Internal.Sign_eq (p : ParameterSet) (sk : ByteVec (skLen p)) {n : ℕ}
    (M' : Vector Bit n) (rnd : Seed) (a : ℕ)
    (ρ K : Seed) (tr : ByteVec 64) (s₁ : Vector R (ℓ p)) (s₂ t₀ : Vector R (k p))
    (hsk : skDecode p sk = (ρ, K, tr, s₁, s₂, t₀)) :
    let μ := H.bits (bytesToBits tr ‖ M') 64
    let step := Sign.step p (ExpandA p ρ) (NTT (s₁ : Vector Rq (ℓ p)))
      (NTT (s₂ : Vector Rq (k p))) (NTT (t₀ : Vector Rq (k p))) μ (H (K ‖ rnd ‖ μ) 64)
    let init : Sign.State p := (0, none, Vector.replicate _ 0)
    (∀ m < a, (step^[m] init).2.1 = none) → ∀ z h, (step^[a] init).2.1 = some (z, h) →
    Internal.Sign p sk M' rnd = sigEncode p (step^[a] init).2.2 (z mod± q) h := by
  intro μ step init hlt z h ha
  unfold Internal.Sign
  rw [hsk]
  dsimp only
  rw [show (forIn (m := Id) Lean.Loop.mk _ _) = step^[a] init from ?_]
  · change (match (step^[a] init).2.1 with
      | some (z, h) => sigEncode p (step^[a] init).2.2 (z mod± q) h
      | none => Vector.replicate _ 0) = _
    rw [ha]
  · refine Eq.trans ?_ (while_eq_iterate (fun s : Sign.State p => s.2.1 = none) step a init hlt
      (by simp [ha]))
    congr 1
    funext x s
    simp only [step, Sign.step]
    split_ifs <;> rfl

/-- An accepted attempt passed every check of Algorithm 7, steps 23 and 28. -/
theorem Sign.step_some (p : ParameterSet) («Â» : Mat Tq (k p) (ℓ p)) («ŝ₁» : Vector Tq (ℓ p))
    («ŝ₂» «t̂₀» : Vector Tq (k p)) (μ ρ'' : ByteVec 64) (s : Sign.State p)
    (z : Vector Rq (ℓ p)) (h : Vector R₂ (k p))
    (hs : (Sign.step p «Â» «ŝ₁» «ŝ₂» «t̂₀» μ ρ'' s).2.1 = some (z, h)) :
    let y : Vector Rq (ℓ p) := ExpandMask p ρ'' s.1
    let w := NTTInv («Â» ∘ NTT y)
    let «c̃» := H (μ ‖ w1Encode p (PolyVector.HighBits p w)) («λ» p / 4)
    let «ĉ» := NTT (SampleInBall p «c̃» : Rq)
    let cs₂ := NTTInv («ĉ» ∘ «ŝ₂»)
    let ct₀ := NTTInv («ĉ» ∘ «t̂₀»)
    (Sign.step p «Â» «ŝ₁» «ŝ₂» «t̂₀» μ ρ'' s).2.2 = «c̃» ∧ z = y + NTTInv («ĉ» ∘ «ŝ₁») ∧
      h = PolyVector.MakeHint p (-ct₀) (w - cs₂ + ct₀) ∧ ‖z‖∞ < γ₁ p - β p ∧
      ‖PolyVector.LowBits p (w - cs₂)‖∞ < γ₂ p - β p ∧ ‖ct₀‖∞ < γ₂ p ∧ numberOfOnes h ≤ ω p := by
  intro y w «c̃» «ĉ» cs₂ ct₀
  unfold Sign.step at hs ⊢
  dsimp only at hs ⊢
  split_ifs at hs ⊢ with h1 h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  push Not at h1 h2
  exact ⟨rfl, rfl, rfl, h1.1, h1.2, h2.1, h2.2⟩

end Wychelean.Signatures.MLDSA
