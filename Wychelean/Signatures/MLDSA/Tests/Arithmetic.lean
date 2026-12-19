module

public import Wychelean.Signatures.MLDSA
public import RunTests.Basic

/-!
# ML-DSA arithmetic and encoding checks

The zetas array of FIPS 204 Appendix B, agreement of the NTT with multiplication in `R_q`, and
round trips of the encodings.
-/

namespace Wychelean.Signatures.MLDSA.Tests

open _root_.Wychelean.Signatures.MLDSA.Polynomial (NTT)
open Tq (NTTInv)
open RunTests
open scoped Wychelean.Utils.Linear

example (a b : Tq) : a + b = AddNTT a b := rfl
example (a b : Tq) : a ∘ b = MultiplyNTT a b := rfl
example {l : ℕ} (c : Tq) (v : Vector Tq l) : c ∘ v = ScalarVectorNTT c v := rfl
example {k l : ℕ} (M : Utils.Linear.Mat Tq k l) (v : Vector Tq l) : M ∘ v = MatrixVectorNTT M v :=
  rfl

/-- FIPS 204 Appendix B: `zetas[k] = ζ^BitRev₈(k) mod q` for `k = 1, …, 255`; `zetas[0]` is
unused and printed as 0. -/
private def appendixB : Array Nat := #[
  0, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987,
  7778734, 3542485, 2682288, 2129892, 3764867, 7375178, 557458, 7159240,
  5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
  5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733,
  3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875,
  394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
  3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364,
  5483103, 3192354, 556856, 3870317, 2917338, 1853806, 3345963, 1858416,
  3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
  2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088,
  1528066, 482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034,
  4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263, 3258457,
  5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354,
  7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816, 3374250,
  1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
  348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507,
  1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269, 2772600,
  1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471,
  8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952,
  6695264, 4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040,
  4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
  3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000,
  2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156, 6161950,
  7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
  6757063, 2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006,
  6903432, 1994046, 2491325, 6987258, 507927, 7192532, 7655613, 6545891,
  5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667,
  3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144,
  3994671, 8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976,
  3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
  6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710,
  8077412, 3531229, 4405932, 4606686, 1900052, 7598542, 1054478, 7648983]

/-- `a ⋅ b` in `R_q = ℤ_q[X]/(X²⁵⁶ + 1)`, by the definition of polynomial multiplication. -/
private def schoolbook (a b : Rq) : Rq :=
  Polynomial.ofFn fun k => (List.range 256).foldl (init := 0) fun cₖ i =>
    if i ≤ k.val then cₖ + a.coeffs[i]! * b.coeffs[k.val - i]!
    else cₖ - a.coeffs[i]! * b.coeffs[k.val + 256 - i]!

private def monomial (n : ℕ) : Rq :=
  Polynomial.ofFn fun i => if i.val = n then 1 else 0

private def polynomials : List (String × Rq) :=
  [("zero", 0), ("one", monomial 0)] ++
  ([1, 127, 128, 254, 255].map fun i => (s!"X^{i}", monomial i)) ++
  [("dense ascending", Polynomial.ofFn fun i => ((i.val + 1 : ℕ) : Zq)),
   ("dense quadratic", Polynomial.ofFn fun i => ((i.val * i.val * 4099 + 7 * i.val + 3 : ℕ) : Zq)),
   ("all q-1", Polynomial.ofFn fun _ => (-1 : Zq))]

/-- A polynomial built from natural-number coefficients at most `b` is in `[0, b]`. -/
private theorem inRange_ofFn {f : Fin 256 → ℕ} {b : ℕ} (hf : ∀ i, f i ≤ b) :
    (Polynomial.ofFn fun i => (f i : ℤ)).InRange 0 b := by
  intro i hi
  have e : (Polynomial.ofFn fun i => (f i : ℤ))[i] = (f ⟨i, hi⟩ : ℤ) := Vector.getElem_ofFn ..
  have := hf ⟨i, hi⟩
  rw [e]
  omega

/-- An element of `R` with coefficients spread over `[−a, b]`, both ends included. -/
private def spread (a b : ℕ) : R :=
  Polynomial.ofFn fun i =>
    if i.val = 0 then (b : ℤ) else if i.val = 1 then -(a : ℤ)
    else (b : ℤ) - ((i.val * 2654435761 % (a + b + 1) : ℕ) : ℤ)

/-- Every value of the Appendix B table, the NTT against multiplication in `R_q`, and the
encoding round trips. -/
public def arithmeticSuite : Suite where
  name := "ML-DSA Appendix B, NTT and encodings"
  verbose := false
  tests := IO.lazyPure fun _ =>
    ((List.range 255).map fun i =>
      check s!"zetas[{i + 1}]" appendixB[i + 1]! (ζ ^ bitRev 8 (i + 1) : Zq).val) ++
    (polynomials.flatMap fun (name, f) =>
      let g : Rq := Polynomial.ofFn fun i => ((3 * i.val * i.val + 1 : ℕ) : Zq)
      [check s!"{name}: NTT⁻¹(NTT(f)) = f" true (NTTInv (NTT f) == f),
       check s!"{name}: NTT(NTT⁻¹(f̂)) = f̂" true (NTT (NTTInv ⟨f.coeffs⟩) == ⟨f.coeffs⟩),
       check s!"{name}: NTT⁻¹(NTT(f) ∘ NTT(g)) = f ⋅ g" true
         (NTTInv (NTT f ∘ NTT g) == schoolbook f g)]) ++
    [ check "BitsToInteger (IntegerToBits x 23) = x" true
        ([0, 1, 2, 8380416, 2 ^ 23 - 1].all fun x => BitsToInteger (IntegerToBits x 23) == x),
      check "IntegerToBytes 0x0102 2" #v[(2 : UInt8), 1] (IntegerToBytes 0x0102 2),
      check "SimpleBitUnpack (SimpleBitPack w 1023)" true
        (let w : R := Polynomial.ofFn fun i => ((i.val * 4 + i.val / 64 : ℕ) : ℤ)
         SimpleBitUnpack (SimpleBitPack w 1023 (inRange_ofFn (by omega))) 1023 == w),
      check "SimpleBitUnpack (SimpleBitPack w 43)" true
        (let w : R := Polynomial.ofFn fun i => ((i.val % 44 : ℕ) : ℤ)
         SimpleBitUnpack (SimpleBitPack w 43 (inRange_ofFn (by omega))) 43 == w) ] ++
    ([(2, 2), (4, 4), (2 ^ 12 - 1, 2 ^ 12), (2 ^ 17 - 1, 2 ^ 17), (2 ^ 19 - 1, 2 ^ 19)].map
      fun (a, b) => check s!"BitUnpack (BitPack w {a} {b})" true
        (BitUnpack (BitPack (spread a b) a b) a b == spread a b)) ++
    [ check "H(str, ℓ) = H(BytesToBits(str), ℓ)" (H (IntegerToBytes 0x010203 5) 40)
        (H.bits (bytesToBits (IntegerToBytes 0x010203 5)) 40) ]

end Wychelean.Signatures.MLDSA.Tests
