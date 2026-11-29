module

public import Wychelean.Signatures.MLDSA.Properties.Loops
public import Wychelean.Signatures.MLDSA.Properties.Ring

/-!
# `T_q` as a ring

The array `ŵ ∈ T_q` read as its 256 residues modulo `X - ζ^(2·BitRev₈(i)+1)` (FIPS 204 §2.5,
§7.5), and the ring structure of `T_q` transported from that product ring. Its product is
`MultiplyNTT` (Algorithm 45) and its sum is `AddNTT` (Algorithm 44).
-/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

open Utils.PolyRing

abbrev AbstractTq := Residues.Binomial Zq 1 256 (Utils.PolyRing.NTT.points ζ 8)

namespace Tq

/-- The residue `ŵ[i]` modulo `X - ζ^(2·BitRev₈(i)+1)`. -/
def component (a : Tq) (i : Fin 256) : Poly Zq 1 :=
  Poly.ofFn fun r => a[r.val + 1 * i.val]'(by omega)

instance : CoeFun Tq (fun _ => Fin 256 → Poly Zq 1) := ⟨component⟩

/-- `â ⋅ b̂` in `T_q` is `MultiplyNTT(â, b̂)`, written `â ∘ b̂` in the specification. -/
instance : Mul Tq := ⟨MultiplyNTT⟩
instance : One Tq := ⟨⟨Vector.replicate 256 1⟩⟩
instance : SMul Zq Tq := ⟨fun c a => ⟨a.coeffs.map (c * ·)⟩⟩

theorem circ_eq_mul (a b : Tq) : a ∘ b = a * b := rfl

/-- Interpret the coefficients as the ordered linear residues. -/
def toAbstract (a : Tq) : AbstractTq := Residues.ofFlat a.coeffs

def ofAbstract (a : AbstractTq) : Tq := ⟨a.flatten⟩

@[simp] theorem toAbstract_apply (a : Tq) (i : Fin 256) : toAbstract a i = a i := by
  change Residues.ofFn _ i = component a i
  rw [Residues.apply_ofFn]
  rfl

@[simp] theorem ofAbstract_toAbstract (a : Tq) : ofAbstract (toAbstract a) = a := by
  cases a
  simp [ofAbstract, toAbstract]

@[simp] theorem toAbstract_ofAbstract (a : AbstractTq) : toAbstract (ofAbstract a) = a :=
  Residues.ofFlat_flatten a

theorem toAbstract_injective : Function.Injective toAbstract :=
  Function.LeftInverse.injective ofAbstract_toAbstract

def abstractEquiv : Tq ≃ AbstractTq where
  toFun := toAbstract
  invFun := ofAbstract
  left_inv := ofAbstract_toAbstract
  right_inv := toAbstract_ofAbstract

@[simp] theorem component_getElem (a : Tq) (i : Fin 256) (j : ℕ) (hj : j < 1) :
    (a i)[j] = a[j + 1 * i.val]'(by omega) := Poly.getElem_ofFn ..

@[simp] theorem getElem_zero (j : ℕ) (hj : j < 256) : (0 : Tq)[j] = 0 :=
  Vector.getElem_replicate ..

@[simp] theorem getElem_one (j : ℕ) (hj : j < 256) : (1 : Tq)[j] = 1 :=
  Vector.getElem_replicate ..

@[simp] theorem getElem_add (a b : Tq) (j : ℕ) (hj : j < 256) :
    (a + b)[j] = a[j] + b[j] := by
  change (AddNTT a b)[j] = _
  rw [AddNTT_eq_add]
  exact Vector.getElem_zipWith ..

@[simp] theorem getElem_mul (a b : Tq) (j : ℕ) (hj : j < 256) :
    (a * b)[j] = a[j] * b[j] := by
  change (MultiplyNTT a b)[j] = _
  rw [MultiplyNTT_eq_multiply]
  exact Vector.getElem_zipWith ..

@[simp] theorem getElem_sub (a b : Tq) (j : ℕ) (hj : j < 256) :
    (a - b)[j] = a[j] - b[j] := Vector.getElem_zipWith ..

@[simp] theorem getElem_neg (a : Tq) (j : ℕ) (hj : j < 256) :
    (-a)[j] = -a[j] := Vector.getElem_map ..

@[simp] theorem getElem_smul (c : Zq) (a : Tq) (j : ℕ) (hj : j < 256) :
    (c • a)[j] = c * a[j] := Vector.getElem_map ..

@[simp] theorem toAbstract_zero : toAbstract 0 = 0 := by
  ext i j hj
  simp

@[simp] theorem toAbstract_one : toAbstract 1 = 1 := by
  ext i j hj
  interval_cases j
  simp

@[simp] theorem toAbstract_add (a b : Tq) : toAbstract (a + b) = toAbstract a + toAbstract b := by
  ext i j hj
  simp

@[simp] theorem toAbstract_sub (a b : Tq) : toAbstract (a - b) = toAbstract a - toAbstract b := by
  ext i j hj
  simp

@[simp] theorem toAbstract_neg (a : Tq) : toAbstract (-a) = -toAbstract a := by
  ext i j hj
  simp

@[simp] theorem toAbstract_smul (c : Zq) (a : Tq) : toAbstract (c • a) = c • toAbstract a := by
  ext i j hj
  simp [mul_comm]

/-- The product modulo a linear binomial is the product of the constant coefficients. -/
theorem mulMod_one (c : Zq) (f g : Poly Zq 1) (j : ℕ) (hj : j < 1) :
    (Poly.mulMod c f g)[j] = f[0] * g[0] := by
  rw [Poly.getElem_mulMod]
  interval_cases j
  simp +decide

/-- Algorithm 45 agrees with multiplication modulo each linear binomial. -/
@[simp] theorem toAbstract_mul (a b : Tq) : toAbstract (a * b) = toAbstract a * toAbstract b := by
  apply Residues.ext
  intro i
  apply Poly.ext
  intro j hj
  rw [Residues.mul_apply_binomial, mulMod_one _ _ _ _ hj]
  interval_cases j
  simp

local macro "abstract_law" : tactic =>
  `(tactic| (apply toAbstract_injective
             simp only [toAbstract_add, toAbstract_mul, toAbstract_sub,
               toAbstract_neg, toAbstract_zero, toAbstract_one]
             ring))

/-- The ring laws transported along the coefficient interpretation; all operations stay concrete. -/
instance : CommRing Tq where
  add_assoc _ _ _ := by abstract_law
  zero_add _ := by abstract_law
  add_zero _ := by abstract_law
  add_comm _ _ := by abstract_law
  neg_add_cancel _ := by abstract_law
  sub_eq_add_neg _ _ := by abstract_law
  left_distrib _ _ _ := by abstract_law
  right_distrib _ _ _ := by abstract_law
  zero_mul _ := by abstract_law
  mul_zero _ := by abstract_law
  mul_assoc _ _ _ := by abstract_law
  one_mul _ := by abstract_law
  mul_one _ := by abstract_law
  mul_comm _ _ := by abstract_law
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The concrete coefficient ring and the abstract ordered product of linear quotients. -/
def abstractRingEquiv : Tq ≃+* AbstractTq where
  __ := abstractEquiv
  map_add' := toAbstract_add
  map_mul' := toAbstract_mul

end Tq

end Wychelean.Signatures.MLDSA
