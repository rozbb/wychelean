module

public import Wychelean.Signatures.SLHDSA.Encoding
public import Wychelean.Signatures.SLHDSA.Properties.Scheme

public section

namespace Wychelean.Signatures.SLHDSA

open Internal
open scoped Wychelean.Notations

private theorem split_append {α : Type} {r c : Nat} (xs : Vector α r) (ys : Vector α c) :
    split (xs ‖ ys) r c = (xs, ys) := by
  change split (xs ++ ys) r c = (xs, ys)
  apply Prod.ext <;> apply Vector.ext <;> intro i hi
  · simp only [split, slice, Vector.getElem_ofFn, Nat.zero_add, Vector.getElem_append_left hi]
  · simp only [split, slice, Vector.getElem_ofFn]
    rw [Vector.getElem_append_right _ (by omega)]
    simp

private theorem chunks_flatten {α : Type} {r c : Nat} (xs : Vector (Vector α c) r) :
    chunks r c xs.flatten = xs := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  have hc : 0 < c := by omega
  simp only [chunks, slice, Vector.getElem_ofFn, Vector.getElem_flatten]
  simp [Nat.mul_comm i c, Nat.mul_add_div hc, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

theorem Signature.ofBytes_toBytes {p : ParameterSet} (sig : Signature p) :
    Signature.ofBytes p sig.toBytes = sig := by
  cases sig
  simp only [Signature.ofBytes, Signature.toBytes, Vector.cast_cast, Vector.cast_rfl,
    chunks_flatten, split_append, Vector.map_map, Function.comp_def]
  simp

theorem verify_encoded_sign_correct (p : ParameterSet) {l c : Nat}
    (SK_seed SK_prf PK_seed : Block p) (M : ByteVec l) (ctx : ByteVec c)
    (addrnd : Option (Block p)) (hc : c ≤ 255) (valid : p.ValidPRFInput (2 + c + l)) :
    let keys := slh_keygen_internal p SK_seed SK_prf PK_seed
    let bytes := (slh_sign p M ctx keys.1 addrnd hc valid).toBytes
    slh_verify p M (Signature.ofBytes p bytes) ctx keys.2 hc valid.digest = true := by
  dsimp only
  rw [Signature.ofBytes_toBytes]
  exact verify_sign_correct p SK_seed SK_prf PK_seed M ctx addrnd hc valid

end Wychelean.Signatures.SLHDSA
