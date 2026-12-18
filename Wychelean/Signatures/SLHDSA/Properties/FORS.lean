module

public import Wychelean.Signatures.SLHDSA.FORS
public import Wychelean.Signatures.SLHDSA.Properties.Merkle

public section

namespace Wychelean.Signatures.SLHDSA

theorem fors_correct (p : ParameterSet) (md : ByteVec (mdLen p)) (SK_seed PK_seed : Block p)
    (idx_tree : UInt64) (idx_leaf : UInt32) :
    fors_pkFromSig p (fors_sign p md SK_seed PK_seed idx_tree idx_leaf) md PK_seed idx_tree idx_leaf =
      forsCompress p PK_seed idx_tree idx_leaf
        (Vector.ofFn fun i => fors_node p SK_seed i.val (a p) PK_seed idx_tree idx_leaf) := by
  simp only [fors_pkFromSig, fors_sign, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, fill_eq_ofFn]
  apply congrArg (forsCompress p PK_seed idx_tree idx_leaf)
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  let leaf := fun j => forsLeaf p PK_seed idx_tree idx_leaf j (fors_skGen p SK_seed PK_seed idx_tree idx_leaf j.toUInt32)
  have eq := Merkle.recover_auth leaf (forsJoin p PK_seed idx_tree idx_leaf) (forsIndices p md)[i] (a p)
  have idx : (forsIndices p md)[i] / 2 ^ a p = i := by
    simp only [forsIndices, Vector.getElem_ofFn, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    rw [Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]
  rw [idx] at eq
  exact eq

end Wychelean.Signatures.SLHDSA
