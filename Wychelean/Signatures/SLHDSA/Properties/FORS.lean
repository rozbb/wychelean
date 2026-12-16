module

public import Wychelean.Signatures.SLHDSA.FORS
public import Wychelean.Signatures.SLHDSA.Properties.Merkle

public section

namespace Wychelean.Signatures.SLHDSA

theorem fors_correct (p : ParameterSet) (md : ByteVec (mdLen p)) (skSeed pkSeed : Block p)
    (tree : UInt64) (kp : UInt32) :
    fors_pkFromSig p (fors_sign p md skSeed pkSeed tree kp) md pkSeed tree kp =
      forsCompress p pkSeed tree kp
        (Vector.ofFn fun i => fors_node p skSeed pkSeed tree kp (a p) i.val) := by
  unfold fors_pkFromSig fors_sign
  apply congrArg (forsCompress p pkSeed tree kp)
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  let leaf := fun j => forsLeaf p pkSeed tree kp j (fors_skGen p skSeed pkSeed tree kp j.toUInt32)
  have eq := Merkle.recover_auth leaf (forsJoin p pkSeed tree kp) (forsIndices p md)[i] (a p)
  have idx : (forsIndices p md)[i] / 2 ^ a p = i := by
    simp only [forsIndices, Vector.getElem_ofFn, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    rw [Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]
  rw [idx] at eq
  exact eq

end Wychelean.Signatures.SLHDSA
