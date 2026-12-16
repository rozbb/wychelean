module

public import Wychelean.Signatures.SLHDSA.WOTS

public section

namespace Wychelean.Signatures.SLHDSA

theorem chain_add (p : ParameterSet) (X pkSeed : Block p) (t : TreeAddress)
    (kp c : UInt32) (i s : Nat) :
    chain p (chain p X 0 pkSeed t kp c i) i pkSeed t kp c s =
    chain p X 0 pkSeed t kp c (i + s) := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [chain, ih, Nat.zero_add]; rfl

theorem wots_correct (p : ParameterSet) (M skSeed pkSeed : Block p)
    (t : TreeAddress) (kp : UInt32) :
    wots_pkFromSig p (wots_sign p M skSeed pkSeed t kp) M pkSeed t kp =
      wots_pkGen p skSeed pkSeed t kp := by
  unfold wots_pkFromSig wots_sign wots_pkGen
  apply congrArg (wotsCompress p pkSeed t kp)
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, chain_add]
  rw [Nat.add_sub_of_le (show (wotsDigits p M)[i].val ≤ 15 by omega)]

end Wychelean.Signatures.SLHDSA
