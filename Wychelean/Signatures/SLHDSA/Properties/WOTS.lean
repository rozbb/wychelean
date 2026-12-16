module

public import Wychelean.Signatures.SLHDSA.WOTS

public section

namespace Wychelean.Signatures.SLHDSA

theorem chain_add (p : ParameterSet) (X PK_seed : Block p) (ADRS : TreeAddress)
    (kp c : UInt32) (i s : Nat) :
    chain p (chain p X 0 PK_seed ADRS kp c i) i PK_seed ADRS kp c s =
    chain p X 0 PK_seed ADRS kp c (i + s) := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [chain, ih, Nat.zero_add]; rfl

theorem wots_correct (p : ParameterSet) (M SK_seed PK_seed : Block p)
    (ADRS : TreeAddress) (kp : UInt32) :
    wots_pkFromSig p (wots_sign p M SK_seed PK_seed ADRS kp) M PK_seed ADRS kp =
      wots_pkGen p SK_seed PK_seed ADRS kp := by
  unfold wots_pkFromSig wots_sign wots_pkGen
  apply congrArg (wotsCompress p PK_seed ADRS kp)
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, chain_add]
  rw [Nat.add_sub_of_le (show (wotsDigits p M)[i].val ≤ 15 by omega)]

end Wychelean.Signatures.SLHDSA
