module

public import Wychelean.Signatures.SLHDSA.WOTS
public import Wychelean.Signatures.SLHDSA.Properties.Loops

public section

namespace Wychelean.Signatures.SLHDSA

theorem chain_add (p : ParameterSet) (X PK_seed : Block p) (ADRS : TreeAddress)
    (kp c : UInt32) (i s : Nat) :
    chain p (chain p X 0 i PK_seed ADRS kp c) i s PK_seed ADRS kp c =
    chain p X 0 (i + s) PK_seed ADRS kp c := by
  simp only [chain, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [← List.range'_append, List.foldl_append, Nat.one_mul, Nat.zero_add]

theorem wots_correct (p : ParameterSet) (M SK_seed PK_seed : Block p)
    (ADRS : TreeAddress) (kp : UInt32) :
    wots_pkFromSig p (wots_sign p M SK_seed PK_seed ADRS kp) M PK_seed ADRS kp =
      wots_pkGen p SK_seed PK_seed ADRS kp := by
  simp only [wots_pkFromSig, wots_sign, wots_pkGen, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, fill_eq_ofFn]
  apply congrArg (wotsCompress p PK_seed ADRS kp)
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, chain_add]
  rw [Nat.add_sub_of_le (show (wotsDigits p M)[i].val ≤ 15 by omega)]

end Wychelean.Signatures.SLHDSA
