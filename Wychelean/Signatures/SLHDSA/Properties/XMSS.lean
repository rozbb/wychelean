module

public import Wychelean.Signatures.SLHDSA.XMSS
public import Wychelean.Signatures.SLHDSA.Properties.WOTS
public import Wychelean.Signatures.SLHDSA.Properties.Merkle

public section

namespace Wychelean.Signatures.SLHDSA

theorem xmss_correct (p : ParameterSet) (M SK_seed PK_seed : Block p) (ADRS : TreeAddress)
    (idx : Nat) (hi : idx < 2 ^ h' p) :
    xmss_pkFromSig p idx (xmss_sign p M SK_seed idx PK_seed ADRS) M PK_seed ADRS =
      xmss_node p SK_seed 0 (h' p) PK_seed ADRS := by
  simp only [xmss_pkFromSig, xmss_sign, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    fill_eq_ofFn, wots_correct, xmss_node]
  have eq := Merkle.recover_auth (xmssLeaf p SK_seed PK_seed ADRS) (xmssJoin p PK_seed ADRS) idx (h' p)
  rw [Nat.div_eq_of_lt hi] at eq
  exact eq

end Wychelean.Signatures.SLHDSA
