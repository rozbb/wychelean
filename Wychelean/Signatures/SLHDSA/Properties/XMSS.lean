module

public import Wychelean.Signatures.SLHDSA.XMSS
public import Wychelean.Signatures.SLHDSA.Properties.WOTS
public import Wychelean.Signatures.SLHDSA.Properties.Merkle

public section

namespace Wychelean.Signatures.SLHDSA

theorem xmss_correct (p : ParameterSet) (M skSeed pkSeed : Block p) (t : TreeAddress)
    (idx : Nat) (hi : idx < 2 ^ h' p) :
    xmss_pkFromSig p idx (xmss_sign p M skSeed idx pkSeed t) M pkSeed t =
      xmss_node p skSeed 0 (h' p) pkSeed t := by
  simp only [xmss_pkFromSig, xmss_sign, wots_correct, xmss_node]
  have eq := Merkle.recover_auth (xmssLeaf p skSeed pkSeed t) (xmssJoin p pkSeed t) idx (h' p)
  rw [Nat.div_eq_of_lt hi] at eq
  exact eq

end Wychelean.Signatures.SLHDSA
