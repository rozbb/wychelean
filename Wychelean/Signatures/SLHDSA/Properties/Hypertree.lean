module

public import Wychelean.Signatures.SLHDSA.Hypertree
public import Wychelean.Signatures.SLHDSA.Properties.XMSS

public section

namespace Wychelean.Signatures.SLHDSA

open Internal

theorem recover_signLayers (p : ParameterSet) (M skSeed pkSeed : Block p) (tree leaf j : Nat) :
    recoverLayers p M pkSeed tree leaf j (signLayers p M skSeed pkSeed tree leaf j).1 =
      (signLayers p M skSeed pkSeed tree leaf j).2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [signLayers, recoverLayers, Vector.pop_push, Vector.getElem_push_eq, ih]

theorem ht_correct (p : ParameterSet) (M skSeed pkSeed : Block p) (tree leaf : Nat)
    (ht : tree < (2 ^ h' p) ^ (d p - 1)) (hl : leaf < 2 ^ h' p) :
    ht_verify p M (ht_sign p M skSeed pkSeed tree leaf) pkSeed tree leaf
      (xmss_node p skSeed 0 (h' p) pkSeed ⟨(d p - 1).toUInt8, 0⟩) = true := by
  unfold ht_verify ht_sign
  rw [recover_signLayers, decide_eq_true_eq]
  have hd : 0 < d p := by
    obtain ⟨_, v⟩ := p
    cases v <;> exact of_decide_eq_true rfl
  generalize d p = layers at *
  cases layers with
  | zero => omega
  | succ j =>
    have hi : layerLeaf p tree leaf j < 2 ^ h' p := by
      cases j with
      | zero => exact hl
      | succ => exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    change tree < (2 ^ h' p) ^ j at ht
    simp only [signLayers, xmss_correct _ _ _ _ _ _ hi, layerAddress, Nat.div_eq_of_lt ht]
    rfl

end Wychelean.Signatures.SLHDSA
