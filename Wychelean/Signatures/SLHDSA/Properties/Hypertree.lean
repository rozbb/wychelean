module

public import Wychelean.Signatures.SLHDSA.Hypertree
public import Wychelean.Signatures.SLHDSA.Properties.XMSS

public section

namespace Wychelean.Signatures.SLHDSA

open Internal

theorem recover_signLayers (p : ParameterSet) (M SK_seed PK_seed : Block p) (idx_tree idx_leaf j : Nat) :
    recoverLayers p M PK_seed idx_tree idx_leaf j (signLayers p M SK_seed PK_seed idx_tree idx_leaf j).1 =
      (signLayers p M SK_seed PK_seed idx_tree idx_leaf j).2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [signLayers, recoverLayers, Vector.pop_push, Vector.getElem_push_eq, ih]

theorem ht_correct (p : ParameterSet) (M SK_seed PK_seed : Block p) (idx_tree idx_leaf : Nat)
    (ht : idx_tree < (2 ^ h' p) ^ (d p - 1)) (hl : idx_leaf < 2 ^ h' p) :
    ht_verify p M (ht_sign p M SK_seed PK_seed idx_tree idx_leaf) PK_seed idx_tree idx_leaf
      (xmss_node p SK_seed 0 (h' p) PK_seed ⟨(d p - 1).toUInt8, 0⟩) = true := by
  unfold ht_verify ht_sign
  rw [recover_signLayers, decide_eq_true_eq]
  have hd : 0 < d p := by
    obtain ⟨_, v⟩ := p
    cases v <;> exact of_decide_eq_true rfl
  generalize d p = layers at *
  cases layers with
  | zero => omega
  | succ j =>
    have hi : layerLeaf p idx_tree idx_leaf j < 2 ^ h' p := by
      cases j with
      | zero => exact hl
      | succ => exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    change idx_tree < (2 ^ h' p) ^ j at ht
    simp only [signLayers, xmss_correct _ _ _ _ _ _ hi, layerAddress, Nat.div_eq_of_lt ht]
    rfl

end Wychelean.Signatures.SLHDSA
