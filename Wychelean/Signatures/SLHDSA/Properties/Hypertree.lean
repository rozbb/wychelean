module

public import Wychelean.Signatures.SLHDSA.Hypertree
public import Wychelean.Signatures.SLHDSA.Properties.XMSS

public section

namespace Wychelean.Signatures.SLHDSA

namespace Internal

variable (p : ParameterSet) (M SK_seed PK_seed : Block p) (idx_tree idx_leaf : Nat)

def treeAt (j : Nat) := idx_tree / (2 ^ h' p) ^ j

theorem treeAt_succ (j : Nat) :
    treeAt p idx_tree (j + 1) = treeAt p idx_tree j / 2 ^ h' p := by
  rw [treeAt, Nat.pow_succ, ← Nat.div_div_eq_div_mul, treeAt]

def rootAt (j : Nat) : Block p :=
  xmss_node p SK_seed 0 (h' p) PK_seed ⟨j.toUInt8, (treeAt p idx_tree j).toUInt64⟩

def sigAt : Nat → XmssSig p
  | 0 => xmss_sign p M SK_seed idx_leaf PK_seed ⟨0, idx_tree.toUInt64⟩
  | j + 1 => xmss_sign p (rootAt p SK_seed PK_seed idx_tree j) SK_seed
      (treeAt p idx_tree j % 2 ^ h' p) PK_seed ⟨(j + 1).toUInt8, (treeAt p idx_tree (j + 1)).toUInt64⟩

theorem ht_sign_eq (hl : idx_leaf < 2 ^ h' p) :
    ht_sign p M SK_seed PK_seed idx_tree idx_leaf =
      Vector.ofFn (fun j => sigAt p M SK_seed PK_seed idx_tree idx_leaf j.val) := by
  let P (j : Nat) (s : HtSig p × Block p × Nat) :=
    s.2.2 = treeAt p idx_tree j ∧
    (j < d p - 1 → s.2.1 = rootAt p SK_seed PK_seed idx_tree j) ∧
    ∀ i (hi : i < d p), i ≤ j → s.1[i] = sigAt p M SK_seed PK_seed idx_tree idx_leaf i
  have finish (s) (hs : P (d p - 1) s) :
      s.1 = Vector.ofFn (fun j : Fin (d p) => sigAt p M SK_seed PK_seed idx_tree idx_leaf j.val) := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact hs.2.2 i hi (by omega)
  simp only [ht_sign, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  apply finish
  apply loop_invariant _ _ P
  · simp [P, rootAt, treeAt, xmss_correct _ _ _ _ _ _ hl]
    rintro i _ rfl
    rfl
  · intro j s ih
    obtain ⟨ht, hr, hs⟩ := ih
    dsimp only [P]
    rw [ht, hr j.isLt, Nat.shiftRight_eq_div_pow, ← treeAt_succ]
    refine ⟨rfl, ?_, ?_⟩
    · intro hj
      rw [ite_eq_left hj, xmss_correct _ _ _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
      rfl
    · intro i hi hij
      rw [Vector.getElem_set]
      split
      · subst i; rfl
      · exact hs i hi (by omega)

end Internal

open Internal

theorem ht_correct (p : ParameterSet) (M SK_seed PK_seed : Block p) (idx_tree idx_leaf : Nat)
    (ht : idx_tree < (2 ^ h' p) ^ (d p - 1)) (hl : idx_leaf < 2 ^ h' p) :
    ht_verify p M (ht_sign p M SK_seed PK_seed idx_tree idx_leaf) PK_seed idx_tree idx_leaf
      (xmss_node p SK_seed 0 (h' p) PK_seed ⟨(d p - 1).toUInt8, 0⟩) = true := by
  let P (j : Nat) (s : Block p × Nat) :=
    s.1 = rootAt p SK_seed PK_seed idx_tree j ∧ s.2 = treeAt p idx_tree j
  have finish (s) (hs : P (d p - 1) s) :
      s.1 = xmss_node p SK_seed 0 (h' p) PK_seed ⟨(d p - 1).toUInt8, 0⟩ := by
    rw [hs.1, rootAt, treeAt, Nat.div_eq_of_lt ht]
    rfl
  rw [ht_sign_eq _ _ _ _ _ _ hl]
  simp only [ht_verify, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Vector.getElem_ofFn,
    decide_eq_true_eq]
  apply finish
  apply loop_invariant _ _ P
  · simp [P, sigAt, rootAt, treeAt, xmss_correct _ _ _ _ _ _ hl]
  · intro j s ih
    dsimp only [P]
    rw [ih.1, ih.2, Nat.shiftRight_eq_div_pow, ← treeAt_succ, sigAt,
      xmss_correct _ _ _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    exact ⟨rfl, rfl⟩

end Wychelean.Signatures.SLHDSA
