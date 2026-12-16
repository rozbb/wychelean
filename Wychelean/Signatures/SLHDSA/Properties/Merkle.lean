module

public import Wychelean.Signatures.SLHDSA.Merkle

public section

namespace Wychelean.Signatures.SLHDSA.Merkle

theorem recover_auth {α : Type} (leaf : Nat → α) (join : Nat → Nat → α → α → α)
    (idx z : Nat) :
    recover join idx (leaf idx) z (auth leaf join idx z) = node leaf join z (idx / 2 ^ z) := by
  induction z with
  | zero => simp [recover, node]
  | succ z ih =>
    simp only [auth, recover, Vector.pop_push, Vector.getElem_push_eq, ih, Nat.pow_succ,
      ← Nat.div_div_eq_div_mul, sibling]
    generalize idx / 2 ^ z = i
    rw [node]
    split <;> congr 2 <;> omega

end Wychelean.Signatures.SLHDSA.Merkle
