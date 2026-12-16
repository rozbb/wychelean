module

public import Wychelean.Signatures.SLHDSA.Merkle
public import Wychelean.Signatures.SLHDSA.Properties.Loops

public section

namespace Wychelean.Signatures.SLHDSA.Merkle

theorem recover_auth {α : Type} (leaf : Nat → α) (join : Nat → Nat → α → α → α)
    (idx z : Nat) :
    recover join idx (leaf idx) z
      (Vector.ofFn fun j => node leaf join j.val (sibling (idx / 2 ^ j.val))) =
    node leaf join z (idx / 2 ^ z) := by
  simp only [recover, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Vector.getElem_ofFn]
  apply loop_invariant _ _ (fun j x => x = node leaf join j (idx / 2 ^ j))
  · simp [node]
  · intro j x ih
    rw [ih, Nat.pow_succ, ← Nat.div_div_eq_div_mul, node]
    generalize idx / 2 ^ j.val = i
    unfold sibling
    split <;> congr 1 <;> first | omega | (congr 1; omega)

end Wychelean.Signatures.SLHDSA.Merkle
