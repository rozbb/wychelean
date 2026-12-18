module

public import Wychelean.Utils.Bytes

public section

namespace Wychelean.Signatures.SLHDSA

theorem loop_invariant {α : Type} {n : Nat} (step : α → Fin n → α) (init : α)
    (P : Nat → α → Prop) (base : P 0 init)
    (next : ∀ (i : Fin n) x, P i.val x → P (i.val + 1) (step x i)) :
    P n ((List.finRange n).foldl step init) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    exact next (Fin.last n) _ (ih (fun x i => step x i.castSucc) (fun i => next i.castSucc))

theorem fill_eq_ofFn {α : Type} {n : Nat} (f : Fin n → α) (init : Vector α n) :
    (List.finRange n).foldl (fun v i => v.set i (f i)) init = Vector.ofFn f := by
  let P (j : Nat) (v : Vector α n) := ∀ i : Fin n, i.val < j → v[i.val] = f i
  have inv := loop_invariant (n := n) (fun (v : Vector α n) i => v.set i (f i)) init P (by intro i hi; omega)
    (by
      intro i v hv j hj
      rw [Vector.getElem_set]
      split
      · congr 1; exact Fin.ext ‹_›
      · exact hv j (by omega))
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact inv ⟨i, hi⟩ hi

end Wychelean.Signatures.SLHDSA
