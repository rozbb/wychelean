module

public import Wychelean.Signatures.MLDSA.Properties.Stages
public import Mathlib.Tactic.Ring

/-! The FIPS loops of Algorithms 41, 42, 44 and 45 compute the folds of
`Properties/Stages.lean`. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

namespace NTT

/-- A bounded traversal invariant, indexed by the number of completed iterations. -/
theorem foldl_invariant {α : Type*} {n : ℕ} (f : α → Fin n → α)
    (P : ℕ → α → Prop) (a : α) (h0 : P 0 a)
    (step : ∀ (i : Fin n) (a : α), P i.val a → P (i.val + 1) (f a i)) :
    P n (Fin.foldl n f a) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    apply step (Fin.last n)
    exact ih (fun a i => f a i.castSucc) (fun i a h => step i.castSucc a h)

end NTT

/-- A fold over the members of `l` with their membership proofs. -/
theorem foldl_attach_eq {α β : Type*} [DecidableEq α] (l : List α) (f : β → {a // a ∈ l} → β)
    (init : β) :
    l.attach.foldl f init = l.foldl (fun b a => if h : a ∈ l then f b ⟨a, h⟩ else b) init := by
  rw [← List.foldl_attach (f := fun b a => if h : a ∈ l then f b ⟨a, h⟩ else b)]
  congr 1
  funext b x
  split
  · rfl
  · exact absurd x.2 ‹_›

theorem foldl_range'_eq {β : Type*} (s n step : ℕ) (g : β → ℕ → β) (init : β) :
    (List.range' s n step).foldl g init = Fin.foldl n (fun b i => g b (s + step * i)) init := by
  induction n generalizing s init with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, Fin.foldl_succ, ih]
    congr 1
    · funext b i
      congr 1
      simp only [Fin.val_succ]
      ring

/-- A fold over the members of `range' s n step`, with their membership proofs, is a fold over
`Fin n'` for any `n' = n`. -/
theorem foldl_attach_range' {β : Type*} (s n step n' : ℕ) (hn : n = n')
    (f : β → {a // a ∈ List.range' s n step} → β) (init : β) :
    (List.range' s n step).attach.foldl f init =
      Fin.foldl n' (fun b i => f b ⟨s + step * i, List.mem_range'.2 ⟨i, hn ▸ i.isLt, rfl⟩⟩) init := by
  subst hn
  rw [foldl_attach_eq, foldl_range'_eq]
  congr 1
  funext b i
  split
  · rfl
  · exact absurd (List.mem_range'.2 ⟨i, i.isLt, rfl⟩) ‹_›

/-- Writing `c i` to position `i` for every `i`. -/
theorem foldl_set_all {α : Type*} {n : ℕ} (c : Vector α n → Fin n → α)
    (hc : ∀ (v w : Vector α n) (i : Fin n), v[i.val] = w[i.val] → c v i = c w i)
    (init : Vector α n) (i : Fin n) :
    (Fin.foldl n (fun a i => a.set i.val (c a i)) init)[i.val] = c init i := by
  let P (t : ℕ) (a : Vector α n) : Prop :=
    ∀ j : Fin n, a[j.val] = if j.val < t then c init j else init[j.val]
  have step (i : Fin n) (a : Vector α n) (h : P i.val a) :
      P (i.val + 1) (a.set i.val (c a i)) := by
    intro j
    by_cases hji : j = i
    · subst j
      have := h i
      simp only [lt_self_iff_false, ite_false] at this
      rw [Vector.getElem_set_self, hc a init i this]
      simp
    · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      have hlt : (j.val < i.val + 1) = (j.val < i.val) := by apply propext; omega
      rw [Vector.getElem_set_ne _ _ hne]
      simpa only [hlt] using h j
  have h := NTT.foldl_invariant (n := n) (fun a i => a.set i.val (c a i)) P init
    (by intro j; simp) step
  simpa only [P, Fin.isLt, ite_true] using h i

theorem len_mem (s : Fin 8) : NTT.len s ∈ [128, 64, 32, 16, 8, 4, 2, 1] := by
  fin_cases s <;> decide

theorem stage_size (s : Fin 8) (h : 0 < 2 * NTT.len s) :
    ({ start := 0, stop := 256, step := 2 * NTT.len s, step_pos := h } : Std.Legacy.Range).size =
      NTT.blocks s := by
  fin_cases s <;> simp [Std.Legacy.Range.size, NTT.len, NTT.blocks]

theorem block_size (a l : ℕ) : [a:a + l].size = l := by
  simp [Std.Legacy.Range.size]

/-- Algorithm 41 is the fold of its eight stages. -/
theorem NTT_eq_forward (w : Rq) : w.NTT = ⟨NTT.forward w.coeffs⟩ := by
  unfold Polynomial.NTT NTT.forward
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', bind_pure_comp, Prod.mk.eta,
    List.forIn'_pure_yield_eq_foldl, Id.run_pure, map_pure]
  refine congrArg (fun p : Vector Zq 256 × ℕ => Tq.mk p.1) ?_
  rw [foldl_attach_eq]
  conv_lhs =>
    arg 3; rw [show [128, 64, 32, 16, 8, 4, 2, 1] = (List.finRange 8).map NTT.len by rfl]
  rw [List.foldl_map, ← Fin.foldl_eq_finRange_foldl]
  congr 1
  funext st s
  rw [dite_eq_left_of_eq_true (eq_true (len_mem s))]
  dsimp only
  rw [foldl_attach_range' (n' := NTT.blocks s)]
  swap; · exact stage_size s _
  unfold NTT.forwardStage
  refine congrArg (fun F => Fin.foldl (NTT.blocks s) F st) ?_
  funext b i
  unfold NTT.forwardBlock
  dsimp only
  rw [foldl_attach_range' (n' := NTT.len s)]
  swap; · exact block_size _ _
  refine Prod.ext ?_ rfl
  dsimp only
  refine congrArg (fun F => Fin.foldl (NTT.len s) F b.1) ?_
  funext a j
  simp only [zero_add, one_mul]
  have := NTT.index_lt s i j
  rw [Vector.getElem_set_ne _ _ (by have := NTT.pos_len s; omega)]

theorem len_mem_rev (s : Fin 8) :
    NTT.len ⟨7 - s.val, by omega⟩ ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by
  fin_cases s <;> decide

/-- Steps 22-24 of Algorithm 42 multiply every coefficient by `f`. -/
theorem foldl_scale (f : Zq) (w : Vector Zq 256) :
    Fin.foldl 256 (fun a i => a.set i.val (f * a[i.val])) w = w.map (f * ·) := by
  apply Vector.ext
  intro i hi
  have h := foldl_set_all (fun (a : Vector Zq 256) (i : Fin 256) => f * a[i.val])
    (fun v w i h => by rw [h]) w ⟨i, hi⟩
  rw [Vector.getElem_map]
  exact h

/-- Algorithm 42 is the fold of its eight stages, followed by the scaling. -/
theorem NTTInv_eq_inverse (a : Tq) : a.NTTInv = ⟨NTT.inverse a.coeffs⟩ := by
  unfold Tq.NTTInv NTT.inverse
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', bind_pure_comp, Prod.mk.eta,
    List.forIn'_pure_yield_eq_foldl, Id.run_pure, map_pure]
  refine congrArg Polynomial.mk ?_
  rw [foldl_attach_range' (n' := 256) (hn := by decide)]
  simp only [zero_add, one_mul]
  rw [foldl_scale]
  refine congrArg (fun p : Vector Zq 256 × ℕ => p.1.map ((8347681 : Zq) * ·)) ?_
  rw [foldl_attach_eq]
  conv_lhs =>
    arg 3
    rw [show [1, 2, 4, 8, 16, 32, 64, 128] =
      (List.finRange 8).map (fun s : Fin 8 => NTT.len ⟨7 - s.val, by omega⟩) by rfl]
  rw [List.foldl_map, ← Fin.foldl_eq_finRange_foldl]
  refine congrArg (fun F => Fin.foldl 8 F _) ?_
  funext st s
  rw [dite_eq_left_of_eq_true (eq_true (len_mem_rev s))]
  dsimp only
  rw [foldl_attach_range' (n' := NTT.blocks ⟨7 - s.val, by omega⟩)]
  swap; · exact stage_size _ _
  unfold NTT.inverseStage
  refine congrArg (fun F => Fin.foldl _ F st) ?_
  funext b i
  unfold NTT.inverseBlock
  dsimp only
  rw [foldl_attach_range' (n' := NTT.len ⟨7 - s.val, by omega⟩)]
  swap; · exact block_size _ _
  refine Prod.ext ?_ rfl
  dsimp only
  refine congrArg (fun F => Fin.foldl _ F b.1) ?_
  funext a j
  simp only [zero_add, one_mul]
  have := NTT.index_lt _ i j
  have hne : 2 * NTT.len ⟨7 - s.val, by omega⟩ * i.val + j.val ≠
      2 * NTT.len ⟨7 - s.val, by omega⟩ * i.val + j.val + NTT.len ⟨7 - s.val, by omega⟩ := by
    have := NTT.pos_len ⟨7 - s.val, by omega⟩; omega
  simp only [Vector.getElem_set_ne _ _ hne, Vector.getElem_set_self, Vector.set_set]

/-- Algorithm 44 adds coefficient by coefficient. -/
theorem AddNTT_eq_add (a b : Tq) : AddNTT a b = NTT.add a b := by
  unfold AddNTT NTT.add
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', bind_pure_comp,
    List.forIn'_pure_yield_eq_foldl, Id.run_pure, map_pure]
  rw [foldl_attach_range' (n' := 256) (hn := by decide)]
  apply Tq.ext
  intro i hi
  simp only [zero_add, one_mul]
  have h := foldl_set_all (fun _ (i : Fin 256) => a[i.val] + b[i.val]) (fun _ _ _ _ => rfl)
    (Vector.replicate 256 0) ⟨i, hi⟩
  rw [Tq.getElem_mk, Tq.getElem_mk, Vector.getElem_zipWith]
  · exact h
  all_goals exact hi

/-- Algorithm 45 multiplies coefficient by coefficient. -/
theorem MultiplyNTT_eq_multiply (a b : Tq) : MultiplyNTT a b = NTT.multiply a b := by
  unfold MultiplyNTT NTT.multiply
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', bind_pure_comp,
    List.forIn'_pure_yield_eq_foldl, Id.run_pure, map_pure]
  rw [foldl_attach_range' (n' := 256) (hn := by decide)]
  apply Tq.ext
  intro i hi
  simp only [zero_add, one_mul]
  have h := foldl_set_all (fun _ (i : Fin 256) => a[i.val] * b[i.val]) (fun _ _ _ _ => rfl)
    (Vector.replicate 256 0) ⟨i, hi⟩
  rw [Tq.getElem_mk, Tq.getElem_mk, Vector.getElem_zipWith]
  · exact h
  all_goals exact hi

end Wychelean.Signatures.MLDSA
