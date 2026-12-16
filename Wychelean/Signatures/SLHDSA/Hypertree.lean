module

public import Wychelean.Signatures.SLHDSA.XMSS

/-! FIPS 205 §7, hypertree signatures. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

abbrev HtSig (p : ParameterSet) := Vector (XmssSig p) (d p)

theorem d_pos (p : ParameterSet) : 0 < d p := by
  obtain ⟨_, v⟩ := p
  cases v <;> exact of_decide_eq_true rfl

/-! ## §7.1 Algorithm 12 - ht_sign(M, SK.seed, PK.seed, idx_tree, idx_leaf) -/
def ht_sign (p : ParameterSet) (M SK_seed PK_seed : Block p) (idx_tree idx_leaf : Nat) : HtSig p := Id.run do
  let ADRS : TreeAddress := ⟨0, idx_tree.toUInt64⟩                  -- Alg. 12, steps 1–2
  let SIG_tmp := xmss_sign p M SK_seed idx_leaf PK_seed ADRS        -- Alg. 12, step 3
  let mut SIG_HT := Vector.replicate (d p) SIG_tmp                  -- Alg. 12, step 4
  let mut root := xmss_pkFromSig p idx_leaf SIG_tmp M PK_seed ADRS  -- Alg. 12, step 5
  let mut idx_tree := idx_tree
  for i in List.finRange (d p - 1) do                               -- Alg. 12, step 6
    let j := i.val + 1
    let idx_leaf := idx_tree % 2 ^ h' p                             -- Alg. 12, step 7
    idx_tree := idx_tree / 2 ^ h' p                                 -- Alg. 12, step 8
    let ADRS : TreeAddress := ⟨j.toUInt8, idx_tree.toUInt64⟩        -- Alg. 12, steps 9–10
    let SIG_tmp := xmss_sign p root SK_seed idx_leaf PK_seed ADRS   -- Alg. 12, step 11
    SIG_HT := SIG_HT.set j SIG_tmp (by omega)                       -- Alg. 12, step 12
    root := if j < d p - 1 then                                     -- Alg. 12, step 13
      xmss_pkFromSig p idx_leaf SIG_tmp root PK_seed ADRS           -- Alg. 12, step 14
      else root
  return SIG_HT                                                     -- Alg. 12, step 17

/-! ## §7.2 Algorithm 13 - ht_verify(M, SIG_HT, PK.seed, idx_tree, idx_leaf, PK.root) -/
def ht_verify (p : ParameterSet) (M : Block p) (SIG_HT : HtSig p) (PK_seed : Block p)
    (idx_tree idx_leaf : Nat) (PK_root : Block p) : Bool := Id.run do
  let ADRS : TreeAddress := ⟨0, idx_tree.toUInt64⟩                  -- Alg. 13, steps 1–2
  let SIG_tmp := SIG_HT[0]'(d_pos p)                                -- Alg. 13, step 3
  let mut node := xmss_pkFromSig p idx_leaf SIG_tmp M PK_seed ADRS  -- Alg. 13, step 4
  let mut idx_tree := idx_tree
  for i in List.finRange (d p - 1) do                               -- Alg. 13, step 5
    let j := i.val + 1
    let idx_leaf := idx_tree % 2 ^ h' p                             -- Alg. 13, step 6
    idx_tree := idx_tree / 2 ^ h' p                                 -- Alg. 13, step 7
    let ADRS : TreeAddress := ⟨j.toUInt8, idx_tree.toUInt64⟩        -- Alg. 13, steps 8–9
    let SIG_tmp := SIG_HT[j]'(by omega)                             -- Alg. 13, step 10
    node := xmss_pkFromSig p idx_leaf SIG_tmp node PK_seed ADRS     -- Alg. 13, step 11
  return decide (node = PK_root)                                    -- Alg. 13, steps 13–17

end Wychelean.Signatures.SLHDSA
