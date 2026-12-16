module

/-! Binary tree operations shared by XMSS and FORS (§§6 and 8). -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA.Merkle

variable {α : Type} (leaf : Nat → α) (join : Nat → Nat → α → α → α)

/-- Algorithms 9 and 15, node at height z and index i. -/
def node : Nat → Nat → α
  | 0, i => leaf i
  | z + 1, i => join (z + 1) i (node z (2 * i)) (node z (2 * i + 1))

def sibling (i : Nat) := if i % 2 = 0 then i + 1 else i - 1

/-- Algorithms 11 and 17 share steps 8–18. -/
def recover (idx : Nat) (start : α) (z : Nat) (AUTH : Vector α z) : α := Id.run do
  let mut current := start
  for k in List.finRange z do                          -- Algs. 11 and 17, step 8
    let height := k.val + 1                            -- Algs. 11 and 17, step 9
    let i := idx / 2 ^ k.val
    let parent := if i % 2 = 0 then                    -- Algs. 11 and 17, step 10
        join height (i / 2) current AUTH[k.val]        -- Algs. 11 and 17, steps 11–12
      else
        join height ((i - 1) / 2) AUTH[k.val] current  -- Algs. 11 and 17, steps 14–15
    current := parent                                  -- Algs. 11 and 17, step 17
  return current

end Wychelean.Signatures.SLHDSA.Merkle
