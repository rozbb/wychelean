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

/-- Algorithms 10 and 16, siblings from leaf to root. -/
def auth (idx : Nat) : (z : Nat) → Vector α z
  | 0 => #v[]
  | z + 1 => (auth idx z).push (node leaf join z (sibling (idx / 2 ^ z)))

/-- Algorithms 11 and 17, fold an authentication path from the leaf up. -/
def recover (idx : Nat) (start : α) : (z : Nat) → Vector α z → α
  | 0, _ => start
  | z + 1, path =>
    let child := recover idx start z path.pop
    let i := idx / 2 ^ z                                  -- Algs. 11 and 17, step 10
    if i % 2 = 0 then join (z + 1) (i / 2) child path[z]  -- Algs. 11 and 17, steps 11–12
    else join (z + 1) (i / 2) path[z] child               -- Algs. 11 and 17, steps 14–15

end Wychelean.Signatures.SLHDSA.Merkle
