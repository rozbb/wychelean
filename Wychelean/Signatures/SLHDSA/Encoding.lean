module

public import Wychelean.Signatures.SLHDSA.Scheme
public import Wychelean.Utils.Bits

/-! FIPS 205 Figure 17, signature encoding. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

namespace Internal

def chunks {α : Type} (rows cols : Nat) (xs : Vector α (rows * cols)) :
    Vector (Vector α cols) rows :=
  Vector.ofFn fun i => slice xs (i.val * cols) cols (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right cols i.isLt)

abbrev forsBlocks (p : ParameterSet) := k p * (1 + a p)
abbrev htBlocks (p : ParameterSet) := d p * (len p + h' p)
abbrev sigBlocks (p : ParameterSet) := 1 + forsBlocks p + htBlocks p

theorem sigSize (p : ParameterSet) : sigBlocks p * n p = sigLen p := by
  have heights : h p = d p * h' p := by
    obtain ⟨_, v⟩ := p
    cases v <;> exact of_decide_eq_true rfl
  unfold sigBlocks forsBlocks htBlocks sigLen
  rw [Nat.mul_comm _ (n p), Nat.mul_add (d p), heights]
  congr 1
  omega

end Internal

open Internal

def Signature.toBytes {p : ParameterSet} (sig : Signature p) : ByteVec (sigLen p) :=
  let fors := (sig.fors.map fun s => #v[s.secret] ‖ s.auth).flatten
  let ht := (sig.ht.map fun s => s.wots ‖ s.auth).flatten
  (#v[sig.R] ‖ fors ‖ ht).flatten.cast (sigSize p)

def Signature.ofBytes (p : ParameterSet) (bytes : ByteVec (sigLen p)) : Signature p :=
  let blocks := chunks (sigBlocks p) (n p) (bytes.cast (sigSize p).symm)
  let (front, ht) := split blocks (1 + forsBlocks p) (htBlocks p)  -- Alg. 20, step 7
  let (r, fors) := split front 1 (forsBlocks p)                    -- Alg. 20, steps 5–6
  let trees := chunks (k p) (1 + a p) fors
  let layers := chunks (d p) (len p + h' p) ht
  ⟨r[0], trees.map (fun xs =>
     let (sk, auth) := split xs 1 (a p)
     ⟨sk[0], auth⟩),
   layers.map (fun xs =>
     let (wots, auth) := split xs (len p) (h' p)
     ⟨wots, auth⟩)⟩

instance (p : ParameterSet) : ByteLayout (Signature p) (sigLen p) where
  pack := Signature.toBytes
  unpack := Signature.ofBytes p

end Wychelean.Signatures.SLHDSA
