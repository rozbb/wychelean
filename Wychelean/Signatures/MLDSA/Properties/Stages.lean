module

public import Wychelean.Signatures.MLDSA.NTT

/-! Algorithms 41, 42, 44 and 45 restated as folds over stages and blocks, the form used in the
proofs; `Properties/Loops.lean` proves them equal to the FIPS loops. -/

@[expose] public section

namespace Wychelean.Signatures.MLDSA

namespace NTT

/-- The eight lengths of Algorithm 41, in traversal order. -/
def len (s : Fin 8) : ℕ := 2 ^ (7 - s.val)

abbrev blocks (s : Fin 8) : ℕ := 2 ^ s.val

theorem pos_len (s : Fin 8) : 0 < len s := Nat.two_pow_pos _

theorem blocks_mul_len (s : Fin 8) : blocks s * (2 * len s) = 256 := by
  unfold blocks len
  rw [← pow_succ', ← pow_add]
  have : s.val + (7 - s.val + 1) = 8 := by omega
  rw [this]
  rfl

theorem index_lt (s : Fin 8) (b : Fin (blocks s)) (j : Fin (len s)) :
    2 * len s * b.val + j.val + len s < 256 := by
  have h := blocks_mul_len s
  have hb : b.val + 1 ≤ blocks s := b.isLt
  have := Nat.mul_le_mul_left (2 * len s) hb
  have := j.isLt
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * len s) (blocks s), h] at *
  omega

/-- Algorithm 41: one block, after its twiddle counter increment. -/
def forwardBlock (s : Fin 8) (state : Vector Zq 256 × ℕ) (b : Fin (blocks s)) :
    Vector Zq 256 × ℕ :=
  let m := state.2 + 1
  let z : Zq := ζ ^ bitRev 8 m
  let a := Fin.foldl (len s) (fun a j =>
    let k := 2 * len s * b.val + j.val
    have hk : k + len s < 256 := index_lt s b j
    have hk' : k < 256 := by omega
    let u := a[k]
    let t := z * a[k + len s]
    let a := a.set (k + len s) (u - t)
    a.set k (u + t)) state.1
  (a, m)

def forwardStage (state : Vector Zq 256 × ℕ) (s : Fin 8) : Vector Zq 256 × ℕ :=
  Fin.foldl (blocks s) (forwardBlock s) state

/-- Algorithm 41. -/
def forward (w : Vector Zq 256) : Vector Zq 256 :=
  (Fin.foldl 8 forwardStage (w, 0)).1

/-- Algorithm 42: one block, after its twiddle counter decrement. -/
def inverseBlock (s : Fin 8) (state : Vector Zq 256 × ℕ) (b : Fin (blocks s)) :
    Vector Zq 256 × ℕ :=
  let m := state.2 - 1
  let z : Zq := -ζ ^ bitRev 8 m
  let a := Fin.foldl (len s) (fun a j =>
    let k := 2 * len s * b.val + j.val
    have hk : k + len s < 256 := index_lt s b j
    have hk' : k < 256 := by omega
    let t := a[k]
    let u := a[k + len s]
    let a := a.set k (t + u)
    a.set (k + len s) (z * (t - u))) state.1
  (a, m)

def inverseStage (state : Vector Zq 256 × ℕ) (s : Fin 8) : Vector Zq 256 × ℕ :=
  Fin.foldl (blocks s) (inverseBlock s) state

/-- Algorithm 42. -/
def inverse (a : Vector Zq 256) : Vector Zq 256 :=
  let a := (Fin.foldl 8 (fun state s => inverseStage state ⟨7 - s.val, by omega⟩) (a, 256)).1
  a.map (8347681 * ·)

/-- Algorithm 44. -/
def add (a b : Tq) : Tq := ⟨Vector.zipWith (· + ·) a.coeffs b.coeffs⟩

/-- Algorithm 45. -/
def multiply (a b : Tq) : Tq := ⟨Vector.zipWith (· * ·) a.coeffs b.coeffs⟩

end NTT

end Wychelean.Signatures.MLDSA
