module

public import Wychelean.Signatures.SLHDSA.Parameters
public import Wychelean.Signatures.SLHDSA.Address
public import Wychelean.MACs.HMAC

/-! FIPS 205 §§11.1–11.2.2, hash and pseudorandom functions. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

open Wychelean.Hashes Wychelean.MACs.HMAC

abbrev Block (p : ParameterSet) := ByteVec (n p)

/-- §2.3, leftmost bytes. -/
def trunc {l : Nat} (n : Nat) (x : ByteVec l) (h : n ≤ l) : ByteVec n :=
  (x.take n).cast (Nat.min_eq_left h)

theorem n_le_64 (p : ParameterSet) : n p ≤ 64 := Nat.le_trans (n_le p) (by decide)

/-- §11, category 1 parameter sets. -/
abbrev categoryOne (p : ParameterSet) := n p = 16

def Internal.singleBlock (p : ParameterSet) (PK_seed inputBlock : ByteVec (n p))
    (ADRS : Address) : ByteVec (n p) :=
  match p.family with
  | .shake => SHA3.shake256 (PK_seed ‖ ADRS.toBytes ‖ inputBlock) (n p)
  | .sha2 =>
    let input := zeroPad PK_seed (n_le_64 p) ‖ ADRS.compress ‖ inputBlock
    trunc (n p) (SHA256.sha256 input (by have := n_le p; omega)) (n_le p)

/-- §4.1, secret value generation. -/
def PRF (p : ParameterSet) (PK_seed SK_seed : ByteVec (n p)) (ADRS : Address) : ByteVec (n p) :=
  Internal.singleBlock p PK_seed SK_seed ADRS

/-- §4.1, one-block hash. -/
def F (p : ParameterSet) (PK_seed : ByteVec (n p)) (ADRS : Address) (M : ByteVec (n p)) :
    ByteVec (n p) :=
  Internal.singleBlock p PK_seed M ADRS

/-- §4.1, multi-block hash. -/
def T (p : ParameterSet) (PK_seed : ByteVec (n p)) (ADRS : Address)
    (ℓ : Nat) (M : ByteVec (ℓ * n p)) (h : 2 ≤ ℓ ∧ ℓ ≤ len p) : ByteVec (n p) :=
  have hl : ℓ ≤ 67 := by unfold len at h; have := n_le p; omega
  have bound := Nat.mul_le_mul hl (n_le p)
  match p.family with
  | .shake => SHA3.shake256 (PK_seed ‖ ADRS.toBytes ‖ M) (n p)
  | .sha2 =>
    if categoryOne p then
      let input := zeroPad PK_seed (n_le_64 p) ‖ ADRS.compress ‖ M
      trunc (n p) (SHA256.sha256 input (by omega)) (n_le p)
    else
      let input := zeroPad PK_seed (B := 128) (by have := n_le p; omega) ‖ ADRS.compress ‖ M
      trunc (n p) (SHA512.sha512 input (by omega)) (n_le_64 p)

/-- §4.1, two-block hash. -/
def H (p : ParameterSet) (PK_seed : ByteVec (n p)) (ADRS : Address) (M : ByteVec (2 * n p)) :
    ByteVec (n p) :=
  T p PK_seed ADRS 2 M (by unfold len; omega)

/-- §11.2, HMAC inner input for PRF_msg. -/
abbrev ParameterSet.ValidPRFInput (p : ParameterSet) (l : Nat) : Prop :=
  p.family = .sha2 →
    if categoryOne p then 8 * (64 + (n p + l)) < 2 ^ 64
    else 8 * (128 + (n p + l)) < 2 ^ 128

/-- §4.1, per-message randomizer. -/
def PRF_msg (p : ParameterSet) {l : Nat} (SK_prf opt_rand : ByteVec (n p)) (M : ByteVec l)
    (h : p.ValidPRFInput l) : ByteVec (n p) :=
  match hf : p.family with
  | .shake => SHA3.shake256 (SK_prf ‖ opt_rand ‖ M) (n p)
  | .sha2 =>
    have hm := h hf
    have hn := n_le p
    if he : categoryOne p then
      have hm : 8 * (64 + (n p + l)) < 2 ^ 64 := by simpa only [ite_eq_left he] using hm
      trunc (n p) (hmac sha256 SK_prf (opt_rand ‖ M)
        (by change n p > 64 → _; omega) ⟨hm, hm⟩) hn
    else
      have hm : 8 * (128 + (n p + l)) < 2 ^ 128 := by simpa only [ite_eq_right he] using hm
      trunc (n p) (hmac sha512 SK_prf (opt_rand ‖ M)
        (by change n p > 128 → _; omega) ⟨hm, hm⟩) (n_le_64 p)

/-- RFC 8017 B.2.1. MGF1 with SHA-256. -/
def Internal.mgf256 (p : ParameterSet) (seed : ByteVec (n p + n p + 32)) : ByteVec (m p) :=
  have hn := n_le p
  let block := fun (i : UInt8) =>
    SHA256.sha256 (seed ‖ #v[0, 0, 0, i]) (by omega)
  if h : m p ≤ 32 then trunc (m p) (block 0) h
  else trunc (m p) (block 0 ‖ block 1) (by change m p ≤ 64; have := m_le p; omega)

/-- §11.2, input to the initial hash in H_msg. -/
abbrev ParameterSet.ValidDigestInput (p : ParameterSet) (l : Nat) : Prop :=
  p.family = .sha2 →
    if categoryOne p then 8 * (3 * n p + l) < 2 ^ 64
    else 8 * (3 * n p + l) < 2 ^ 128

/-- §4.1, message digest. -/
def H_msg (p : ParameterSet) {l : Nat} (R PK_seed PK_root : ByteVec (n p)) (M : ByteVec l)
    (h : p.ValidDigestInput l) : ByteVec (m p) :=
  let input := R ‖ PK_seed ‖ PK_root ‖ M
  match hf : p.family with
  | .shake => SHA3.shake256 input (m p)
  | .sha2 =>
    have hm := h hf
    have hn := n_le p
    if he : categoryOne p then
      let digest := SHA256.sha256 input (by rw [ite_eq_left he] at hm; omega)
      Internal.mgf256 p (R ‖ PK_seed ‖ digest)
    else
      let digest := SHA512.sha512 input (by rw [ite_eq_right he] at hm; omega)
      let seed := R ‖ PK_seed ‖ digest
      let block := SHA512.sha512 (seed ‖ #v[0, 0, 0, (0 : Byte)])
        (by unfold SHA512.digestBytes; omega)
      trunc (m p) block (by change m p ≤ 64; have := m_le p; omega)

end Wychelean.Signatures.SLHDSA
