module

public import Wychelean.Signatures.SLHDSA.Address
public import Wychelean.MACs.HMAC

/-! FIPS 205 §§11.1–11.2.2, hash and pseudorandom functions. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open Wychelean.Hashes Wychelean.MACs.HMAC

def trunc {l : Nat} (n : Nat) (x : ByteVec l) (h : n ≤ l) : ByteVec n :=
  (x.take n).cast (Nat.min_eq_left h)

theorem seedSize (p : ParameterSet) : p.n ≤ 64 := Nat.le_trans p.n_le (by decide)

def Internal.singleBlock (p : ParameterSet) (pkSeed inputBlock : ByteVec p.n)
    (adrs : Address) : ByteVec p.n :=
  match p.family with
  | .shake => SHA3.shake256 (pkSeed ++ adrs.toBytes ++ inputBlock) p.n
  | .sha2 =>
    let input := zeroPad pkSeed (seedSize p) ++ adrs.compress ++ inputBlock
    trunc p.n (SHA256.sha256 input (by have := p.n_le; omega)) p.n_le

def PRF (p : ParameterSet) (pkSeed skSeed : ByteVec p.n) (adrs : Address) : ByteVec p.n :=
  Internal.singleBlock p pkSeed skSeed adrs

def F (p : ParameterSet) (pkSeed : ByteVec p.n) (adrs : Address) (msg : ByteVec p.n) :
    ByteVec p.n :=
  Internal.singleBlock p pkSeed msg adrs

/-- FIPS 205 §4.1. T compresses ℓ blocks, including the two-block case H. -/
def T (p : ParameterSet) (pkSeed : ByteVec p.n) (adrs : Address)
    (ℓ : Nat) (msg : ByteVec (ℓ * p.n)) (h : ℓ ≤ p.len) : ByteVec p.n :=
  have hl : ℓ ≤ 67 := by unfold ParameterSet.len at h; have := p.n_le; omega
  have bound := Nat.mul_le_mul hl p.n_le
  match p.family with
  | .shake => SHA3.shake256 (pkSeed ++ adrs.toBytes ++ msg) p.n
  | .sha2 =>
    if p.n = 16 then
      let input := zeroPad pkSeed (seedSize p) ++ adrs.compress ++ msg
      trunc p.n (SHA256.sha256 input (by omega)) p.n_le
    else
      let input := zeroPad pkSeed (B := 128) (by have := p.n_le; omega) ++ adrs.compress ++ msg
      trunc p.n (SHA512.sha512 input (by omega)) (seedSize p)

def H (p : ParameterSet) (pkSeed : ByteVec p.n) (adrs : Address) (msg : ByteVec (2 * p.n)) :
    ByteVec p.n :=
  T p pkSeed adrs 2 msg (by unfold ParameterSet.len; omega)

/-- The HMAC input bound for signing also suffices for Hmsg since 2n ≤ B. -/
abbrev ParameterSet.ValidMessage (p : ParameterSet) (l : Nat) : Prop :=
  p.family = .sha2 →
    if p.n = 16 then 8 * (64 + (p.n + l)) < 2 ^ 64
    else 8 * (128 + (p.n + l)) < 2 ^ 128

def PRFmsg (p : ParameterSet) {l : Nat} (skPrf optRand : ByteVec p.n) (msg : ByteVec l)
    (h : p.ValidMessage l) : ByteVec p.n :=
  match hf : p.family with
  | .shake => SHA3.shake256 (skPrf ++ optRand ++ msg) p.n
  | .sha2 =>
    have hm := h hf
    have hn := p.n_le
    if he : p.n = 16 then
      have hm : 8 * (64 + (p.n + l)) < 2 ^ 64 := by simpa only [ite_eq_left he] using hm
      trunc p.n (hmac sha256 skPrf (optRand ++ msg)
        (by change p.n > 64 → _; omega) ⟨hm, hm⟩) hn
    else
      have hm : 8 * (128 + (p.n + l)) < 2 ^ 128 := by simpa only [ite_eq_right he] using hm
      trunc p.n (hmac sha512 skPrf (optRand ++ msg)
        (by change p.n > 128 → _; omega) ⟨hm, hm⟩) (seedSize p)

/-- RFC 8017 B.2.1. At most two SHA-256 blocks or one SHA-512 block are needed. -/
def Internal.mgf256 (p : ParameterSet) (seed : ByteVec (p.n + p.n + 32)) : ByteVec p.m :=
  have hn := p.n_le
  let block := fun (i : UInt8) =>
    SHA256.sha256 (seed ++ #v[0, 0, 0, i]) (by omega)
  if h : p.m ≤ 32 then trunc p.m (block 0) h
  else trunc p.m (block 0 ++ block 1) (by change p.m ≤ 64; have := p.m_le; omega)

def Hmsg (p : ParameterSet) {l : Nat} (R pkSeed pkRoot : ByteVec p.n) (msg : ByteVec l)
    (h : p.ValidMessage l) : ByteVec p.m :=
  let input := R ++ pkSeed ++ pkRoot ++ msg
  match hf : p.family with
  | .shake => SHA3.shake256 input p.m
  | .sha2 =>
    have hm := h hf
    have hn := p.n_le
    if he : p.n = 16 then
      let digest := SHA256.sha256 input (by rw [ite_eq_left he] at hm; omega)
      Internal.mgf256 p (R ++ pkSeed ++ digest)
    else
      let digest := SHA512.sha512 input (by rw [ite_eq_right he] at hm; omega)
      let seed := R ++ pkSeed ++ digest
      let block := SHA512.sha512 (seed ++ Vector.replicate 4 (0 : Byte))
        (by unfold SHA512.digestBytes; omega)
      trunc p.m block (by change p.m ≤ 64; have := p.m_le; omega)

end Wychelean.Signatures.SLHDSA
