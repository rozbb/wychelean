module

public import Wychelean.Signatures.SLHDSA.Scheme

/-! FIPS 205 §§10.2.2 and 10.3, HashSLH-DSA. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

open Wychelean.Hashes

inductive PreHash where
  | sha224 | sha256 | sha384 | sha512 | sha512_224 | sha512_256
  | sha3_224 | sha3_256 | sha3_384 | sha3_512 | shake128 | shake256

namespace PreHash

/-- Final arc under NIST hashAlgs (2.16.840.1.101.3.4.2). -/
def arc : PreHash → Byte
  | .sha256 => 1
  | .sha384 => 2
  | .sha512 => 3
  | .sha224 => 4
  | .sha512_224 => 5
  | .sha512_256 => 6
  | .sha3_224 => 7
  | .sha3_256 => 8
  | .sha3_384 => 9
  | .sha3_512 => 10
  | .shake128 => 11
  | .shake256 => 12

def outLen : PreHash → Nat
  | .sha224 | .sha512_224 | .sha3_224 => 28
  | .sha256 | .sha512_256 | .sha3_256 | .shake128 => 32
  | .sha384 | .sha3_384 => 48
  | .sha512 | .sha3_512 | .shake256 => 64

abbrev Valid (PH : PreHash) (l : Nat) : Prop :=
  match PH with
  | .sha224 | .sha256 => 8 * l < 2 ^ 64
  | .sha384 | .sha512 | .sha512_224 | .sha512_256 => 8 * l < 2 ^ 128
  | _ => True

instance (PH : PreHash) (l : Nat) : Decidable (PH.Valid l) := by
  cases PH <;> unfold Valid <;> exact inferInstanceAs (Decidable _)

/-- FIPS 180-4 §§5.3.4, 5.3.6, 6.5–6.7. -/
def sha512Trunc {l : Nat} (M : ByteVec l) (_h : 8 * l < 2 ^ 128)
    (iv : SHA512.State) (size : Nat) (hs : size ≤ 64) : ByteVec size :=
  let blocks := SHA512.parse (SHA512.padded (BitVec.ofBytesBE M)) (SHA512.padded_aligned _)
  trunc size (BitVec.toBytesBE (n := 64) (blocks.foldl SHA512.compress iv).toBitVec) hs

def digest {l : Nat} (M : ByteVec l) : (PH : PreHash) → PH.Valid l → ByteVec PH.outLen
  | .sha224, _ =>  -- FIPS 180-4 §§5.3.2, 6.3
    let iv : SHA256.State := ⟨0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939,
      0xffc00b31, 0x68581511, 0x64f98fa7, 0xbefa4fa4⟩
    let blocks := SHA256.parse (SHA256.padded (BitVec.ofBytesBE M)) (SHA256.padded_aligned _)
    trunc 28 (BitVec.toBytesBE (n := 32) (blocks.foldl SHA256.compress iv).toBitVec) (by decide)
  | .sha256, hv => SHA256.sha256 M hv
  | .sha384, hv => sha512Trunc M hv
      ⟨0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
       0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4⟩ 48 (by decide)
  | .sha512, hv => SHA512.sha512 M hv
  | .sha512_224, hv => sha512Trunc M hv
      ⟨0x8c3d37c819544da2, 0x73e1996689dcd4d6, 0x1dfab7ae32ff9c82, 0x679dd514582f9fcf,
       0x0f6d2b697bd44da8, 0x77e36f7304c48942, 0x3f9d85a86a1d36c8, 0x1112e6ad91d692a1⟩ 28 (by decide)
  | .sha512_256, hv => sha512Trunc M hv
      ⟨0x22312194fc2bf72c, 0x9f555fa3c84c64c2, 0x2393b86b6f53b151, 0x963877195940eabd,
       0x96283ee2a88effe3, 0xbe5e1e2553863992, 0x2b0199fc2c85b8aa, 0x0eb72ddc81c52ca2⟩ 32 (by decide)
  | .sha3_224, _ => SHA3.sha3_224 M
  | .sha3_256, _ => SHA3.sha3_256 M
  | .sha3_384, _ => SHA3.sha3_384 M
  | .sha3_512, _ => SHA3.sha3_512 M
  | .shake128, _ => SHA3.shake128 M 32
  | .shake256, _ => SHA3.shake256 M 64

/-- Algorithm 23, step 24 and Algorithm 25, step 20. -/
def message {l c : Nat} (PH : PreHash) (M : ByteVec l) (ctx : ByteVec c)
    (_hc : c ≤ 255) (hv : PH.Valid l) : ByteVec (2 + c + 11 + PH.outLen) :=
  let OID : ByteVec 11 := #v[6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, PH.arc]
  #v[1, c.toUInt8] ‖ ctx ‖ OID ‖ PH.digest M hv

theorem validMessage (PH : PreHash) (p : ParameterSet) {c : Nat} (hc : c ≤ 255) :
    p.ValidPRFInput (2 + c + 11 + PH.outLen) := by
  have hn := n_le p
  have ho : PH.outLen ≤ 64 := by cases PH <;> decide
  intro _
  split <;> omega

end PreHash

/-! ## §10.2.2 Algorithm 23 - hash_slh_sign(M, ctx, PH, SK) -/
def hash_slh_sign (p : ParameterSet) {l c : Nat} (M : ByteVec l) (ctx : ByteVec c)
    (PH : PreHash) (SK : SecretKey p) (addrnd : Option (Block p)) (hc : c ≤ 255)
    (hv : PH.Valid l) : Signature p :=
  slh_sign_internal p (PH.message M ctx hc hv) SK addrnd (PH.validMessage p hc)  -- Alg. 23, steps 24–26

/-! ## §10.3 Algorithm 25 - hash_slh_verify(M, SIG, ctx, PH, PK) -/
def hash_slh_verify (p : ParameterSet) {l c : Nat} (M : ByteVec l) (SIG : Signature p)
    (ctx : ByteVec c) (PH : PreHash) (PK : PublicKey p) (hc : c ≤ 255)
    (hv : PH.Valid l) : Bool :=
  slh_verify_internal p (PH.message M ctx hc hv) SIG PK (PH.validMessage p hc).digest  -- Alg. 25, steps 20–21

end Wychelean.Signatures.SLHDSA
