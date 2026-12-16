module

public import Wychelean.Signatures.SLHDSA.Scheme
public import Wychelean.Signatures.SLHDSA.PreHash
public import Wychelean.Signatures.SLHDSA.Properties.Hypertree

public section

namespace Wychelean.Signatures.SLHDSA

theorem splitDigest_bounds (p : ParameterSet) (x : ByteVec (m p)) :
    (splitDigest p x).tree.toNat < (2 ^ h' p) ^ (d p - 1) ∧
    (splitDigest p x).leaf.toNat < 2 ^ h' p := by
  have heights : treeBits p = h' p * (d p - 1) := by
    obtain ⟨_, v⟩ := p
    cases v <;> exact of_decide_eq_true rfl
  rw [← Nat.pow_mul, ← heights]
  simp only [splitDigest, Nat.toUInt64, Nat.toUInt32, UInt64.toNat_ofNat', UInt32.toNat_ofNat']
  constructor <;> exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem verify_sign_internal_correct (p : ParameterSet) {l : Nat}
    (skSeed skPrf pkSeed : Block p) (M : ByteVec l) (addrnd : Option (Block p))
    (valid : p.ValidPRFInput l) :
    let keys := slh_keygen_internal p skSeed skPrf pkSeed
    slh_verify_internal p M (slh_sign_internal p M keys.1 addrnd valid) keys.2 valid.digest = true := by
  simp only [slh_keygen_internal, slh_verify_internal, slh_sign_internal]
  apply ht_correct
  · exact (splitDigest_bounds p _).1
  · exact (splitDigest_bounds p _).2

/-- Every pure SLH-DSA signature verifies for its generated key and original message and context. -/
theorem verify_sign_correct (p : ParameterSet) {l c : Nat}
    (skSeed skPrf pkSeed : Block p) (M : ByteVec l) (ctx : ByteVec c)
    (addrnd : Option (Block p)) (hc : c ≤ 255) (valid : p.ValidPRFInput (2 + c + l)) :
    let keys := slh_keygen_internal p skSeed skPrf pkSeed
    slh_verify p M (slh_sign p M ctx keys.1 addrnd hc valid) ctx keys.2 hc valid.digest = true :=
  verify_sign_internal_correct p skSeed skPrf pkSeed (pureMessage M ctx hc) addrnd valid

theorem hash_verify_sign_correct (p : ParameterSet) {l c : Nat}
    (skSeed skPrf pkSeed : Block p) (M : ByteVec l) (ctx : ByteVec c) (ph : PreHash)
    (addrnd : Option (Block p)) (hc : c ≤ 255) (hv : ph.Valid l) :
    let keys := slh_keygen_internal p skSeed skPrf pkSeed
    hash_slh_verify p M (hash_slh_sign p M ctx ph keys.1 addrnd hc hv) ctx ph keys.2 hc hv = true :=
  verify_sign_internal_correct p skSeed skPrf pkSeed (ph.message M ctx hc hv) addrnd
    (ph.validMessage p hc)

end Wychelean.Signatures.SLHDSA
