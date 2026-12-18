module

public import Wychelean.Signatures.SLHDSA.FORS
public import Wychelean.Signatures.SLHDSA.Hypertree

/-! FIPS 205 §§9–10, internal functions and pure SLH-DSA. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

open scoped Wychelean.Notations

structure PublicKey (p : ParameterSet) where
  seed : Block p
  root : Block p

structure SecretKey (p : ParameterSet) where
  seed : Block p
  prf : Block p
  pk : PublicKey p

structure Signature (p : ParameterSet) where
  R : Block p
  fors : ForsSig p
  ht : HtSig p

theorem ParameterSet.ValidPRFInput.digest {p : ParameterSet} {l : Nat}
    (valid : p.ValidPRFInput l) : p.ValidDigestInput l := by
  intro hf
  have hm := valid hf
  have := n_le p
  split at hm <;> split <;> first | contradiction | omega

/-! ## §9.1 Algorithm 18 - slh_keygen_internal(SK.seed, SK.prf, PK.seed) -/
def slh_keygen_internal (p : ParameterSet) (SK_seed SK_prf PK_seed : Block p) :
    SecretKey p × PublicKey p :=
  let ADRS : TreeAddress := ⟨(d p - 1).toUInt8, 0⟩                              -- Alg. 18, steps 1–2
  let PK : PublicKey p := ⟨PK_seed, xmss_node p SK_seed 0 (h' p) PK_seed ADRS⟩  -- Alg. 18, step 3
  (⟨SK_seed, SK_prf, PK⟩, PK)                                                   -- Alg. 18, step 4

/-! ## §9.2 Algorithm 19 - slh_sign_internal(M, SK, addrnd) -/
def slh_sign_internal (p : ParameterSet) {l : Nat} (M : ByteVec l) (SK : SecretKey p)
    (addrnd : Option (Block p)) (valid : p.ValidPRFInput l) : Signature p :=
  let PK := SK.pk
  let opt_rand := addrnd.getD PK.seed                                            -- Alg. 19, step 2
  let R := PRF_msg p SK.prf opt_rand M valid                                     -- Alg. 19, step 3
  let digest := H_msg p R PK.seed PK.root M valid.digest                         -- Alg. 19, step 5
  let ⟨md, idx_tree, idx_leaf⟩ := splitDigest p digest                           -- Alg. 19, steps 6–10
  let SIG_FORS := fors_sign p md SK.seed PK.seed idx_tree idx_leaf               -- Alg. 19, step 14
  let PK_FORS := fors_pkFromSig p SIG_FORS md PK.seed idx_tree idx_leaf          -- Alg. 19, step 16
  let SIG_HT := ht_sign p PK_FORS SK.seed PK.seed idx_tree.toNat idx_leaf.toNat  -- Alg. 19, step 17
  ⟨R, SIG_FORS, SIG_HT⟩                                                          -- Alg. 19, steps 4, 15, 18–19

/-! ## §9.3 Algorithm 20 - slh_verify_internal(M, SIG, PK) -/
def slh_verify_internal (p : ParameterSet) {l : Nat} (M : ByteVec l) (SIG : Signature p)
    (PK : PublicKey p) (valid : p.ValidDigestInput l) : Bool :=
  let R := SIG.R                                                            -- Alg. 20, step 5
  let SIG_FORS := SIG.fors                                                  -- Alg. 20, step 6
  let SIG_HT := SIG.ht                                                      -- Alg. 20, step 7
  let digest := H_msg p R PK.seed PK.root M valid                           -- Alg. 20, step 8
  let ⟨md, idx_tree, idx_leaf⟩ := splitDigest p digest                      -- Alg. 20, steps 9–13
  let PK_FORS := fors_pkFromSig p SIG_FORS md PK.seed idx_tree idx_leaf     -- Alg. 20, step 17
  ht_verify p PK_FORS SIG_HT PK.seed idx_tree.toNat idx_leaf.toNat PK.root  -- Alg. 20, step 18

/-- Algorithm 22, step 8 and Algorithm 24, step 4. -/
def pureMessage {l c : Nat} (M : ByteVec l) (ctx : ByteVec c) (_hc : c ≤ 255) :
    ByteVec (2 + c + l) :=
  #v[0, c.toUInt8] ‖ ctx ‖ M

/-! ## §10.2.1 Algorithm 22 - slh_sign(M, ctx, SK) -/
def slh_sign (p : ParameterSet) {l c : Nat} (M : ByteVec l) (ctx : ByteVec c)
    (SK : SecretKey p) (addrnd : Option (Block p)) (hc : c ≤ 255)
    (valid : p.ValidPRFInput (2 + c + l)) : Signature p :=
  slh_sign_internal p (pureMessage M ctx hc) SK addrnd valid  -- Alg. 22, steps 8–10

/-! ## §10.3 Algorithm 24 - slh_verify(M, SIG, ctx, PK) -/
def slh_verify (p : ParameterSet) {l c : Nat} (M : ByteVec l) (SIG : Signature p)
    (ctx : ByteVec c) (PK : PublicKey p) (hc : c ≤ 255)
    (valid : p.ValidDigestInput (2 + c + l)) : Bool :=
  slh_verify_internal p (pureMessage M ctx hc) SIG PK valid  -- Alg. 24, steps 4–5

end Wychelean.Signatures.SLHDSA
