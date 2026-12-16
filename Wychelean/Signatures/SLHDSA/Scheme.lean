module

public import Wychelean.Signatures.SLHDSA.FORS
public import Wychelean.Signatures.SLHDSA.Hypertree

/-! FIPS 205 §§9–10, internal functions and pure SLH-DSA. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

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

/-! ## Algorithm 18 - slh_keygen_internal(SK.seed, SK.prf, PK.seed) -/
def slh_keygen_internal (p : ParameterSet) (skSeed skPrf pkSeed : Block p) :
    SecretKey p × PublicKey p :=
  let t : TreeAddress := ⟨(d p - 1).toUInt8, 0⟩
  let pk : PublicKey p := ⟨pkSeed, xmss_node p skSeed 0 (h' p) pkSeed t⟩
  (⟨skSeed, skPrf, pk⟩, pk)

/-! ## Algorithm 19 - slh_sign_internal(M, SK, addrnd) -/
def slh_sign_internal (p : ParameterSet) {l : Nat} (M : ByteVec l) (sk : SecretKey p)
    (addrnd : Option (Block p)) (valid : p.ValidPRFInput l) : Signature p :=
  let optRand := addrnd.getD sk.pk.seed                                     -- Alg. 19, step 2
  let R := PRFmsg p sk.prf optRand M valid                                  -- Alg. 19, step 3
  let digest := Hmsg p R sk.pk.seed sk.pk.root M valid.digest               -- Alg. 19, step 5
  let pos := splitDigest p digest                                           -- Alg. 19, steps 6–10
  let fors := fors_sign p pos.md sk.seed sk.pk.seed pos.tree pos.leaf       -- Alg. 19, step 14
  let pk := fors_pkFromSig p fors pos.md sk.pk.seed pos.tree pos.leaf       -- Alg. 19, step 16
  let ht := ht_sign p pk sk.seed sk.pk.seed pos.tree.toNat pos.leaf.toNat   -- Alg. 19, step 17
  ⟨R, fors, ht⟩

/-! ## Algorithm 20 - slh_verify_internal(M, SIG, PK) -/
def slh_verify_internal (p : ParameterSet) {l : Nat} (M : ByteVec l) (sig : Signature p)
    (pk : PublicKey p) (valid : p.ValidDigestInput l) : Bool :=
  let digest := Hmsg p sig.R pk.seed pk.root M valid                         -- Alg. 20, step 8
  let pos := splitDigest p digest                                            -- Alg. 20, steps 9–13
  let forsPk := fors_pkFromSig p sig.fors pos.md pk.seed pos.tree pos.leaf   -- Alg. 20, step 17
  ht_verify p forsPk sig.ht pk.seed pos.tree.toNat pos.leaf.toNat pk.root    -- Alg. 20, step 18

/-- Algorithm 22, step 8 and Algorithm 24, step 4. -/
def pureMessage {l c : Nat} (M : ByteVec l) (ctx : ByteVec c) (_hc : c ≤ 255) :
    ByteVec (2 + c + l) :=
  #v[0, c.toUInt8] ++ ctx ++ M

/-! ## Algorithm 22 - slh_sign(M, ctx, SK) -/
def slh_sign (p : ParameterSet) {l c : Nat} (M : ByteVec l) (ctx : ByteVec c)
    (sk : SecretKey p) (addrnd : Option (Block p)) (hc : c ≤ 255)
    (valid : p.ValidPRFInput (2 + c + l)) : Signature p :=
  slh_sign_internal p (pureMessage M ctx hc) sk addrnd valid          -- Alg. 22, steps 8–10

/-! ## Algorithm 24 - slh_verify(M, SIG, ctx, PK) -/
def slh_verify (p : ParameterSet) {l c : Nat} (M : ByteVec l) (sig : Signature p)
    (ctx : ByteVec c) (pk : PublicKey p) (hc : c ≤ 255)
    (valid : p.ValidDigestInput (2 + c + l)) : Bool :=
  slh_verify_internal p (pureMessage M ctx hc) sig pk valid           -- Alg. 24, steps 4–5

end Wychelean.Signatures.SLHDSA
