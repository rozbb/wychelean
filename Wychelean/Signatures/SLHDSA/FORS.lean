module

public import Wychelean.Signatures.SLHDSA.Hash

/-! FIPS 205 §8, FORS. -/

@[expose] public section

namespace Wychelean.Signatures.SLHDSA

/-! ## §8.1 Algorithm 14 - fors_skGen(SK.seed, PK.seed, ADRS, idx) -/
def fors_skGen (p : ParameterSet) (skSeed pkSeed : ByteVec (n p))
    (tree : UInt64) (keyPair index : UInt32) : ByteVec (n p) :=
  let skADRS : Address := ⟨0, tree, .forsPRF keyPair index⟩  -- Alg. 14, steps 1–4
  PRF p pkSeed skSeed skADRS                                -- Alg. 14, step 5

end Wychelean.Signatures.SLHDSA
