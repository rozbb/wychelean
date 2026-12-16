module

public import Wychelean.Signatures.SLHDSA.Tests.ACVP
public import Wychelean.Signatures.SLHDSA.Tests.Guards

/-! NIST ACVP signing vectors and §11 hash regression tests. -/

namespace Wychelean.Signatures.SLHDSA.Tests

open RunTests RunTests.Parser.Wycheproof

private theorem authLen (p : ParameterSet) : 1 < a p := by
  obtain ⟨_, variant⟩ := p
  cases variant <;> exact of_decide_eq_true rfl

private def checkCase (full : Bool) (v : ACVP.Case) : Except String (List Test) := do
  let p := v.p
  let msg := v.message.toVector
  let name := s!"tcId {v.id}"
  let seed := v.sk.pk.seed
  let sig := Signature.ofBytes p v.signature
  if hv : p.ValidPRFInput msg.size then
    let r := PRF_msg p v.sk.prf (v.addrnd.getD seed) msg hv
    let digest := H_msg p sig.R seed v.sk.pk.root msg hv.digest
    let pos := splitDigest p digest
    let indices := forsIndices p pos.md
    let secret := fun (i : Nat) => fors_skGen p v.sk.seed seed pos.idx_tree pos.idx_leaf i.toUInt32
    let secrets := indices.map secret
    have hk : 0 < k p := by have := k_bounds p; omega
    have ha := authLen p
    let sibling := Merkle.sibling indices[0]
    let parent := Merkle.sibling (indices[0] / 2)
    let node := fun i z => fors_node p v.sk.seed i z seed pos.idx_tree pos.idx_leaf
    let mut tests := [
      check s!"{name} PRF_msg" sig.R r,
      check s!"{name} FORS secrets" (sig.fors.map (·.secret)).flatten secrets.flatten,
      check s!"{name} AUTH[0]" sig.fors[0].auth[0] (node sibling 0),
      check s!"{name} AUTH[1]" sig.fors[0].auth[1] (node parent 1)]
    if full || v.id == 4 then
      tests := check s!"{name} verify" true (slh_verify_internal p msg sig v.sk.pk hv.digest) :: tests
    if v.id == 4 then
      let changed := { sig with R := sig.R.map (· ^^^ 1) }
      tests := check s!"{name} modified R" false (slh_verify_internal p msg changed v.sk.pk hv.digest) :: tests
      if full then
        let keys := slh_keygen_internal p v.sk.seed v.sk.prf seed
        let actual := slh_sign_internal p msg keys.1 v.addrnd hv
        tests := check s!"{name} keygen" v.sk.pk.root keys.2.root ::
          check s!"{name} sign" v.signature actual.toBytes :: tests
    return tests
  throw s!"{name} message too long"

private def regression (cases : Array ACVP.Case) (j : Lean.Json) : Except String (List Test) := do
  let id ← getField Nat j "tcId"
  let some v := cases[id - 1]? | throw s!"unknown tcId {id}"
  unless v.id == id do throw s!"invalid tcId {id}"
  let p := v.p
  let name := s!"tcId {id}"
  let bytes := getHexField (n p) j
  let seed := v.sk.pk.seed
  let root := v.sk.pk.root
  let r := (Signature.ofBytes p v.signature).R
  let msg := v.message.toVector
  if hv : p.ValidDigestInput msg.size then
    let addr := fun kind => Address.mk 1 0x8102030405060708 kind
    let blocks := fun (l : Nat) =>
      (Vector.ofFn fun i : Fin l => Vector.replicate (n p) i.val.toUInt8).flatten
    have he : p.ValidPRFInput 0 := by
      intro _
      have := n_le p
      split <;> omega
    return [
      check s!"{name} empty PRF_msg" (← bytes "emptyR")
        (PRF_msg p v.sk.prf (v.addrnd.getD seed) #v[] he),
      check s!"{name} H_msg" (← getHexField (m p) j "digest") (H_msg p r seed root msg hv),
      check s!"{name} PRF" (← bytes "prf") (PRF p seed v.sk.prf (addr (.wotsPRF 2 3))),
      check s!"{name} F" (← bytes "f") (F p seed (addr (.wotsHash 2 3 4)) r),
      check s!"{name} H" (← bytes "h")
        (H p seed (addr (.tree 1 2)) ((r ++ root).cast (by unfold p; omega))),
      check s!"{name} T_len" (← bytes "t")
        (T p seed (addr (.wotsPK 2)) (len p) (blocks (len p)) (by unfold len; omega)),
      check s!"{name} T_k" (← bytes "roots")
        (T p seed (addr (.forsRoots 2)) (k p) (blocks (k p)) (k_bounds p))
    ]
  throw s!"{name} message too long"

private def knownAnswers (full : Bool) : Suite where
  name := "SLH-DSA ACVP sigGen"
  verbose := false
  tests := do
    let cases ← IO.ofExcept (ACVP.parseVectors (← ACVP.read "prompt.json")
      (← ACVP.read "expectedResults.json"))
    let extra ← IO.ofExcept (← ACVP.read "regression.json").getArr?
    unless extra.size == 27 do throw (IO.userError "expected 27 hash regression cases")
    let tasks := cases.map fun v => Task.spawn fun _ => checkCase full v
    let hashes ← IO.ofExcept (extra.toList.mapM (regression cases))
    let results ← tasks.toList.mapM fun task => IO.ofExcept task.get
    return (results ++ hashes).flatten

public def suites (full := false) : List Suite := [knownAnswers full]

end Wychelean.Signatures.SLHDSA.Tests
