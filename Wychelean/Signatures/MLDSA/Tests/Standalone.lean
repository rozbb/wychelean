module

public import Wychelean.Signatures.MLDSA.Scheme

/-! The specification stands alone: it imports neither the ring library nor ML-KEM. -/

open Lean in
run_meta do
  let deps := (← getEnv).allImportedModuleNames.filter fun m =>
    (`Wychelean.Utils.PolyRing).isPrefixOf m || (`Wychelean.KEM).isPrefixOf m
  unless deps.isEmpty do
    throwError m!"the ML-DSA specification imports {deps.toList}"
