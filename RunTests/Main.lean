module

public import RunTests.Basic
public import Wychelean.BlockCiphers.Rijndael.Tests
public import Wychelean.DH.X25519.Tests
public import Wychelean.Hashes.BLAKE3.Tests
public import Wychelean.Hashes.SHA256.Tests
public import Wychelean.Hashes.SHA512.Tests
public import Wychelean.Hashes.SHA3.Tests
public import Wychelean.Hashes.TurboSHAKE.Tests
public import Wychelean.KEM.MLKEM.Tests
public import Wychelean.MACs.Poly1305.Tests
public import Wychelean.Signatures.MLDSA.Tests
public import Wychelean.Utils.PolyRing.Tests
public import Wychelean.Permutations.Keccak.Tests
public import Wychelean.StreamCiphers.ChaCha.Tests
public import Wychelean.Utils.Tests

/-!
# Test driver

Runs every specification's test suites. Each suite lives next to the specification it tests; adding
one means importing its module and listing it here.
Use `lake test -- --full` to add the BLAKE3 inputs longer than 10 KiB, the SHA3 and SHAKE
long-message and Monte Carlo vectors, the
TurboSHAKE vectors with 1.4 MB messages and the SHA-2 and AES Monte Carlo suites, and to run every
ML-KEM and ML-DSA Wycheproof case rather than a sample of each group.
-/

namespace RunTests

open Wychelean

def suites (full := false): List Suite :=
  [ Utils.Tests.suites,
    X25519.Tests.suites,
    Hashes.BLAKE3.Tests.suites full,
    Hashes.SHA256.Tests.suites full,
    Hashes.SHA512.Tests.suites full,
    Hashes.SHA3.Tests.suites full,
    Hashes.SHA3.Tests.shakeSuites full,
    Hashes.TurboSHAKE.Tests.suites full,
    KEM.MLKEM.Tests.suites full,
    MACs.Poly1305.Tests.suites,
    Signatures.MLDSA.Tests.suites full,
    Utils.PolyRing.Tests.suites,
    Permutations.Keccak.Tests.suites,
    BlockCiphers.Rijndael.Tests.suites full,
    StreamCiphers.ChaCha.Tests.suites ].flatten

end RunTests

public def main (args : List String): IO UInt32 := do
  let full := args.contains "--full"
  let only := match args with
    | ["--only", pat] | ["--full", "--only", pat] | ["--only", pat, "--full"] => some pat
    | _ => none
  unless args.isEmpty || args == ["--full"] || only.isSome do
    IO.eprintln "usage: lake test [-- --full] [-- --only <suite name substring>]"
    return 1
  try
    let suites := RunTests.suites full
    RunTests.runSuites (match only with
      | some pat => suites.filter fun s => (s.name.splitOn pat).length > 1
      | none => suites)
  catch e =>
    IO.eprintln s!"test setup failed: {e}"
    return 1
