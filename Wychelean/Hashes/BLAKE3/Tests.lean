module

public import Wychelean.Hashes.BLAKE3.Tests.C2SP
public import Wychelean.Hashes.BLAKE3.Tests.Official

namespace Wychelean.Hashes.BLAKE3.Tests

/-- Known-answer tests; `full` adds inputs longer than 10 KiB. -/
public def suites (full := false) : List RunTests.Suite := [c2sp, official full]

end Wychelean.Hashes.BLAKE3.Tests
