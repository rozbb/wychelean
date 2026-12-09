module

public import Wychelean.Signatures.MLDSA.Tests.Arithmetic
public import Wychelean.Signatures.MLDSA.Tests.Axioms
public import Wychelean.Signatures.MLDSA.Tests.Guards
public import Wychelean.Signatures.MLDSA.Tests.Standalone
public import Wychelean.Signatures.MLDSA.Tests.Wycheproof

namespace Wychelean.Signatures.MLDSA.Tests

/-- Known-answer tests; `full` runs every supported Wycheproof case instead of a sample per
group. -/
public def suites (full := false) : List RunTests.Suite :=
  arithmeticSuite :: wycheproofSuites full

end Wychelean.Signatures.MLDSA.Tests
