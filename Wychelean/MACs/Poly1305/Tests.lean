module

public import Wychelean.MACs.Poly1305.Tests.Rfc8439
public import Wychelean.MACs.Poly1305.Tests.Wycheproof

namespace Wychelean.MACs.Poly1305.Tests

/-- Known-answer tests. -/
public def suites : List RunTests.Suite := rfc8439 ++ [wycheproof]

end Wychelean.MACs.Poly1305.Tests
