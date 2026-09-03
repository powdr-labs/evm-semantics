module

public import EvmSemantics.Block

/-!
Shared EIP-4844 `fake_exponential` for the test runners.

The implementation now lives in the library as `Block.fakeExponential` —
the blob base fee is a consensus-level quantity the stateless block
verifier needs too, so keeping a copy here would have meant two. It was
once duplicated *per runner* and the copies drifted (two separate audits
flagged it); this module keeps the single name the runners already import,
and the regression pins for that drift sit next to the definition.
-/

public section

namespace TestSupport

/-- EIP-4844 `fake_exponential`; see `EvmSemantics.Block.fakeExponential`. -/
def fakeExponential (factor numerator denominator : Nat) : Nat :=
  EvmSemantics.Block.fakeExponential factor numerator denominator

end TestSupport
