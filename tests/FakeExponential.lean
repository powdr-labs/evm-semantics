module

public import EvmSemantics.Block

/-!
Shared EIP-4844 `fake_exponential` for the test runners.

The implementation lives in the library as `Block.fakeExponential` — the
blob base fee is a consensus-level quantity the stateless block verifier
needs too, so keeping it here would have meant a second copy. It used to
be duplicated *per runner* and the copies drifted: one stale variant
multiplied the accumulator by `numerator` only, without folding in the
`denominator · i` division, and so diverged badly for large inputs (two
separate audits flagged the drift). This module now just re-exports the
single definition under the name the runners already use, and keeps the
regression pins for that drift.
-/

public section

namespace TestSupport

/-- EIP-4844 `fake_exponential`; see `EvmSemantics.Block.fakeExponential`. -/
def fakeExponential (factor numerator denominator : Nat) : Nat :=
  EvmSemantics.Block.fakeExponential factor numerator denominator

-- Compile-time regression pins for the exact drift the audits flagged: the
-- stale variant returned 1 for `0x240000` excess blob gas at the Cancun
-- update fraction; the spec answer is 2. Zero excess must give the
-- `MIN_BLOB_BASE_FEE` of 1.
/-- info: 2 -/
#guard_msgs in
#eval fakeExponential 1 0x240000 3338477

/-- info: 1 -/
#guard_msgs in
#eval fakeExponential 1 0 3338477

end TestSupport
