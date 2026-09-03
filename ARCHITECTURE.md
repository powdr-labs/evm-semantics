# Architecture

How the **EvmSemantics** codebase is organized and what happens where. For the
operational quick-reference (commands, conventions, opcode-change checklist) see
`AGENTS.md`; for the conformance harness see `VMTESTS.md`. This document explains
the *structure* — the layers, the data flow of an execution step, and the
three-views-plus-soundness design at the heart of the project.

## The big idea

The project defines EVM execution **three times** and proves the executable
definition agrees with the relational one:

- **`Step`** — a `Prop`-valued small-step relation (the *specification*, the
  source of truth).
- **`Eval`** — a big-step relation built as the reflexive-transitive closure of
  `Step`, projected to a flat result.
- **`stepF`** — an `Except`-valued *executable* function shadowing `Step`
  opcode-by-opcode (the thing the demo and the test harness actually run).

`EVM/Equiv.lean` closes `stepF_sound : ¬ s.isDone → Step s (stepF s)` with no
`sorry`: `stepF` is total (in-frame exceptions fold into
`halt := .Exception e`), and *every* step it takes on a non-done state —
success or exception — is backed by a derivation in the relational spec
(the underlying `stepFE_sound` covers both the `.ok` and `.error`
outcomes of the `Except`-valued `stepFE`, with every `OutOfGas` site
bounded by the exact per-op `Gas.totalCost`).

`EVM/StepDeterminism.lean` closes the converse, `step_complete :
Step s s' → stepF s = s'`, making `Step` **deterministic**
(`step_deterministic`) and exactly the graph of `stepF` on non-done
states (`step_iff_stepF`). The per-constructor completeness cases live
in `EVM/StepComplete/`; the exception rules' priority premises
(`State.oogReach`/`underflowReach`/`staticReach` + `h_cap` overflow
guards in `EVM/Step.lean`) encode `stepF`'s check order, which is what
makes the reported exception kind unique.

`EVM/StepDeterminism.lean` is **proof-only**: nothing in the public API
depends on it, so `EvmSemantics.lean` does not re-export it — importing
~4.5k lines of proof term into every downstream olean would cost
consumers a lot and buy them nothing. It is instead a second glob root of
the `EvmSemantics` lib in `lakefile.toml`, which is what puts it in the
build graph at all. That entry is load-bearing: before it existed, Lake
owned no target containing the module, `lake build` skipped it silently,
and it went unnoticed that the Mathlib removal (#141) had broken it —
`le_trans`, `not_not` and `exacts` disappeared with Mathlib and Batteries'
tactic frontend, and the whole completeness layer stopped compiling
without any CI failing.

## What is proved, and what is only asserted

`Checks.lean` at the repository root names the headline theorems
(`Checks.roots`) and pins each one's exact axiom footprint with
`#guard_msgs in #print axioms`. It is its own Lake target, so an ordinary
`lake build` elaborates it; a `sorry` (`sorryAx`) or a new `axiom`
anywhere in a root's proof changes the printed message and fails the
build.

Read the roots' statements before their axiom lists. Every one relates
`Step` to `stepF` — two definitions that both live in this repository —
so what they establish is that the relational and executable views are
the same deterministic function. **No theorem here compares `Step` to the
Yellow Paper**, and none can, because the reference semantics is not
formalised in this repository. The claim "this is the EVM" rests instead
on the definitions themselves (`Step`'s constructors, `Gas.*`, `Decode`,
`Precompile`, `Tx.execute` — asserted, read by a human against the YP and
the EIPs) and on the differential conformance suites below. `Checks.lean`
spells that division out; keeping it visible is the point of the file.

## Module layers

Modules form a clean dependency stack — foundation → state → machine → EVM core
→ semantics → executables. Everything is re-exported through the root
`EvmSemantics.lean`.

```mermaid
graph TD
    subgraph Foundation
        UInt256["Data/UInt256.lean<br/>256-bit modular words,<br/>arith · bitwise · expFast"]
    end

    subgraph "State (world + frame pieces)"
        Account["State/Account.lean<br/>AccountAddress=Fin 2^160,<br/>Storage · Account · AccountMap<br/>(function-backed maps)"]
        BlockHeader["State/BlockHeader.lean<br/>BlockHeader (block context)"]
        ExecEnv["State/ExecutionEnv.lean<br/>ExecutionEnv I<br/>(code · calldata · origin · header)"]
        Substate["State/Substate.lean<br/>Substate A<br/>(logs · accessed sets · refunds)"]
    end

    subgraph Machine
        MachineState["Machine/MachineState.lean<br/>MachineState μ<br/>(gas · memory · returnData),<br/>mload/mstore/mcopy · memCost"]
        SharedState["Machine/SharedState.lean<br/>SharedState = μ + world<br/>(accountMap · substate · env)"]
    end

    subgraph "EVM core"
        Operation["EVM/Operation.lean<br/>Operation ADT (grouped)<br/>+ match_pattern abbrevs"]
        Exception["EVM/Exception.lean<br/>ExecutionException"]
        State["EVM/State.lean<br/>EVM.State = SharedState<br/>+ pc · stack · halt"]
        Decode["EVM/Decode.lean<br/>byte → Operation + immediate<br/>(end-of-code ⇒ STOP)"]
        Gas["EVM/Gas.lean<br/>Gas.baseCost : Fork → Operation → Nat"]
        Halted["EVM/Halted.lean<br/>ExecutionResult<br/>+ State.toResult"]
    end

    subgraph "Semantics (three views + proof)"
        Step["EVM/Step.lean<br/>Step wrapper (small-step Prop)<br/>StepRunning opcode rules · StepReturn resume rules"]
        BigStep["EVM/BigStep.lean<br/>Steps (rtc) · Eval (big-step)"]
        StepF["EVM/StepF.lean<br/>stepF executable shadow<br/>+ 14 per-group helpers"]
        Precompile["EVM/Precompile.lean<br/>YP §9 dispatch (0x04 identity)"]
        Equiv["EVM/Equiv.lean<br/>stepF_sound (no sorry)<br/>+ 14 helper lemmas"]
    end

    subgraph Executables
        Main["Main.lean<br/>demo: run = fuel loop over stepF"]
        VMRunner["tests/VMRunner.lean (exe vmtests)<br/>JSON harness + fuel loop"]
    end

    UInt256 --> Account & BlockHeader & ExecEnv & Substate & MachineState
    Account --> BlockHeader & ExecEnv & Substate & SharedState
    BlockHeader --> ExecEnv
    ExecEnv --> SharedState
    Substate --> SharedState
    MachineState --> SharedState
    SharedState --> State
    UInt256 --> State
    Exception --> State
    Operation --> Decode & Gas
    UInt256 --> Decode
    State --> Step
    Decode --> Step
    Gas --> Step
    State --> Halted
    Step --> BigStep & StepF
    Halted --> BigStep
    Step --> Equiv
    StepF --> Equiv
    BigStep --> Equiv
    Precompile --> Step & StepF
    Step -.->|re-export| Main
    StepF --> Main & VMRunner
```

### What each module owns

**Foundation**
- **`Data/UInt256.lean`** — the 256-bit word `UInt256` (a wrapper over
  `Fin (2^256)`) with modular `add/sub/mul/div/mod/addMod/mulMod`, bitwise
  `land/lor/xor/lnot/shiftLeft/shiftRight`, and two exponentiations: `exp`
  (the clean `a^b % 2^256` *spec*, used by `Step`) and `expFast` (modular
  fast-exponentiation, used by `stepF`), with `expFast_eq_exp` proving them
  equal. There is **no separate `Stack` module** — the operand stack is just
  `List UInt256`.

**State (world + per-frame pieces)** — all maps are *functions*, not hash maps,
trading enumerability for clean algebraic reasoning (`Function.update`, `simp`):
- **`Account.lean`** — `AccountAddress = Fin (2^160)`, `Storage = UInt256 →
  UInt256`, the `Account` record, and `AccountMap = AccountAddress → Account`,
  each with `get`/`set` and `@[simp]` get-set lemmas.
- **`BlockHeader.lean`** — the block-context fields BLOCK opcodes read.
- **`ExecutionEnv.lean`** — the immutable per-frame environment `I` (code,
  calldata, origin/caller/address, value, gas price, header, depth,
  `permitStateMutation` for static-call detection).
- **`Substate.lean`** — the accrued substate `A`: `LogSeries`, accessed-account
  and accessed-storage-key sets (`AddressSet`/`StorageKeySet`, also functions to
  `Prop`), and refund counter.

**Machine**
- **`MachineState.lean`** — the machine state `μ`: `gasAvailable`, `memory`
  (a `ByteArray`), `activeWords`, `returnData`, `hReturn`. Owns memory access
  (`mload`/`mstore`/`mstore8`/`mcopy`, `readPadded` with zero-padding) and the
  Yellow-Paper quadratic memory-cost machinery (`memCost`,
  `memExpansionDelta`).
- **`SharedState.lean`** — bundles `MachineState` with the world (`accountMap`,
  `substate`, `executionEnv`) via `extends`.

**EVM core**
- **`Operation.lean`** — the `Operation` ADT, deliberately *grouped* into
  sub-inductives (`StopArithOps`, `CompareBitwiseOps`, `KeccakOps`, `EnvOps`,
  `BlockOps`, `StackMemFlowOps`, `SystemOps`) and structs (`PushOp`, `DupOp`,
  `SwapOp`, `DupNOp`, `SwapNOp`, `ExchangeOp`, `LogOp`). `@[match_pattern]`
  abbrevs (`STOP`, `ADD`, …) let the rest of the code name flat opcodes while
  the grouping lets `stepF`/`Step`/`Equiv` dispatch per-group. EIP-8024
  `DUPN`/`SWAPN`/`EXCHANGE` live here.
- **`Exception.lean`** — `ExecutionException` (stack underflow/overflow, OOG,
  invalid jump, static-mode violation, …).
- **`State.lean`** — `EVM.State` extends `SharedState` with `pc`, `stack :
  List UInt256`, `execLength`, `halt : HaltKind` (`Running | Success |
  Returned | Reverted | Exception e`), and the call-frame stack. The
  spec-side rules use a flat `{ s with ... }` record-update post-state
  (every field the opcode touches is named directly), so `State` itself
  carries no `consumeGas` / `replaceStackAndIncrPC` helpers — those live
  in `StepF.lean`, where the executable shadow charges gas in chained
  form.
- **`Decode.lean`** — `opcodeOf : UInt8 → Option Operation` and `decodeAt :
  ByteArray → pc → Option (Operation × Option (UInt256 × Nat))` returning the
  operation plus any PUSH immediate (value + width). Reading past code end
  decodes as `STOP` (Yellow-Paper zero-padding). Also `isValidJumpDest :
  ByteArray → Nat → Bool` — the push-data-aware jumpdest analysis used by
  JUMP/JUMPI: scans the code from pc 0, skipping each opcode's immediate
  bytes, and accepts `target` only when it is reached as an instruction
  boundary *and* `code[target] = 0x5b`.
- **`Gas.lean`** — `Gas.baseCost : Fork → Operation → Nat`, the *static*
  per-opcode fee parameterised by the hard fork (`Constantinople` /
  `Cancun`). Alongside, several **dynamic cost** helpers (also fork-aware
  where it matters):
  - `Gas.sstoreCost fork original current new` — pre-EIP-1283 (Constantinople)
    or EIP-2200 net-metered (Cancun);
  - `Gas.copyWordCost size` — `3 · ⌈size/32⌉` for all five copy opcodes;
  - `Gas.keccakWordCost size` — `6 · ⌈size/32⌉` for KECCAK256;
  - `Gas.logDataCost size` — `8 · size` for LOG;
  - `Gas.expByteCost fork exponent` — Frontier (10) or post-Spurious-Dragon
    (50) per exponent byte;
  - `Gas.sstoreSentry fork gas` — the EIP-2200 stipend (≤ 2300 → OOG) for
    Cancun only;
  - `Gas.callSurcharge valueNZ calleeEmpty` — the CALL value/new-account
    surcharge (`9000` if value ≠ 0, `+25000` if calling an empty account);
    CALLCODE passes `calleeEmpty = false` since it never creates an
    account (the code is borrowed; the storage stays with the caller);
  - `Gas.allButOneSixtyFourth gas` — EIP-150 forwarding cap (`gas - gas/64`).
  Memory expansion gas is charged separately by `stepF.chargeMem` /
  `chargeMem2`. The only remaining dynamic costs we don't yet model are
  the EIP-2929 cold/warm split on `BALANCE` / `EXTCODESIZE` / `EXTCODECOPY` /
  `EXTCODEHASH` (these are stubbed at `1` / `100` with a `TODO` comment
  pending an `accessedAccounts` set in `Substate`) and the out-of-scope
  cold/warm split family and the CALL-family dynamic surcharge. The
  legacy ethereum/tests corpus uses Frontier rules for SELFDESTRUCT
  (cost 0, no `G_newaccount` surcharge) — same convention as our
  Frontier-rate SLOAD = 50 and EXP per-byte = 10 — so on the
  `Constantinople` fork `Gas.baseCost .SELFDESTRUCT = 0` and
  `Gas.selfDestructSurcharge .Constantinople _ _ = 0`. Modern values
  (5000 + 25000) live on `Cancun`.
  Every VMTests test runs with its declared `exec.gas` budget; the
  remaining-`gas` value is compared against the corpus whenever a `post`
  block is present. See `VMTESTS.md` for the breakdown.
- **`Halted.lean`** — `ExecutionResult` and `State.toResult`, projecting a
  halted `State` into the flat success/returned/reverted/exception sum.
- **`Fork.lean`** — `inductive Fork = Constantinople | Cancun`; the active
  fork is carried on `ExecutionEnv.fork` and threaded through `Gas.baseCost` /
  `Gas.sstoreCost` / `Gas.expByteCost`.

**Crypto** (`EvmSemantics/Crypto/`)
- **`Keccak256.lean`** — a self-contained implementation of the original
  Keccak hash function (the variant Ethereum uses, delimiter `0x01`, not
  NIST SHA-3's `0x06`): the Keccak-f[1600] permutation (state = 25 ×
  64-bit lanes, 24 rounds of θ-ρ-π-χ-ι), the sponge driver specialised to
  Keccak-256 (rate 1088 bits, capacity 512 bits, 256-bit output), and a
  `keccak256Impl : ByteArray → UInt256` that packs the 32-byte digest
  big-endian. The file then declares `opaque keccak256 : ByteArray →
  UInt256` wired to `keccak256Impl` via `@[implemented_by]`. The
  relational `Step` rules see only the opaque signature, so soundness is
  independent of the hash; the executable `stepF` runs the real thing.

  **Trust boundary.** The `@[implemented_by]` bridge is part of the
  trusted computing base: the kernel never checks that `keccak256Impl`
  equals the opaque `keccak256` symbol, so the soundness theorems are
  internally consistent whatever the implementation computes, and a bug
  in `keccak256Impl` would change executable behaviour (and conformance
  results) without any theorem noticing. The compensating controls are
  differential: `keccak_test` pins known Ethereum vectors, and every
  conformance suite exercises the hash against corpus-recorded state
  roots and CREATE2 addresses. The same caveat applies to the rest of
  the `Crypto/` stack — all of it is spec code trusted at the
  executable layer, validated by tests rather than proofs.

**Semantics** — see the next two sections.

**Executables**
- **`Main.lean`** — `initState` + a `partial def run` fuel loop over `stepF`;
  the demo runs `PUSH1 5; PUSH1 3; ADD; STOP`.
- **`tests/VMRunner.lean`** (exe `vmtests`) — the conformance harness; see below.
- **`tests/KeccakTest.lean`** (exe `keccak_test`) — differential check that our
  `Keccak256` agrees with well-known Ethereum hash vectors (empty input,
  `"abc"`, the ERC-20 `transfer(address,uint256)` selector).

## Data flow of one execution step

`stepF` (and the relation `Step` it shadows) turn one running `State` into the
next; the surrounding `run` loop owns the halt guard, since `stepF` itself just
errors on an already-halted state. The flow of one `run` iteration:

```mermaid
flowchart TD
    Start([run iteration: State s]) --> Halt{s.halt = Running?}
    Halt -->|no| Done([run returns s; loop ends])
    Halt -->|yes| Dec["stepF s → decodeAt code pc<br/>(Decode.lean)"]
    Dec -->|"none: unassigned byte"| Invalid["error InvalidInstruction"]
    Dec -->|"some (op, imm)<br/>(past code end ⇒ STOP)"| GasChk{"Gas.baseCost fork op<br/>≤ gasAvailable?"}
    GasChk -->|no| OOG["error OutOfGas"]
    GasChk -->|yes| Consume["consumeGas<br/>(proof-carrying)"]
    Consume --> Dispatch{"dispatch on<br/>Operation group"}
    Dispatch --> H1["stopArith"]
    Dispatch --> H2["compBit"]
    Dispatch --> H3["env / block"]
    Dispatch --> H4["stackMemFlow<br/>(mem · storage · jumps)"]
    Dispatch --> H5["push/dup/swap/<br/>dupN/swapN/exchange"]
    Dispatch --> H6["log · keccak · system"]
    H1 & H2 & H3 & H4 & H5 & H6 --> Outcome{stack/mem ok?}
    Outcome -->|underflow / bad jump / etc.| Err["error ExecutionException"]
    Outcome -->|ok| Next["ok s' :<br/>new stack/pc/mem/halt"]
```

The dispatch arms map one-to-one to the `stepF.*` helpers in `StepF.lean`
(`stopArith`, `compBit`, `keccak`, `env`, `block`, `stackMemFlow`, `push`,
`dup`, `swap`, `dupN`, `swapN`, `exchange`, `log`, `system`) — and one-to-one to
the soundness lemmas in `Equiv.lean`. The halting opcodes are ordinary `ok s'`
outcomes that set `s'.halt` (STOP ⇒ `Success` in `stopArith`; RETURN/REVERT ⇒
`Returned`/`Reverted` in `system`) — including the implicit STOP from running
off the end of the code. Neither `stepF` nor `Step` loops on its own; iteration
to a halt is the `run` fuel loop in each executable, which is also what skips
already-halted states — `stepF` called directly on a non-`Running` state just
returns `.error .InvalidInstruction`.

## Call frames

All four inter-contract opcodes — `CALL`, `CALLCODE`, `DELEGATECALL`, and
`STATICCALL` — are implemented. They live in `stepF.system`'s matching
arms with `StepRunning.call` / `callFail` / `callStatic`, `callcode` /
`callcodeFail`, `delegatecall` / `delegatecallFail`, and `staticcall` /
`staticcallFail` constructors, all wrapped by `Step.running` in the
combined relation. The four kinds share a common skeleton (see the
`CallKind` enum + `State.calleeEnvFor` / `State.enterCallFor` helpers in
`State.lean`); per-kind differences are isolated to the `calleeCodeOwner`
/ `calleeSource` / `calleeWeiValue` / `calleePermit` / `transfersValue`
projections. Call-frame state is kept on a
per-`State` `callStack : List Frame` (defined in `State.lean`): each `Frame`
snapshots the caller's `pc`, `stack`, `gasAvailable`, `activeWords`, `memory`,
`returnData`, `executionEnv`, the `retOffset`/`retSize` window the caller
asked for, and the world snapshot (`snapAccountMap`, `snapSubstate`) used to
roll back on revert / exception.

The `CALL` arm fires in this order:

1. **Static-mode check** — if `¬ permitStateMutation ∧ value ≠ 0`, halt with
   `.StaticModeViolation` (mirrored by `StepRunning.callStatic`). Zero-value
   CALLs remain permitted in static frames.
2. **Memory expansion** — `chargeMem2` for the union of the args range and
   the return range.
3. **Surcharge** — `Gas.callSurcharge` (9000 if value ≠ 0; +25000 if calling
   an empty account).
4. **Depth/balance pre-check** — if `depth ≥ 1024 ∨ caller.balance < value`,
   the call is *not taken*: push `0`, clear `returnData`, advance PC, keep
   the unspent forwarded gas. (`StepRunning.callFail`.)
5. **63/64 forwarding** — `Gas.allButOneSixtyFourth` caps the gas the callee
   receives; the value stipend is added for non-zero-value calls.
6. **Enter callee** — `State.enterCall` snapshots the caller frame onto
   `callStack`, transfers `value`, installs the callee env, and clears
   `memory` / `returnData` / `hReturn`.

The `CALLCODE` arm runs the same six-step pipeline with three differences:
(1) **no static-mode check** — the "transfer" is caller→caller and the
opcode is therefore not a state mutation at this site (state-mutating
opcodes inside the callee are still rejected because `permitStateMutation`
propagates); (2) **surcharge** passes `targetEmpty = false` — CALLCODE
never creates a new account; (3) **enter callee** passes the caller's own
`address` as the call target, so `enterCall`'s self-transfer is a balance
no-op and the callee's `address` stays the caller, while `calleeCode` is
read from the target account so the borrowed code is what executes.

`DELEGATECALL` and `STATICCALL` both pop *six* stack items (no `value`),
skip the surcharge entirely (`Gas.callSurcharge false false = 0`), perform
no balance / value transfer, and have no `*Static` constructor — they
cannot mutate value directly. They share the same pipeline (memory
expansion → depth-limit pre-check → 63/64 forwarding → `enterCallFor`):
* `DELEGATECALL` sets `CallKind.DelegateCall`: the callee inherits the
  caller's `caller` (msg.sender) and `weiValue` (CALLVALUE), runs in the
  caller's storage context, executes the target's code.
* `STATICCALL` sets `CallKind.StaticCall`: the callee runs in the
  target's context (address = target) but with `permitStateMutation`
  forced to `false`, so any state-mutating opcode in the new frame is
  rejected. `CALLVALUE` is forced to `0`.

## Precompiled contracts

YP §9 reserves addresses `0x01..0x09` for *precompiles*: native operations
the EVM invokes in place of stored bytecode. The dispatcher lives in
`EvmSemantics.EVM.Precompile.run : AccountAddress → ByteArray → Nat →
Result` and returns one of three outcomes — `.success output gasUsed`,
`.outOfGas`, or `.notAPrecompile` (target isn't in the modelled set, fall
through to the normal `enterCall` path). Currently implemented:
**0x04 `identity`** (`runIdentity`, gas `15 + 3·⌈|input|/32⌉`). The other
eight arms (`0x01 ecrecover`, `0x02 sha256`, `0x03 ripemd160`, `0x05
modexp`, `0x06–0x09` BN254/BLAKE2F) are stubbed with explicit
`.notAPrecompile` so a call into them STOPs cleanly; adding a new
precompile is a two-line edit (`runFoo` + dispatch arm).

**Frame-entry layer.** The dispatch lives in *one* place — a single
arm at the top of `stepFE`'s running branch — rather than being
duplicated across the four CALL-family handlers. To make that single
arm correct for every entry path, each frame's `ExecutionEnv` carries a
`codeAddr` field: the *borrowed-from* address whose bytecode is
loaded into the frame.

- `CALL` / `STATICCALL` set `codeAddr = address = tgt`.
- `CALLCODE` / `DELEGATECALL` set `codeAddr = tgt`, but `address`
  stays the caller's (those two preserve the caller's storage /
  identity context). Without `codeAddr` a CALLCODE/DELEGATECALL into
  a precompile would be invisible to a check that only looked at
  `address`.
- `Tx.buildInitState` sets `codeAddr := tx.recipient` for the
  top-level frame, so a transaction *to* a precompile fires the
  dispatch on its very first step.
- A CREATE/CREATE2 init-code frame sets `codeAddr := newAddr` (the
  freshly-derived address; cannot collide with `0x01..0x09` in
  practice).

**The dispatch itself.** With `codeAddr` in place, `stepFE`'s running
branch is just:

```
match Precompile.run s.executionEnv.codeAddr s.executionEnv.calldata
                     s.gasAvailable with
| .success out gasUsed =>
    .ok { s with halt := .Returned, hReturn := out,
                 gasAvailable := s.gasAvailable - gasUsed }
| .outOfGas =>
    .ok { s with halt := .Exception .OutOfGas, hReturn := empty,
                 gasAvailable := 0 }
| .notAPrecompile =>
    /- fall through to the normal bytecode dispatch -/
```

On `.success` the frame is marked `.Returned`; the next iteration's
`resumeByHalt → resumeSuccess` copies `hReturn` into the caller's
return window and refunds unspent gas. On `.outOfGas` the frame is
marked `.Exception .OutOfGas`; `resumeByHalt → resumeException` rolls
the world back via the frame's snapshot (undoing the value transfer
the surrounding CALL applied) and pushes `0`. On `.notAPrecompile`
(any address not in the implemented set, including non-precompiles)
the normal bytecode dispatch runs as before.

**Spec side.** The dispatch lives at the `Step` layer (not inside
`StepRunning`), as **three top-level constructors**:

* `Step.running` — the bytecode arm. Carries `s.halt = .Running`
  *and* an explicit gate
  `Precompile.isPrecompile s.executionEnv.fork s.executionEnv.codeAddr
  = false` so a precompile-frame state can never derive a bytecode
  transition.
* `Step.precompileSuccess` / `Step.precompileOog` — the precompile
  arms. Each takes `s.halt = .Running` plus a positive
  `Precompile.isPrecompile … = true` witness plus a
  `Precompile.run … h_isPrec = .success/.outOfGas …` outcome witness.
  Note that `Precompile.run` itself takes the `isPrecompile` proof as
  a precondition — it has no `.notAPrecompile` arm, because the
  precondition rules that case out by construction.

The gate is what gives the relation **exclusivity** between the two
sides: without it `Step` would over-derive (e.g. a precompile address
has empty bytecode that decodes to `STOP`, so `StepRunning.stop`
would also fire alongside `Step.precompileSuccess`). With the gate,
exactly one of the three arms is derivable for any running state.
The Bool predicate `Precompile.isPrecompile : Fork → AccountAddress
→ Bool` is the single source of truth for "is this address a
precompile we model?" — used by `Step.running`, the precompile
arms, *and* `stepFE`'s dispatch, so the three stay in lockstep by
referencing the same definition.

The four CALL-family `StepRunning` constructors (`call`, `callcode`,
`delegatecall`, `staticcall`) are unchanged: they push the frame the
usual way, and the next small step fires either the precompile arm
or the bytecode arm depending on the new frame's `codeAddr`. This is
the user-suggested factoring — an intermediate layer between the
caller's execution step and the callee's first step — and it
collapses what would have been eight op-specific precompile
constructors into two generic ones.

The proof of `stepFE_sound` adds a single `split at h` on
`Precompile.run` at the top of the running branch, dispatching the
three arms to the two precompile rules and (for `.notAPrecompile`)
to the existing per-operation logic — passing the
`.notAPrecompile` witness as `Step.running`'s gate premise.
**`Tx.execute` needs no precompile special-case at all** — the
generic frame-entry rule handles tx-to-precompile transactions on
the first step of the `stepF` loop.

## SELFDESTRUCT

`SELFDESTRUCT` lives in `stepF.system .SELFDESTRUCT` with matching
`StepRunning.selfDestruct` / `StepRunning.selfDestructStatic`
constructors. It pops the beneficiary address, rejects under
`permitStateMutation = false`, charges base `G_selfdestruct = 5000`
plus the `Gas.selfDestructSurcharge` (25000 iff the beneficiary is
empty *and* self has non-zero balance), then calls
`State.selfDestructTo`. That helper credits the beneficiary with
self's balance and zeroes self's balance in *credit-then-debit* order
(not `AccountMap.transfer`'s set-then-set, which would net-cancel a
self-beneficiary's update and leave the balance unchanged instead of
burning it). It also marks `self` in `Substate.selfDestructSet` and
adds `R_selfdestruct = 24000` to the refund counter on Constantinople
(`0` on Cancun pending EIP-6780). The frame halts with `.Success`. The
account is *not* deleted at this site — pre-Cancun semantics defer
deletion to end-of-transaction; for our single-tx test corpora the
post-state comparison only enumerates accounts listed in the test's
`post`, so leaving the self-destructed account's storage/code in place
is observably equivalent to immediate deletion.

## CREATE / CREATE2

`CREATE` and `CREATE2` open an *init-code* sub-frame whose `address`
is the freshly-derived `newAddr` and whose `code` is the init bytes
read from caller memory. The frame is marked on the call stack by a
new field `Frame.createAddr : Option AccountAddress` (`none` for CALL
frames, `some addr` for CREATE frames), and `State.resumeByHalt`
routes the child halt through one of three new CREATE-specific resume
helpers — `resumeCreateSuccess` (deploy `hReturn` as `addr`'s code,
charging `G_codedeposit = 200 · |code|` from the child's remaining gas;
if unaffordable, treat as exception and roll back),
`resumeCreateRevert` (rollback, push `0`, keep `hReturn` as
returnData), and `resumeCreateException` (rollback, push `0`, refund
nothing). The pushed value on success is `addr.toUInt256`, not the
CALL-family `1`/`0` flag.

Address derivation:

* **CREATE:** `keccak256(rlp([sender, sender.nonce]))[12:]`. The RLP
  encoder lives in `EvmSemantics/Data/Rlp.lean` and only handles the
  `[20-byte address, uint nonce]` shape (short-string + short-list
  paths only; the `>55 byte` length-of-length prefixes are not
  reachable here since the encoded list is ≤ 30 bytes).
* **CREATE2:** `keccak256(0xff || sender(20) || salt(32) ||
  keccak256(initcode)(32))[12:]`. CREATE2 additionally pays
  `Gas.create2HashCost size = 6 · ⌈size/32⌉` for the init-code keccak.

The pre-frame pipeline (memory expansion → depth/balance pre-check →
63/64 forwarding → `State.enterCreate`) bumps the caller's nonce by 1
*before* installing the child frame (the address derivation has
already used the pre-bump nonce); transfers `value` to the new
account; sets the new account's nonce to `1` (EIP-161 "exists" marker
so the account isn't `isEmpty`). On `Frame.snapAccountMap` rollback,
both the nonce bump and the value transfer are undone.

**Address-collision detection** uses a `Bool`-valued helper
`Account.isContract` (= `code.size != 0 || nonce.toNat != 0`,
stricter than `Account.isEmpty` because balance is excluded — per the
Yellow Paper a pre-funded address with no code and `nonce = 0` is
still a valid creation target). The CREATE / CREATE2 arms dispatch
via `match … .isContract with | true => … | false => …`; on
`true` the caller's nonce is still bumped, `0` is pushed, and no
transfer or frame entry occurs (forwarded gas is also not spent). The
discriminator is `Bool` rather than `Prop` so the Equiv-proof's
`split at h` produces clean `true`/`false` cases instead of going
through a `Decidable` instance for `ByteArray.size = 0` that the
elaborator normalises to `ByteArray = ByteArray.empty` — that
normalisation tangle is what blocked the first attempt.

When the callee halts the *active frame's* `halt` becomes non-`Running` but
`callStack` is still non-empty — `stepF`'s halt arm calls `State.resumeByHalt`
to dispatch on the callee's halt kind:

CALL-family frames (`Frame.createAddr = none`):

| callee `halt` | rule              | flag | return data        | world         |
|---------------|-------------------|:----:|--------------------|---------------|
| `.Success`    | `resumeSuccess`   | `1`  | `child.hReturn`    | keep child's  |
| `.Returned`   | `resumeSuccess`   | `1`  | `child.hReturn`    | keep child's  |
| `.Reverted`   | `resumeRevert`    | `0`  | `child.hReturn`    | snapshot      |
| `.Exception _`| `resumeException` | `0`  | `∅`                | snapshot      |

CREATE-family frames (`Frame.createAddr = some addr`):

| callee `halt` | rule                     | pushed     | return data     | world after                                                       |
|---------------|--------------------------|:----------:|-----------------|-------------------------------------------------------------------|
| `.Success`    | `resumeCreateSuccess`    | `addr`     | `∅`             | child + `addr.code := hReturn` (if `200·|code| ≤ child gas`)      |
| `.Returned`   | `resumeCreateSuccess`    | `addr`     | `∅`             | child + `addr.code := hReturn` (if affordable; else: rollback)    |
| `.Reverted`   | `resumeCreateRevert`     | `0`        | `child.hReturn` | snapshot                                                          |
| `.Exception _`| `resumeCreateException`  | `0`        | `∅`             | snapshot                                                          |

`State.writeReturn` copies `min(retSize, hReturn.size)` bytes back into the
caller's memory — and short-circuits when that count is `0`, so a CALL with
`retSize = 0` and a huge `retOffset` does *not* allocate memory.

An in-frame `Except.error` from `stepF` is treated as a callee-side exception
when `callStack ≠ []`: the `run` loops in `Main.lean`, `tests/VMRunner.lean`, and
`tests/StateTestRunner.lean` all convert it to `{ s with halt := .Exception e }`
and re-enter `stepF` so `resumeException` fires. Only a top-frame error
(`callStack = []`) propagates as a top-level abort.

## The three views and the soundness bridge

```mermaid
flowchart LR
    subgraph "Specification (Prop)"
        Step["Step s s'<br/>small-step relation<br/>EVM/Step.lean"]
        Eval["Eval s result<br/>big-step = rtc of Step<br/>EVM/BigStep.lean"]
        Step -->|"Steps = refl-trans closure,<br/>then toResult"| Eval
    end
    subgraph "Executable (Except)"
        StepF["stepF s : Except _ State<br/>EVM/StepF.lean"]
        Run["run = fuel loop<br/>Main.lean · tests/VMRunner.lean"]
        StepF --> Run
    end
    StepF -.->|"stepF_sound:<br/>¬ s.isDone → Step s (stepF s)<br/>EVM/Equiv.lean (no sorry)"| Step
```

- **`Step`** (`EVM/Step.lean`) — a thin two-constructor wrapper around
  the actual per-opcode relation. `Step.running` guards a `StepRunning`
  derivation with `s.halt = .Running`; `Step.returning` wraps a
  `StepReturn` (each of whose constructors pins a concrete non-`Running`
  halt kind and a non-empty `callStack`). Splitting the running
  precondition out onto the wrapper is what lets the ~90 `StepRunning`
  constructors omit `h_running` entirely.
  - `StepRunning` carries the per-opcode logic. Each success
    constructor names its premises explicitly. The typical shape is
    `h_op : s.decodedOp = some .X` (where `s.decodedOp : Option
    Operation` is the op-only projection of `s.decoded`), `h_gas` (a
    `Nat` `≤` against the bundled `Gas.<op>Total s ...` total —
    `Gas.<op>Total` packs the static base, memory-expansion delta, and
    any per-word / per-byte dynamic cost into a single `Nat` so the
    same identifier appears on both sides of the rule), and an
    `h_stack` shape — but it varies: `stop` carries no `h_gas`/`h_stack`
    and stackless reads omit `h_stack`. `pushN` is the one success rule
    that uses the full `s.decoded`, because it consumes the PUSH
    immediate. The post-state is a flat `{ s with ... }` record update;
    no chained `consumeGas`/`replaceStackAndIncrPC` calls on the
    relational side.
  - `StepReturn` has the three `callReturn*` resume rules.
  - In `StepF.lean`, the executable shadow charges dynamic gas in
    chained form via `consumeGas` (which takes the gas-sufficiency
    proof as an argument so the saturating subtraction is provably
    safe). The bundled `Gas.<op>Total` of the relational rule equals
    the chained `stepF` form by `Nat.sub_add_eq`; the soundness proof
    in `Equiv.lean` bridges between them with `simp` + `grind`.
    `keccak256` is declared
    `opaque` in `Crypto/Keccak256.lean` (so the relational rules are
    independent of any particular hash); the executable evaluator runs
    the real Keccak-256 thanks to a sibling
    `@[implemented_by keccak256Impl]` attribute that points at the
    self-contained implementation in `Crypto/Keccak256.lean`. *Done*
    states (halted with empty call stack) have no successors under
    `Step` (`Step.not_from_done`).
- **`Eval`** (`EVM/BigStep.lean`) — `Steps` is the reflexive-transitive closure;
  `Eval s r` holds when `Steps` reaches a halted state whose `toResult` is `r`.
- **`stepF`** (`EVM/StepF.lean`) — the same opcode logic as a total `Except`
  function, factored into the per-group helpers. `popN`/`popN_correct` recover
  list witnesses (used by `log`); `chargeMem`/`chargeMem2` apply memory-expansion
  gas so a huge offset hits `OutOfGas` before any allocation.
- **`Equiv`** (`EVM/Equiv.lean`) — the bridge. 14 per-helper lemmas
  (`stopArith_sound`, …) each invert a helper's `match` and either apply the
  matching `Step` constructor or derive a contradiction from a `.ok` hypothesis
  on an `.error` path; the headline `stepF_sound` splits on
  halt/decode/gas/operation and dispatches to them. Also exports
  `Eval.halted_inv`.

## The conformance harnesses

Eight runner executables exercise `stepF` / `run` (and the data-structure
layers under them) against external corpora, each gated in CI by a committed
`.github/<suite>-expected-failures.txt` baseline:
`vmtests` (legacy VMTests), `statetests` (legacy curated GeneralStateTests,
**gating**), `gstatetests` (modern `ethereum/tests` GeneralStateTests + EEST
Osaka `state_tests` + the EEST static/historical `state_tests`), `txtests`
(TransactionTests + EEST `transaction_tests`,
decode/validate only), `blockchaintests` (EEST `blockchain_tests`, full
chain execution), `blockchaintests_engine` (EEST `blockchain_tests_engine`
— the same chains delivered as Engine-API `newPayload` envelopes, decoding
raw-RLP txs with ECDSA sender + EIP-7702 authority recovery and reusing the
`blockchaintests` execution core), `rlptests` (`ethereum/tests` RLPTests —
direct conformance for the RLP codec, including canonical-decode rejection of
the invalid vectors), and `trietests` (`ethereum/tests` TrieTests — direct
conformance for the MPT root hash, plain and secure variants). As of the
committed baselines all suites are
**clean** — zero correctness fails, zero crashes; the only non-passing entries
are 7 report-only VMTests incons, 2 `*_walltimeout` perf incons in each of the
two blockchain suites and the EEST static suite (same two tests), and 1
out-of-scope trie-iterator incon. See `VMTESTS.md` for the full status
table and per-suite details.

The `vmtests` executable runs the legacy ethereum/tests **VMTests** corpus
against `stepF` via its `run` fuel loop (cap `2_000_000`):

1. **Parse** a test JSON → build the initial `State` (`buildStateWith` /
   `mkAccount`, hex helpers).
2. **Run** every test through `stepF` with the test's declared
   `exec.gas` budget — there is no pre-scan or skip filter. The four
   call-family opcodes (`CALL` / `CALLCODE` / `DELEGATECALL` /
   `STATICCALL`) are implemented in the evaluator; the separate
   `statetests` exe (`tests/StateTestRunner.lean`) exercises them
   against a curated 47-dir subset of the BlockchainTests
   GeneralStateTests (see `VMTESTS.md` for the list).
3. **Run** to a halt, then **compare** (`cmpAccounts`) storage, return-data,
   balance, and nonce against the expected post-state, producing an `Outcome`
   (`pass` / `fail` / `skip` / `incon` / `crash`).
4. **Aggregate** into a `Tally`. `runDir` fans the files out across in-process
   Lean `Task` workers (`IO.asTask`, `-j` / `VMTESTS_JOBS`, default 8) — there is
   **no subprocess isolation**, so a worker that throws is one `crash` but a hard
   panic aborts the whole run; `--file` mode runs a single test in its own
   process for manual isolation.

CI runs the full suite non-gating against
`.github/vmtests-expected-failures.txt`. See `VMTESTS.md` for results, gas-mode
details, and the known evaluator gaps the suite surfaces.

## The stateless block verifier

`stateless` (`Stateless.lean` → `EvmSemantics/Stateless/`) is a second kind of
driver: not a conformance harness over fixtures, but a *block verifier* that
consumes the same witness openvm-eth's zkVM guest does — a mainnet block, the
ancestor headers, the partial state and storage tries, and the touched
accounts' bytecodes — and reproduces the block hash.

```
witness file ──▶ Stateless.Input.decode      (bincode wire format)
             ──▶ WitnessTrie.decode          (partial MPT + root check)
             ──▶ Block.Tx.sender             (ECDSA recovery per tx)
             ──▶ Tx.execute per transaction  (the semantics proper)
             ──▶ WitnessTrie.insert/delete   (post-state root)
             ──▶ Block.Header.hash           (the verifier's output)
```

Three pieces are new machinery rather than harness glue, and are library
modules for that reason:

- **`Data/WitnessTrie.lean`** — the *partial* trie. `Data/Mpt.lean` builds a
  trie from a complete key→value list, which is right for the transactions,
  receipts and withdrawals roots but cannot represent a state trie whose
  untouched subtries are only known by hash. `WitnessTrie` adds the `digest`
  node, openvm-eth's pre-order node-stream decoder (each node's reference
  checked against the one its parent embedded), incremental insert/delete, and
  a per-node reference cache so the post-block rehash only touches changed
  paths. `witnesstrietests` differentially tests it against `Data/Mpt.lean`.
- **`Block.lean`** — the consensus block layer: the full header, the five
  EIP-2718 transaction envelopes, withdrawals, receipts and the logs bloom,
  with the RLP encodings that define the block hash and the four roots a block
  commits to, plus EIP-155/2718/7702 signing payloads and sender recovery.
- **`Stateless/Verify.lean`** — the state transition itself: pre-state and
  ancestor-chain verification, the block-level system calls (EIP-4788,
  EIP-2935, EIP-7002, EIP-7251), withdrawals, the post-state diff applied back
  to the tries, and every commitment the header makes about execution —
  transactions root, ommers hash, withdrawals root, blob gas, gas used,
  receipts root, logs bloom, the EIP-7685 requests hash and the state root.

### Resolving a witness with no key preimages

The one structural mismatch with the rest of the codebase: a witness keys
state by `keccak256(address)` and `keccak256(slot)` and carries no preimages —
openvm-eth's guest never needs them because it hashes the address it is
already holding at each read. `AccountMap` is a *total map from
`AccountAddress`*, so it has to be populated before execution starts, and the
hashes cannot be inverted to enumerate what to populate it with.

`Tx.run` therefore takes an optional `resolve : State → State` hook (`id` for
every other driver), applied before each step. The verifier passes a resolver
that fills in exactly what the next step is about to read, determined two ways:

- **Structurally**, from the opcode and the stack — the address operand of
  `BALANCE`/`EXTCODE*`/the call family/`SELFDESTRUCT`, the slot operand of
  `SLOAD`/`SSTORE`. This is what makes it correct rather than usually-right: a
  `CALL` whose target is unresolved is charged the 25000-gas `G_newaccount`
  surcharge it does not owe, runs out of gas *while computing its own cost*,
  and never reaches the point where it would record the address it wanted.
- **By trial-stepping** — run `stepF`, look at what the step warmed (EIP-2929
  prices reads by warmth, so the bookkeeping is already there), resolve
  anything missing and repeat, since a resolved value can change which address
  the step goes on to touch. The trial is discarded; `Tx.run` performs the real
  step.

Reads outside the step loop are seeded instead: senders, recipients, the fee
recipient, withdrawal addresses, the system contracts, and — because a
delegated recipient enters its frame from `buildInitState` rather than from a
step — the EIP-7702 delegate of any resolved account.

What the witness fails to prove is reported rather than read as zero, with one
deliberate exception: entries that are pre-warmed *without being read* (the
precompiles, `SYSTEM_ADDRESS`, and a transaction's own EIP-2930 access list)
are exempt, because warmth does not imply a read and a host has no reason to
prove them. The post-state root check backstops all of it.
