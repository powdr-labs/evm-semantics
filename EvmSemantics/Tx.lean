module

public import Std.Data.HashSet
public import EvmSemantics.Data.UInt256
public import EvmSemantics.State.Account
public import EvmSemantics.State.BlockHeader
public import EvmSemantics.State.ExecutionEnv
public import EvmSemantics.State.Substate
public import EvmSemantics.Machine.MachineState
public import EvmSemantics.EVM.Exception
public import EvmSemantics.EVM.Fork
public import EvmSemantics.EVM.State
public import EvmSemantics.EVM.Gas
public import EvmSemantics.EVM.Step
public import EvmSemantics.EVM.StepF
public import EvmSemantics.EVM.Precompile

/-!
`EvmSemantics.Tx` — the *transaction-execution* layer that sits on top
of the per-frame EVM small-step (`stepF`). One `Transaction` plus a
pre-state world (`AccountMap`) plus a `BlockHeader` plus a `Fork`
produces a post-state world via `Tx.execute`.

What lives here (Yellow Paper §6 "Transaction Execution", `Υ`):

* `Transaction` — the post-decode, fork-agnostic, JSON-agnostic
  transaction record (sender, optional `to`, `value`, `data`, `gasLimit`,
  `gasPrice`).
* `intrinsicGas` — `g₀` per YP §6.2 (21000 + per-byte data cost,
  pre-EIP-2028 rates: 4 for zero bytes, 68 otherwise).
* `Tx.buildInitState` — assemble the `State` the EVM starts in:
   - debit `gasLimit · gasPrice` from the sender (upfront gas charge),
   - bump the sender's nonce,
   - install the call target (existing account for a call tx, freshly
     derived `createAddress` for a create tx),
   - transfer `value` from sender to target,
   - for a create tx, install `data` as the *contract's code* (the init
     code is executed as bytecode) and seed the new account's nonce per
     EIP-158 (1 from Spurious Dragon onwards, 0 before).
* `Tx.execute` — the actual transition. Runs the fueled `stepF` loop,
  handles the YP's four post-execution arms:
   1. Address collision (create tx target already has nonce > 0 or
      code ≠ ∅): the tx fails, sender pays the full gas, no state
      mutation.
   2. Top-level exceptional halt (OOG / bad-jump / static violation /
      stack overflow): like (1) — everything reverts except the gas
      charge.
   3. Top-level revert (REVERT at depth 0): state reverts but unused
      gas is refunded to the sender; not yet wired (the executor
      collapses (3) into the exception arm pending a `Reverted` halt
      check).
   4. Success: world from `sf.accountMap`; for create-tx, the returned
      bytes become the new account's `code`.

The runner in `tests/StateTestRunner.lean` is now reduced to its proper
job: JSON ↔ `Transaction`/`AccountMap`, then `Tx.execute`, then compare.
-/

@[expose] public section

namespace EvmSemantics
namespace Tx

open EvmSemantics.EVM

/-- A single EIP-7702 authorization tuple. `authority` is the recovered
    signer (the account being delegated). Applying it sets `authority`'s code
    to the delegation designator `0xef0100 ‖ address` (or clears it when
    `address = 0`) and bumps `authority`'s nonce, provided `chainId ∈ {0,
    block.chainId}` and `nonce` matches the authority's current nonce. -/
structure Authorization where
  /-- Chain id the authorization is scoped to (`0` = any chain). -/
  chainId   : Nat
  /-- Delegation target; `0` clears an existing delegation. -/
  address   : AccountAddress
  /-- Expected nonce of the authority at application time. -/
  nonce     : Nat
  /-- Recovered authority (signer) address. -/
  authority : AccountAddress
  deriving Inhabited

/-- A decoded transaction. `recipient = none` flags a contract-creating
    tx (YP `Tᵢ = true`, the "T_to" field); `data` is then the *init code*,
    otherwise it is the call-frame's `calldata`. (We call the field
    `recipient` because `to` is a reserved word in Lean 4.) -/
structure Transaction where
  /-- `T_s` — the sender (origin) address. -/
  sender    : AccountAddress
  /-- `T_to` — the recipient address, or `none` for a contract-creating
      transaction. -/
  recipient : Option AccountAddress
  /-- `T_v` — wei transferred from sender to recipient. -/
  value     : UInt256
  /-- `T_d` — for a call tx, the calldata; for a create tx, the init
      code (executed as bytecode to produce the deployed code). -/
  data      : ByteArray
  /-- `T_g` — the gas limit; `gasLimit · gasPrice` is debited upfront. -/
  gasLimit  : Nat
  /-- `T_p` — the gas price paid to the coinbase per unit of gas used. -/
  gasPrice  : UInt256
  /-- `T_n` — the sender's expected on-chain nonce. Must equal
      `σ[T_s]_n` at execution time, else the tx is invalid (YP §6.2). -/
  nonce     : UInt256 := ⟨0⟩
  /-- EIP-2930 access list: `(address, storageKeys)` pairs pre-warmed for
      EIP-2929 pricing and charged in the intrinsic gas. `[]` for legacy /
      1559 txs. -/
  accessList : List (AccountAddress × List UInt256) := []
  /-- EIP-4844 blob fee cap (`max_fee_per_blob_gas`); `0` for non-blob txs.
      The versioned hashes travel as the `blobVersionedHashes` argument to
      `buildInitState`/`execute` (they also feed the `BLOBHASH` opcode). -/
  maxFeePerBlobGas : UInt256 := ⟨0⟩
  /-- EIP-7702 (type-4) authorization list; `[]` for other tx kinds. -/
  authList  : List Authorization := []
  deriving Inhabited

/-- `true` iff this is a contract-creating transaction. -/
@[inline] def Transaction.isCreate (tx : Transaction) : Bool := tx.recipient.isNone

/-- EIP-7702 delegation-designator prefix `0xef0100`. -/
def delegationPrefix : ByteArray := ⟨#[0xef, 0x01, 0x00]⟩

/-- The 23-byte EIP-7702 delegation designator `0xef0100 ‖ addr`. -/
def delegationDesignator (addr : AccountAddress) : ByteArray :=
  delegationPrefix ++ Data.Bytes.natToBytesPadded addr.val 20

/-- EIP-7702 `PER_AUTH_BASE_COST`: what an authorization for an
    *existing* authority ultimately costs. -/
def perAuthBaseCost : Nat := 12500

/-- EIP-7702 `PER_EMPTY_ACCOUNT_COST`: what the intrinsic gas charges per
    authorization, on the assumption that the authority is a new account.
    `applyAuthorization` refunds the difference when it is not. -/
def perEmptyAccountCost : Nat := 25000

/-- Apply one EIP-7702 authorization to the world (if valid): set the
    authority's code to the designator for `address` (or clear it when
    `address = 0`) and bump its nonce, and report the gas refund the EIP
    grants when the authority already existed. Skipped (world unchanged,
    no refund) unless `chainId ∈ {0, blockChainId}`, the authority's
    current nonce matches, and the authority is not already a
    non-delegation contract. -/
def applyAuthorization (blockChainId : Nat) (m : AccountMap) (a : Authorization) :
    AccountMap × Nat :=
  let acc := m a.authority
  let chainOk := a.chainId = 0 ∨ a.chainId = blockChainId
  -- Nonce must match AND leave room to increment: EIP-7702 skips an
  -- authorization whose nonce is `2^64 - 1` (the bump would overflow the
  -- 64-bit account nonce), leaving the authority untouched.
  let nonceOk := acc.nonce.toNat = a.nonce ∧ a.nonce < 2 ^ 64 - 1
  -- The authority must be an EOA or already delegated (code empty or a
  -- designator) — a genuine contract can't be re-pointed.
  let codeOk := acc.code.size = 0 ∨ (delegationTarget acc.code).isSome
  if chainOk ∧ nonceOk ∧ codeOk then
    let newCode := if a.address.val = 0 then ByteArray.empty
                   else delegationDesignator a.address
    -- EIP-7702 step 7: the intrinsic charge assumed every authority was a
    -- *new* account (`PER_EMPTY_ACCOUNT_COST`); an authority that already
    -- exists in the trie gets the difference down to `PER_AUTH_BASE_COST`
    -- back as a refund. "Exists in the trie" is the EIP-161 sense — an
    -- account with no nonce, no balance and no code is not there.
    let refund := if acc.isEmpty then 0 else perEmptyAccountCost - perAuthBaseCost
    (m.set a.authority
      { acc with code := newCode, nonce := acc.nonce + UInt256.ofNat 1 }, refund)
  else (m, 0)

/-- Apply every authorization in order (left to right), accumulating the
    EIP-7702 refunds. Order matters: an authorization bumps its
    authority's nonce, so a later authorization for the same authority
    sees the bumped value. -/
def applyAuthorizations (blockChainId : Nat) (m : AccountMap)
    (auths : List Authorization) : AccountMap × Nat :=
  auths.foldl
    (fun (acc : AccountMap × Nat) a =>
      let (m', r) := applyAuthorization blockChainId acc.1 a
      (m', acc.2 + r))
    (m, 0)

/-- Intrinsic transaction gas `g₀` (YP §6.2). Fork- and tx-kind-aware:

    * Per-byte data cost: 4 for zero bytes; 68 for non-zero bytes
      pre-Istanbul, 16 from Istanbul onwards (EIP-2028).
    * `+G_txcreate = 32000` for a contract-creating transaction from
      Homestead onwards (Frontier had no extra create surcharge).
    * `+G_initcodeword · ⌈|initcode|/32⌉ = 2 · ⌈|data|/32⌉` for a
      create-tx from Shanghai onwards (EIP-3860).

    `data` is `T_d` — the calldata for a call tx, the init code for a
    create tx. -/
def intrinsicGas (fork : Fork) (isCreate : Bool) (data : ByteArray) : Nat := Id.run do
  let perNonZero := if fork ≥ .Istanbul then 16 else 68
  let mut g := 21000
  for b in data do
    g := g + (if b == 0 then 4 else perNonZero)
  if isCreate then
    -- `G_txcreate = 32000` was introduced by Homestead (EIP-2);
    -- Frontier create-tx pays only the base 21000.
    if fork ≥ .Homestead then g := g + 32000
    -- EIP-3860 init-code word cost: 2 per 32-byte word.
    if fork ≥ .Shanghai then g := g + 2 * ((data.size + 31) / 32)
  return g

/-- EIP-2930 access-list intrinsic surcharge: `2400` per listed address plus
    `1900` per listed storage key. `0` for an empty list. -/
def accessListGas (al : List (AccountAddress × List UInt256)) : Nat :=
  al.foldl (fun g (_, keys) => g + 2400 + 1900 * keys.length) 0

/-- Full intrinsic gas for `tx`: the base `intrinsicGas` plus the EIP-2930
    access-list surcharge and the EIP-7702 per-authorization cost
    (`PER_EMPTY_ACCOUNT_COST = 25000` each). This is the value that must fit
    under `gasLimit` and seeds `gasAvailable`. -/
def txIntrinsicGas (fork : Fork) (tx : Transaction) : Nat :=
  intrinsicGas fork tx.isCreate tx.data + accessListGas tx.accessList
    + perEmptyAccountCost * tx.authList.length

/-- EIP-4844 gas per blob = `2¹⁷ = 131072`. -/
def gasPerBlob : Nat := 131072

/-- Maximum blobs a single transaction may carry: 6 at Cancun, 9 at Prague
    (EIP-7691), 6 again at Osaka (EIP-7594 per-tx cap). -/
def maxBlobsPerTx (fork : Fork) : Nat :=
  if fork ≥ .Osaka then 6 else if fork ≥ .Prague then 9 else 6

/-- EIP-7623 (Prague) calldata token count: `zero_bytes + 4 · nonzero_bytes`.
    With `STANDARD_TOKEN_COST = 4` this reproduces the EIP-2028 per-byte prices
    (`4 · tokens = 4·zero + 16·nonzero`), and it is the multiplier for the
    `TOTAL_COST_FLOOR_PER_TOKEN = 10` data floor below. -/
def calldataTokens (data : ByteArray) : Nat := Id.run do
  let mut t := 0
  for b in data do
    t := t + (if b == 0 then 1 else 4)
  return t

/-- EIP-7623 (Prague) transaction data floor: `21000 +
    TOTAL_COST_FLOOR_PER_TOKEN · tokens` with `TOTAL_COST_FLOOR_PER_TOKEN = 10`.
    A valid tx must have `gasLimit ≥ max(intrinsicGas, dataFloorGas)`, and its
    charged `gasUsed` is floored at this value (see `applyDataFloor`). Returns
    `0` (no floor) before Prague. For a create-tx `data` is the init code, whose
    bytes count as calldata tokens per the EIP. -/
@[inline] def dataFloorGas (fork : Fork) (data : ByteArray) : Nat :=
  if fork ≥ .Prague then 21000 + 10 * calldataTokens data else 0

/-- Cap a computed sender refund so the tx's `gasUsed = gasLimit - refund` never
    drops below the EIP-7623 `dataFloorGas` — i.e. `refund ≤ gasLimit - floor`.
    The validity gate guarantees `gasLimit ≥ dataFloorGas`, so the `Nat`
    subtraction is exact; a no-op before Prague (floor `0` ⇒ cap `= gasLimit ≥
    refund`). -/
@[inline] def applyDataFloor (fork : Fork) (gasLimit gasRefunded : Nat)
    (data : ByteArray) : Nat :=
  Nat.min gasRefunded (gasLimit - dataFloorGas fork data)

/-- EIP-7825 (Osaka) per-transaction gas-limit cap: `2^24 =
    16_777_216`. A transaction whose `gasLimit` exceeds this is
    *invalid* from Osaka onwards (rejected at tx/block validation),
    exactly like the intrinsic-gas-too-low gate. -/
def maxTransactionGas : Nat := 16777216

/-- The fueled small-step loop. `stepF` is already total (it folds
    in-frame exceptions into `halt := .Exception e` and is the identity
    on done states) so the loop is just "iterate until `isDone`". REVERT
    and OOG flow through the exact same path: `halt` is set, the next
    iteration's `stepF` resumes the caller via `resumeByHalt`, and the
    loop exits via `isDone` when the top frame is done.

    `resolve` is applied to the state before every step. It defaults to
    `id`, which is what every ordinary driver wants: the world is
    complete before execution starts, so there is nothing to resolve.

    A *stateless* driver is the exception. It holds a witness keyed by
    `keccak256(address)` and `keccak256(slot)` with no preimages, so it
    cannot populate the world up front — it cannot enumerate the
    addresses those hashes belong to. It instead passes a `resolve` that
    fills in, just before each step, whatever that step is about to read.
    See `EvmSemantics.Stateless.Verify`.

    Threading it through the loop rather than teaching `stepF` about it
    keeps the semantics untouched: `resolve` only ever *adds* entries
    that already held those values in the pre-state, so each step still
    sees an ordinary world and the step relation is unchanged. -/
partial def run (s : State) (fuel : Nat)
    (resolve : State → State := id) : Except ExecutionException State :=
  if fuel = 0 then .error .OutOfFuel
  else if s.isDone then .ok s
  else run (stepF (resolve s)) (fuel - 1) resolve

/-- Compute the target address for a transaction: the explicit `to` for a
    call tx, or the YP `keccak256(rlp [sender, sender_nonce])` derivation
    for a create tx (`sender_nonce` is read *before* the upfront nonce
    bump, per YP §7). -/
def Transaction.targetAddress (tx : Transaction) (sender : Account) :
    AccountAddress :=
  match tx.recipient with
  | some a => a
  | none   => EvmSemantics.createAddress tx.sender sender.nonce

/-- Build the initial execution `State`: bump sender nonce, debit
    upfront gas, transfer `value` to target, install the right code /
    calldata pair, derive the new contract's address & seed its nonce
    for a create tx. -/
def buildInitState (preMap : AccountMap) (header : BlockHeader)
    (tx : Transaction) (fork : Fork) (blobVersionedHashes : Array UInt256 := #[]) :
    State :=
  let sender0 := preMap tx.sender
  let toAddr  := tx.targetAddress sender0
  -- Upfront debit: the gas allowance `T_g · T_p` plus, for an EIP-4844 blob
  -- tx, the blob fee `blob_gas_used · blob_base_fee` (fully burned).
  let blobFee := gasPerBlob * blobVersionedHashes.size * header.blobBaseFee.toNat
  let upfront := tx.gasLimit * tx.gasPrice.toNat + blobFee
  let preMap := preMap.set tx.sender
    { sender0 with nonce := sender0.nonce + UInt256.ofNat 1
                   balance := sender0.balance - UInt256.ofNat upfront }
  -- Create-tx: seed the new account's nonce (EIP-158+ = 1, else 0).
  -- Critically, leave `code := ∅` — the deployed code is installed by
  -- `execute` *only* on a successful halt that passes the EIP-3541 /
  -- EIP-170 / deposit-gas checks; until then the account is empty.
  let preMap :=
    if tx.isCreate then
      let existing := preMap toAddr
      let n : UInt256 := if fork ≥ .SpuriousDragon then ⟨1⟩ else ⟨0⟩
      preMap.set toAddr { existing with nonce := n }
    else preMap
  let accountMap := preMap.transfer tx.sender toAddr tx.value
  -- EIP-7702 (Prague+): apply the authorization list, installing delegation
  -- designators on the authorities' code, before the frame is built.
  let (accountMap, authRefund) :=
    applyAuthorizations header.chainId.toNat accountMap tx.authList
  -- A create tx runs `data` as the init code with empty calldata; a
  -- call tx runs the target's existing code with `data` as calldata —
  -- resolving an EIP-7702 delegation designator to the pointed-to code.
  let calldata := if tx.isCreate then ByteArray.empty else tx.data
  let code     := if tx.isCreate then tx.data
                  else resolveDelegatedCode accountMap (accountMap toAddr).code
  let execEnv : ExecutionEnv :=
    { address := toAddr
      origin  := tx.sender
      caller  := tx.sender
      weiValue  := tx.value
      calldata  := calldata
      code      := code
      -- Top-level frame: the borrowed-from address equals the call
      -- target (or the newly-derived address for a create tx). The
      -- precompile dispatcher in `stepF` keys off `codeAddr` so a tx
      -- whose recipient is a precompile address fires the precompile
      -- on the first step and halts immediately.
      codeAddr  := toAddr
      gasPrice  := tx.gasPrice
      header    := header
      depth     := 0
      permitStateMutation := true
      blobVersionedHashes := blobVersionedHashes
      fork                := fork }
  { toMachineState :=
      { gasAvailable := tx.gasLimit - txIntrinsicGas fork tx,
        activeWords := ⟨0⟩
        memory := .empty, returnData := .empty, hReturn := .empty }
    accountMap   := accountMap
    -- EIP-2929 initial warm set: the tx sender and recipient/created
    -- address, the fork's precompiles, and — from Shanghai (EIP-3651) —
    -- the coinbase. The precompile range grows by fork: 0x01..0x09 through
    -- Shanghai, +0x0a (KZG point eval, EIP-4844) at Cancun, +0x0b..0x11
    -- (BLS12-381, EIP-2537) at Prague, +0x100 (P256VERIFY, EIP-7951) at
    -- Osaka. Pre-Berlin the accessed set is unused (the cold surcharge is
    -- gated on Berlin+), so this is harmless.
    substate     :=
      let numPrecompiles : Nat :=
        if fork ≥ .Prague then 0x11
        else if fork ≥ .Cancun then 0x0a
        else 9
      { Substate.empty with
          originalAccountMap := accountMap
          -- EIP-7702 step 7's refund for authorities that already existed.
          -- It is seeded into the substate counter so it flows through the
          -- ordinary end-of-transaction refund accounting, including the
          -- EIP-3529 `gasUsed / 5` cap.
          refundBalance := UInt256.ofNat authRefund
          -- EIP-2930: the access list's addresses join the warm-account set…
          accessedAccounts :=
            tx.sender :: toAddr
              :: ((List.range numPrecompiles).map (fun i => AccountAddress.ofNat (i + 1))
                    ++ (if fork ≥ .Shanghai then [header.coinbase] else [])
                    ++ (if fork ≥ .Osaka then [AccountAddress.ofNat 0x100] else [])
                    ++ tx.accessList.map (·.1)
                    -- EIP-7702: authorization processing warms each `authority`
                    -- — but only once past the chain-id check (step 1), which
                    -- precedes signature recovery. An authorization whose
                    -- `chainId` is neither 0 nor the block's is skipped before
                    -- the authority is ever recovered, so it stays cold; a
                    -- nonce-/code-invalid authorization still warms (the
                    -- authority is recovered and added before those checks).
                    -- An authorization's delegation *target* is NOT
                    -- pre-warmed by authorization processing — it is accessed
                    -- (cold-priced on first touch) lazily when a call resolves
                    -- the designator; see `Gas.delegationAccessCost`.
                    ++ (tx.authList.filter (fun a =>
                          a.chainId = 0 ∨ a.chainId = header.chainId.toNat)).map (·.authority)
                    -- …but the *recipient's* delegate is different: building
                    -- this frame already resolved the recipient's designator
                    -- to get the code it runs (`code`, above), and resolving a
                    -- designator warms its target — exactly as
                    -- `State.warmCallTarget` does for a CALL. A later call
                    -- back into the recipient must therefore find the delegate
                    -- warm. (Reachable through a self-sponsored EIP-7702
                    -- transaction: the sender authorizes its own account and
                    -- sends to it, so the delegate is resolved at frame build
                    -- and again on any re-entry.)
                    ++ (delegationTarget (accountMap toAddr).code).toList)
          -- …and the access list's `(address, slot)` pairs join the
          -- warm-storage-key set.
          accessedStorageKeys :=
            tx.accessList.flatMap (fun (a, keys) => keys.map (fun k => (a, k))) }
    executionEnv := execEnv
    pc           := ⟨0⟩
    stack        := []
    execLength   := 0
    halt         := .Running }

/-- Outcome of executing a transaction. -/
inductive ExecOutcome where
  /-- Top-frame ran to a normal halt (STOP / RETURN / SELFDESTRUCT).
      For a create tx, `finalAccounts` already has the deployed bytecode
      installed at the new address. -/
  | success
  /-- Top-frame faulted (OOG, bad jump, stack overflow, static violation,
      reserved-prefix init code, address collision, …). State reverts to
      the pre-tx world except for the sender's nonce bump and full gas
      charge; the coinbase receives the gas. -/
  | exceptional
  /-- The fueled loop ran out — the run is inconclusive (not the YP's
      OOG, just an evaluator bound). -/
  | fuelExhausted
  deriving Repr, Inhabited

/-- The world post-state and termination tag produced by `Tx.execute`. -/
structure ExecResult where
  /-- World accounts after the transaction (already accounts for the
      sender's nonce bump, the upfront gas charge, the value transfer or
      its rollback, and — on a create-tx `.success` — the deployed bytes
      installed at the new address). -/
  finalAccounts : AccountMap
  /-- How the transaction terminated. See `ExecOutcome`. -/
  outcome       : ExecOutcome
  /-- Gas the transaction consumed: `gasLimit` minus whatever was
      refunded to the sender. This is the figure a receipt's
      `cumulativeGasUsed` accumulates and the block header's `gasUsed`
      totals, so a block verifier needs it; the state-test runners
      compare post-states instead and ignore it. `0` for a transaction
      that was *rejected* rather than executed (`rejected := true`),
      which consumes nothing because it never entered the block. -/
  gasUsed       : Nat := 0
  /-- The substate the top-level frame ended with — its log series (what
      the receipts root and logs bloom commit to) and its EIP-2929
      accessed-account / accessed-slot sets (which record every piece of
      state the transaction actually read, and so tell a *stateless*
      verifier which witness entries the execution depended on).
      `Substate.empty` when the transaction never ran. -/
  finalSubstate : Substate := Substate.empty
  /-- Whether the transaction was rejected by the YP §6.2 validity gates
      *before* execution (bad nonce, unaffordable, intrinsic gas below
      the floor, …) rather than executed. Such a transaction leaves the
      world untouched and cannot appear in a valid block, so a block
      verifier must treat this as a consensus failure — a distinction
      `outcome := .exceptional` alone does not draw. -/
  rejected      : Bool := false
  deriving Inhabited

/-- Pre-London (Frontier..Berlin) refund cap is `gasUsed / 2`;
    EIP-3529 (London onwards) reduced it to `gasUsed / 5`. The
    Constantinople-era legacy corpus is pre-London, so divisor `2`
    applies for every variant in the current CI subset. -/
@[inline] def gasRefundCapDivisor (fork : Fork) : Nat :=
  if fork ≥ .London then 5 else 2

/-- Per-fork PoW block reward paid to the coinbase. Block-level
    accounting (not tx-level), but `Tx.execute` adds it because the
    `BlockchainTests` corpus we run has one tx per block and the
    postState includes the reward credit on the coinbase. Schedule:

    * `Frontier..SpuriousDragon` — `5 · 10¹⁸` (5 ETH).
    * `Byzantium` — `3 · 10¹⁸` (EIP-649 "Difficulty Bomb Delay & Reward
      Reduction").
    * `Constantinople..GrayGlacier` — `2 · 10¹⁸` (EIP-1234, further
      reduction).
    * `Paris` onwards — `0`: the block reward moved to the consensus
      layer at the merge. -/
def blockReward (fork : Fork) : Nat :=
  if fork ≥ .Paris then 0
  else if fork ≥ .Constantinople then 2 * 10^18
  else if fork ≥ .Byzantium then 3 * 10^18
  else 5 * 10^18

/-- YP §6.1 end-of-tx cleanup: delete every account that
    `SELFDESTRUCT`ed in this tx. Removing the entry from the
    `HashMap` (rather than just setting it to `Account.empty`)
    matters for fork variants where `stateRoot` doesn't run the
    post-EIP-161 empty-account filter — pre-Spurious-Dragon
    (`Frontier..TangerineWhistle`), an entry that's present-but-empty
    still appears in the trie, whereas a deleted entry doesn't.
    `Std.HashMap.erase` is a no-op if the key isn't there, so
    duplicate `selfDestructed` entries are harmless.

    EIP-6780 (Cancun+): SELFDESTRUCT only *actually deletes* the
    account when it was created in the same transaction; otherwise
    only the balance transfer already applied in `selfDestructTo`
    persists (the code, nonce, and storage remain). We approximate
    "created in this tx" as "was not a contract in the pre-tx state"
    — anything that was already a contract before this tx started
    (nonzero nonce or non-empty code) is exempt from deletion on
    Cancun+. This matches the reference impl's behavior on the
    `suicideNonConst`-family tests. -/
def applySelfDestructDeletions (fork : Fork) (preMap : AccountMap) (map : AccountMap)
    (selfDestructed : Array AccountAddress) : AccountMap :=
  if selfDestructed.isEmpty then map
  else
    -- Rebuild via filter — `HashMap.erase` was leaving ghost entries
    -- that `.toList` and lookups by the same key would re-materialise
    -- (an issue with the persistent-buckets internal representation).
    let sdSet : Std.HashSet AccountAddress :=
      selfDestructed.foldl (fun s a => s.insert a) ∅
    let eip6780 := fork ≥ .Cancun
    map.toList.foldl (fun m (a, acct) =>
      if sdSet.contains a then
        -- On Cancun+, only actually delete accounts created THIS tx.
        -- Exempt (keep) an account that was already a contract before this
        -- tx, OR whose current code is an EIP-7702 delegation designator: a
        -- designator can only arise from a 7702 authorization on a
        -- pre-existing EOA (CREATE/CREATE2 can never deploy `0xef`-prefixed
        -- code, EIP-3541), so it was not created this tx and SELFDESTRUCT
        -- must leave its code/nonce/storage intact (only the balance transfer
        -- from `selfDestructTo` persists).
        if eip6780 ∧ ((preMap a).isContract ∨ (delegationTarget acct.code).isSome)
          then m.insert a acct
        else m
      else m.insert a acct)
      AccountMap.empty

/-- Credit the coinbase with the per-fork block reward, on top of the
    tx-level gas-fee accounting already applied to `map`. Called once
    per `Tx.execute` (= once per single-tx block in the legacy state
    tests' BlockchainTest wrapping). -/
def applyBlockReward (map : AccountMap) (coinbase : AccountAddress)
    (fork : Fork) : AccountMap :=
  let reward := blockReward fork
  if reward = 0 then map
  else
    let c := map coinbase
    map.set coinbase
      { c with balance := c.balance + UInt256.ofNat reward }

/-- Total gas returned to the sender on a successful execution, per
    YP §6.3. `gasRemaining` is the residual `sf.gasAvailable` after
    the call (and, for a create-tx, after the deploy `G_codedeposit`
    charge); `refundCounter` is `sf.substate.refundBalance` (accumulated
    from SSTORE clears and pre-London SELFDESTRUCTs). The refund is the
    counter capped by `gasUsed / divisor`. -/
@[inline] def refundedGasOnSuccess (gasLimit gasRemaining refundCounter : Nat)
    (fork : Fork) : Nat :=
  let gasUsed := gasLimit - gasRemaining
  gasRemaining + Nat.min refundCounter (gasUsed / gasRefundCapDivisor fork)

/-- Layer the tx-level gas accounting onto `map`: credit the sender
    `gasRefunded · gasPrice` (the unused-gas refund) and credit the
    coinbase the *priority tip*.

    Pre-London the coinbase gets the full `gasUsed · gasPrice`. From
    London onwards (EIP-1559) the coinbase only gets the tip
    `gasUsed · (gasPrice - baseFee)` — the base-fee slice
    `gasUsed · baseFee` is burned (not credited to anyone), leaving
    the world's ether supply strictly deflationary on that portion.

    Robust to `sender = coinbase`: the updates are applied in
    sequence, so the coinbase write reads the post-sender-write
    balance. -/
def applyTxGasAccounting (map : AccountMap)
    (sender coinbase : AccountAddress)
    (gasLimit gasRefunded gasPrice baseFee : Nat) (fork : Fork) : AccountMap :=
  let gasUsed        := gasLimit - gasRefunded
  let coinbasePrice  := if fork ≥ .London then gasPrice - baseFee else gasPrice
  let senderCredit   := UInt256.ofNat (gasRefunded * gasPrice)
  let coinbaseCredit := UInt256.ofNat (gasUsed * coinbasePrice)
  let m₁ := map.set sender
    { (map sender) with balance := (map sender).balance + senderCredit }
  m₁.set coinbase
    { (m₁ coinbase) with balance := (m₁ coinbase).balance + coinbaseCredit }

/-- Build the post-state for a *world-rolled-back* outcome (collision,
    top-level exception, top-level revert, deploy rejected): start
    from `preMap`, bump the sender's nonce, debit the full upfront
    `gasLimit · gasPrice` **plus the EIP-4844 `blobFee`** (an included
    blob tx burns `blob_gas_used · blob_base_fee` even when its
    execution fails — the fee is never refunded), then call
    `applyTxGasAccounting` to credit sender + coinbase. `gasRefunded`
    is `0` for an exception (sender keeps nothing) and
    `sf.gasAvailable` for a revert (sender keeps the unspent gas;
    substate refund counter is discarded). -/
def failPostStateRefunded (preMap : AccountMap)
    (sender coinbase : AccountAddress)
    (gasLimit gasRefunded gasPrice baseFee : Nat) (fork : Fork)
    (blobFee : Nat := 0) : AccountMap :=
  let s := preMap sender
  let upfront := UInt256.ofNat (gasLimit * gasPrice + blobFee)
  let m₀ := preMap.set sender
    { s with nonce := s.nonce + UInt256.ofNat 1
             balance := s.balance - upfront }
  applyTxGasAccounting m₀ sender coinbase gasLimit gasRefunded gasPrice
    baseFee fork

/-- Materialise the post-state of a transaction that aborts before
    execution (collision, OOG-on-intrinsic, fuel exhausted) or that
    halts exceptionally at the top frame: sender's nonce bumped,
    full upfront gas paid to the coinbase, blob fee burned, no value
    transfer. The `gasLimit·gasPrice + blobFee` charge is applied via
    `applyTxGasAccounting` with `gasRefunded = 0`. -/
def failPostState (preMap : AccountMap) (sender coinbase : AccountAddress)
    (gasLimit gasPrice baseFee : Nat) (fork : Fork) (blobFee : Nat := 0) :
    AccountMap :=
  failPostStateRefunded preMap sender coinbase gasLimit 0 gasPrice baseFee fork
    blobFee

/-- Execute one transaction against `preMap` under `header`/`fork`.

    `fuel` bounds the small-step loop; it is *not* the YP gas (gas is
    deducted by `stepF` itself). A backstop large enough to never
    pre-empt a real OOG is `2 · gasLimit + 100_000` — the runner
    supplies it. The `fuelExhausted` outcome surfaces only when the
    bound was hit, which always indicates an evaluator bug. -/
def execute (preMap : AccountMap) (header : BlockHeader)
    (tx : Transaction) (fork : Fork) (fuel : Nat)
    (blobVersionedHashes : Array UInt256 := #[]) (applyReward : Bool := true)
    (resolve : State → State := id) :
    ExecResult :=
  let s0       := buildInitState preMap header tx fork blobVersionedHashes
  let coinbase := header.coinbase
  let newAddr  := s0.executionEnv.address
  let gasPrice := tx.gasPrice.toNat
  let baseFee  := header.baseFeePerGas.toNat
  -- EIP-4844 blob fee (burned): `blob_gas_used · blob_base_fee`.
  let blobFee  := gasPerBlob * blobVersionedHashes.size * header.blobBaseFee.toNat
  -- The block reward is paid to the coinbase regardless of tx outcome; we
  -- layer it on top of every non-`fuelExhausted` result-map below via
  -- `applyBlockReward`. `applyReward := false` suppresses it so a
  -- *multi-transaction* block driver can pay the fixed subsidy exactly once
  -- per block (the per-tx coinbase *gas-fee* credit still accumulates); the
  -- single-tx-per-block state-test runners keep the default `true`.
  let withReward (m : AccountMap) : AccountMap :=
    if applyReward then applyBlockReward m coinbase fork else m
  -- EIP-7702: authorizations are applied during tx processing, *before* the
  -- top-level call, and their effect (delegation designator + authority nonce
  -- bump) persists even when that call exceptionally halts or reverts — like
  -- the sender's nonce bump and the gas charge. `failPostState`/
  -- `failPostStateRefunded` rebuild from `preMap` (dropping the designation),
  -- so we re-apply the authorization list on top. `applyAuthorization` only
  -- reads/writes code+nonce (never balance) and the sender's nonce is already
  -- bumped in the fail post-state, so the self-sponsored nonce check matches
  -- `buildInitState`'s ordering. A rejected-before-processing tx (the
  -- intrinsic-validity gates below) returns bare `preMap` and is *not* run
  -- through this — an unincluded tx applies no authorizations.
  let withAuths (m : AccountMap) : AccountMap :=
    (applyAuthorizations header.chainId.toNat m tx.authList).1
  -- Tx-rollback post-state used by collision, exception, deploy-
  -- rejected, and (after we re-enter the inner loop) every other
  -- "no state changes, all gas to coinbase" arm.
  let rollbackWith (sub : Substate) : ExecResult :=
    { finalAccounts := withReward (withAuths (failPostState preMap tx.sender coinbase
                                     tx.gasLimit gasPrice baseFee fork blobFee)),
      outcome := .exceptional,
      -- An exceptional halt forfeits the whole gas limit (YP §6.3).
      gasUsed := tx.gasLimit,
      finalSubstate := sub }
  let rollback : ExecResult := rollbackWith Substate.empty
  -- Address-collision check for create tx: per YP, a target with code
  -- or non-zero nonce makes the create fail before any code runs.
  let preExisting := preMap newAddr
  let collide : Bool := tx.isCreate ∧ preExisting.isContract
  let senderAcc := preMap tx.sender
  -- YP §6.2 validity gates, in canonical order. An *invalid* tx leaves
  -- the world completely unchanged (no nonce bump, no gas charge, no
  -- coinbase credit — every fixture flagging one of the exception
  -- markers below expects this shape).
  --
  -- Nonce match (Frontier+): `T_n = σ[T_s]_n`. Fixtures:
  -- NONCE_MISMATCH_TOO_LOW / NONCE_MISMATCH_TOO_HIGH.
  if tx.nonce.toNat ≠ senderAcc.nonce.toNat then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- Intrinsic gas ≤ gasLimit. Without this gate the `gasAvailable :=
  -- gasLimit - g₀` computation would underflow in `Nat` to `0` and the
  -- tx would run as though it had no gas budget (fixtures:
  -- INTRINSIC_GAS_TOO_LOW). EIP-7623 (Prague) widens this: a valid tx
  -- must afford *both* the standard intrinsic gas and the calldata data
  -- floor (`21000 + 10·tokens`); below the max of the two it is
  -- invalid (INTRINSIC_GAS_BELOW_FLOOR_GAS_COST). Pre-Prague
  -- `dataFloorGas = 0`, so this reduces to `gasLimit < intrinsicGas`.
  else if tx.gasLimit < Nat.max (txIntrinsicGas fork tx)
                                (dataFloorGas fork tx.data) then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- EIP-3860 (Shanghai+): a contract-creating tx whose init code
  -- exceeds `MAX_INITCODE_SIZE = 49152` bytes is invalid before the
  -- intrinsic-gas charge has been applied. Fixture:
  -- INITCODE_SIZE_EXCEEDED.
  else if tx.isCreate ∧ fork ≥ .Shanghai ∧
          tx.data.size > Gas.maxInitCodeSize then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- EIP-7825 (Osaka+): a transaction may not request more than
  -- `2^24 = 16_777_216` gas. Fixture: TX_GASLIMIT_ABOVE_CAP.
  else if fork ≥ .Osaka ∧ tx.gasLimit > maxTransactionGas then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- EIP-3607 (London+): reject any transaction whose sender has non-empty
  -- code. In principle only reachable via a private-key collision, but
  -- fixtures do drive it directly. EIP-7702 carve-out: a sender whose code is
  -- a delegation designator is still an EOA and may originate transactions.
  else if fork ≥ .London ∧ senderAcc.code.size > 0
          ∧ (delegationTarget senderAcc.code).isNone then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- EIP-2681: a sender already at the nonce ceiling (2^64-1) cannot have
  -- its nonce incremented, so the transaction is invalid.
  else if Account.maxNonce ≤ senderAcc.nonce.toNat then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- EIP-1559 (London+): the transaction's fee cap must cover the block
  -- base fee. For a legacy / type-1 tx `gasPrice` *is* the fee cap, so
  -- the check is `gasPrice ≥ baseFee`. Fixture: INSUFFICIENT_MAX_FEE_PER_GAS.
  else if fork ≥ .London ∧ tx.gasPrice < header.baseFeePerGas then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- EIP-4844 (Cancun+) blob-tx validity: a tx carrying versioned hashes must
  -- target an account (no create), stay within the per-tx blob cap, and its
  -- blob-fee cap must cover the block blob base fee. Fixtures: TYPE_3_TX_*.
  else if blobVersionedHashes.size > 0 ∧
          (tx.isCreate
           ∨ blobVersionedHashes.size > maxBlobsPerTx fork
           ∨ tx.maxFeePerBlobGas < header.blobBaseFee) then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  -- Upfront affordability: sender must afford the upfront gas charge
  -- `T_g · T_p`, the transferred value `T_v`, and (for a blob tx) the blob
  -- fee `blob_gas_used · blob_base_fee`. Fixtures: INSUFFICIENT_ACCOUNT_FUNDS
  -- / GASLIMIT_PRICE_PRODUCT_OVERFLOW (overflow subsumed: `Nat` can't overflow,
  -- and any product ≥ 2²⁵⁶ trivially exceeds a 256-bit balance).
  else if tx.gasLimit * gasPrice + tx.value.toNat + blobFee >
           senderAcc.balance.toNat then
    { finalAccounts := preMap, outcome := .exceptional, rejected := true }
  else if collide then rollback
  else
    -- Tx-level precompile dispatch is *not* a special case here: a tx
    -- whose recipient is a precompile address arrives at `run s0 fuel`
    -- with `s0.executionEnv.codeAddr = tx.recipient`, and the generic
    -- precompile arm at the top of `stepFE` fires on the very first
    -- step. The resulting halted (top-level) frame then exits the
    -- `run` loop via `isDone`.
    match run s0 fuel resolve with
    | .error .OutOfFuel =>
      { finalAccounts := preMap, outcome := .fuelExhausted }
    | .error _ =>
      -- `run` only returns `.error` for `.OutOfFuel` now — but Lean
      -- needs the case for totality.
      rollback
    | .ok sf =>
      -- Inspect the *top frame's* termination tag and produce the
      -- YP §6.3 post-state with the right gas-refund split between
      -- sender and coinbase.
      --
      -- The four outcomes:
      --
      --  * **Top-level `.Exception`** — all gas is forfeit; world
      --    rolls back to `preMap`; sender's nonce bumped; full upfront
      --    `gasLimit · gasPrice` paid to coinbase. (= the `rollback`
      --    post-state defined above.)
      --
      --  * **Top-level `.Reverted`** — world rolls back to `preMap`;
      --    sender's nonce bumped; sender refunded `sf.gasAvailable ·
      --    gasPrice` (the gas that hadn't been spent when REVERT
      --    fired); coinbase paid the difference. The substate refund
      --    counter is discarded (the YP discards substate on revert
      --    along with the world).
      --
      --  * **Top-level `.Success`/`.Returned` (call tx)** — keep the
      --    state changes accumulated in `sf.accountMap`; refund the
      --    sender `sf.gasAvailable + min(refundCounter, gasUsed /
      --    capDivisor)` worth of gas (the unspent gas plus the SSTORE-
      --    / SELFDESTRUCT-derived refund, capped per EIP-3529).
      --
      --  * **Top-level `.Success`/`.Returned` (create tx)** — same as
      --    the call-tx success arm, except the residual gas is
      --    `sf.gasAvailable - G_codedeposit · |hReturn|` (the deploy
      --    step's `G_codedeposit` charge). The three deploy gates
      --    (deposit-gas affordability; EIP-170 size cap from Spurious
      --    Dragon; EIP-3541 reserved-prefix from London) decide
      --    whether the deploy commits or the whole tx rolls back.
      match sf.halt with
      | .Exception _ => rollbackWith sf.substate
      | .Reverted =>
        -- EIP-7623: a reverted tx still paid for its calldata, so its `gasUsed`
        -- is floored too — cap the unspent-gas refund at `gasLimit - floor`.
        let refunded := applyDataFloor fork tx.gasLimit sf.gasAvailable tx.data
        let map := failPostStateRefunded preMap tx.sender coinbase
                     tx.gasLimit refunded gasPrice baseFee fork blobFee
        { finalAccounts := withReward (withAuths map), outcome := .exceptional,
          gasUsed := tx.gasLimit - refunded, finalSubstate := sf.substate }
      | _ =>
        -- YP §6.1 end-of-tx cleanup: zero out every account that
        -- `SELFDESTRUCT`ed in this tx. The post-EIP-161 empty-account
        -- filter on `stateRoot` then drops the zeroed entry from the
        -- world trie; pre-EIP-161 it stays as an explicit zero, which
        -- happens to match the reference impl's "delete on
        -- SELFDESTRUCT" pre-Spurious-Dragon behaviour in every
        -- corpus variant we run.
        let cleaned := applySelfDestructDeletions fork preMap sf.accountMap
                         sf.substate.selfDestructList
        if tx.isCreate then
          let hReturn := sf.hReturn
          let depositCost := State.codeDepositPerByte * hReturn.size
          let oversized   := fork ≥ .SpuriousDragon
                              && decide (hReturn.size > State.maxCodeSize)
          let badPrefix   := State.isReservedCodePrefix fork hReturn
          if depositCost ≤ sf.gasAvailable ∧ ¬ oversized ∧ ¬ badPrefix then
            -- Deploy commits: install `hReturn` as the new account's
            -- code, then apply the gas-refund accounting with
            -- `gasRemaining = sf.gasAvailable - depositCost`.
            -- Skip the install if `hReturn` is empty — the SELFDESTRUCT
            -- cleanup just erased `newAddr` and we don't want to
            -- re-add it as an empty entry (e.g., init code whose
            -- terminal opcode is `SELFDESTRUCT` rather than `RETURN`).
            let mapWithCode :=
              if hReturn.size = 0 then cleaned
              else
                let newAcc := cleaned newAddr
                cleaned.set newAddr { newAcc with code := hReturn }
            let gasRemaining := sf.gasAvailable - depositCost
            let gasRefunded := applyDataFloor fork tx.gasLimit
                                 (refundedGasOnSuccess tx.gasLimit gasRemaining
                                   sf.substate.refundBalance.toNat fork) tx.data
            let map' := applyTxGasAccounting mapWithCode tx.sender coinbase
                          tx.gasLimit gasRefunded gasPrice baseFee fork
            { finalAccounts := withReward map', outcome := .success,
              gasUsed := tx.gasLimit - gasRefunded, finalSubstate := sf.substate }
          else
            -- Deploy rejected by EIP-3541, EIP-170, or deposit-gas
            -- OOG: rollback the whole tx per YP.
            rollbackWith sf.substate
        else
          let gasRefunded := applyDataFloor fork tx.gasLimit
                               (refundedGasOnSuccess tx.gasLimit sf.gasAvailable
                                 sf.substate.refundBalance.toNat fork) tx.data
          let map' := applyTxGasAccounting cleaned tx.sender coinbase
                        tx.gasLimit gasRefunded gasPrice baseFee fork
          { finalAccounts := withReward map', outcome := .success,
            gasUsed := tx.gasLimit - gasRefunded, finalSubstate := sf.substate }

end Tx
end EvmSemantics
