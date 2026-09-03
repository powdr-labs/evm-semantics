module

public import EvmSemantics
public import EvmSemantics.Data.RlpDecode
public import EvmSemantics.Data.WitnessTrie
public import EvmSemantics.Stateless.Input

/-!
`EvmSemantics.Stateless.Verify` — the stateless block state-transition
function: given a witness, check the pre-state it claims, execute the
block against it, and check the post-state root and the header's
execution commitments.

This is the Lean counterpart of openvm-eth's `StatelessExecutor::execute`.
The steps, in order:

1. **Pre-state.** Decode the world-state node stream and each storage
   node stream, and check the world root against the *parent* header's
   `stateRoot` and every storage root against its account's
   `storageRoot`. A witness that fails here is not a subtrie of the
   committed state.
2. **Ancestors.** Check the ancestor headers form a consecutive chain by
   number and by `keccak(RLP(header))`, which both anchors the parent
   header used in (1) and yields the `BLOCKHASH` window.
3. **Senders.** Recover every transaction's sender from its signature,
   and every EIP-7702 authorization's authority.
4. **Pre-execution header checks.** Ommers hash, transactions root,
   withdrawals root, blob gas, `gasUsed ≤ gasLimit`, extra-data size.
5. **Execution.** Block-start system calls (EIP-4788, EIP-2935), the
   transactions in order, the end-of-block request system calls
   (EIP-7002, EIP-7251), then withdrawals.
6. **Post-execution header checks.** Receipts root, logs bloom, total
   gas used, and the EIP-7685 requests hash (EIP-6110 deposits read out
   of the receipts' logs, plus the two request system calls' output).
7. **Post-state.** Apply the state diff to the witness tries, rehash, and
   compare with the block header's `stateRoot`.
8. **Output.** `keccak(RLP(header))` — the block hash, which is what the
   zkVM guest reveals as its public output.

## Resolving the witness without key preimages

The state trie is keyed by `keccak256(address)` and each storage trie by
`keccak256(slot)`, and the witness carries no preimages: openvm-eth's
guest never needs them because it hashes the address it is *already
holding* at each read. Our EVM cannot do that — `AccountMap` is a total
map from `AccountAddress`, so it must be *populated* before execution
starts, and we cannot invert the hashes to enumerate what to populate it
with.

So the verifier runs the block to a fixed point. It starts from the
addresses and slots the block names outright (senders, recipients, the
fee recipient, withdrawal addresses, access-list and authorization
entries, the system contracts, the precompiles) and executes. Every
transaction reports back the EIP-2929 accessed-account and accessed-slot
sets from its final substate — which, from Berlin onwards, is exactly the
state the transaction read, since warming is what those sets exist for.
Anything newly named is resolved against the witness and the block is
re-run. The demand set only grows and is bounded by the witness, so this
terminates; and at the fixed point every address and slot the execution
touched held its true witness value, which makes that last run the real
one. Blocks here settle in a handful of passes.

Two consequences worth naming. First, a witness that is *missing*
something the block reads is caught: resolution walks into a `digest`
node and fails, rather than reading zero. Second, an account whose code
the witness omits (the host only ships code for accounts the block
executes) keeps its original code hash when its leaf is rewritten, so a
balance-only change to such an account still produces the right leaf.
-/

@[expose] public section

namespace EvmSemantics
namespace Stateless

open EvmSemantics.Data.Bytes

----------------------------------------------------------------------------
-- Mainnet fork schedule
----------------------------------------------------------------------------

/-- The mainnet hard-fork schedule, block numbers up to the Merge and
    timestamps after it. The timestamps are the canonical mainnet
    activations (`alloy-hardforks`' `MAINNET_*_TIMESTAMP`). The
    blob-parameter-only forks BPO1/BPO2 change the blob schedule, not the
    EVM, so they map to `Osaka` here and are handled by
    `blobUpdateFraction`. -/
def mainnetFork (number timestamp : Nat) : Fork :=
  if timestamp ≥ 1764798551 then .Osaka
  else if timestamp ≥ 1746612311 then .Prague
  else if timestamp ≥ 1710338135 then .Cancun
  else if timestamp ≥ 1681338455 then .Shanghai
  else if number ≥ 15537394 then .Paris
  else if number ≥ 15050000 then .GrayGlacier
  else if number ≥ 13773000 then .ArrowGlacier
  else if number ≥ 12965000 then .London
  else if number ≥ 12244000 then .Berlin
  else if number ≥ 9200000 then .MuirGlacier
  else if number ≥ 9069000 then .Istanbul
  else if number ≥ 7280000 then .Petersburg
  else if number ≥ 4370000 then .Byzantium
  else if number ≥ 2675000 then .SpuriousDragon
  else if number ≥ 2463000 then .TangerineWhistle
  else if number ≥ 1150000 then .Homestead
  else .Frontier

/-- `BLOB_BASE_FEE_UPDATE_FRACTION` at `timestamp`: `3338477` at Cancun,
    `5007716` from Prague (EIP-7691), then retuned by the EIP-7892
    blob-parameter-only forks — `8346193` at BPO1 and `11684671` at
    BPO2. -/
def blobUpdateFraction (timestamp : Nat) : Nat :=
  if timestamp ≥ 1767747671 then 11684671
  else if timestamp ≥ 1765290071 then 8346193
  else if timestamp ≥ 1746612311 then 5007716
  else 3338477

/-- Target blob gas per block at `timestamp`: 3 blobs at Cancun, 6 from
    Prague, 10 at BPO1 and 14 at BPO2. -/
def blobTarget (timestamp : Nat) : Nat :=
  Tx.gasPerBlob *
    (if timestamp ≥ 1767747671 then 14
     else if timestamp ≥ 1765290071 then 10
     else if timestamp ≥ 1746612311 then 6
     else 3)

/-- Maximum blob gas per block at `timestamp`: 6 blobs at Cancun, 9 from
    Prague, 15 at BPO1 and 21 at BPO2. -/
def blobMax (timestamp : Nat) : Nat :=
  Tx.gasPerBlob *
    (if timestamp ≥ 1767747671 then 21
     else if timestamp ≥ 1765290071 then 15
     else if timestamp ≥ 1746612311 then 9
     else 6)

----------------------------------------------------------------------------
-- Block-level system contracts
----------------------------------------------------------------------------

/-- EIP-4788 beacon-roots contract. -/
def beaconRootsAddress : AccountAddress :=
  AccountAddress.ofNat 0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02

/-- EIP-2935 block-hash history contract (Prague+). -/
def historyStorageAddress : AccountAddress :=
  AccountAddress.ofNat 0x0000F90827F1C53a10cb7A02335B175320002935

/-- EIP-7002 withdrawal-requests contract (Prague+). -/
def withdrawalRequestAddress : AccountAddress :=
  AccountAddress.ofNat 0x00000961Ef480Eb55e80D19ad83579A64c007002

/-- EIP-7251 consolidation-requests contract (Prague+). -/
def consolidationRequestAddress : AccountAddress :=
  AccountAddress.ofNat 0x0000BBdDc7CE488642fb579F8B00f3a590007251

/-- The `SYSTEM_ADDRESS` that block-level system calls come from. -/
def systemAddress : AccountAddress :=
  AccountAddress.ofNat 0xfffffffffffffffffffffffffffffffffffffffe

/-- Gas budget a block-level system call runs with. -/
def systemCallGas : Nat := 30000000

----------------------------------------------------------------------------
-- Trie accounts
----------------------------------------------------------------------------

/-- An account as the world-state trie stores it. -/
structure TrieAccount where
  /-- Transaction count / creation count. -/
  nonce : Nat
  /-- Balance in wei. -/
  balance : Nat
  /-- Root of the account's storage trie. -/
  storageRoot : ByteArray
  /-- keccak of the account's code. -/
  codeHash : ByteArray
  deriving Inhabited

/-- Decode a trie account from `RLP([nonce, balance, storageRoot,
    codeHash])`. -/
def decodeTrieAccount (raw : ByteArray) : Except String TrieAccount := do
  match Rlp.decode raw with
  | some (.list [.bytes n, .bytes b, .bytes sr, .bytes ch]) =>
    pure { nonce := bytesToBigEndianNat n, balance := bytesToBigEndianNat b,
           storageRoot := sr, codeHash := ch }
  | _ => throw "stateless: malformed trie account"

/-- Re-encode a trie account. -/
def encodeTrieAccount (a : TrieAccount) : Except String ByteArray := do
  match Rlp.encodeRawList [← liftOpt (Rlp.encodeInt a.nonce),
                           ← liftOpt (Rlp.encodeInt a.balance),
                           ← liftOpt (Rlp.encodeBytes a.storageRoot),
                           ← liftOpt (Rlp.encodeBytes a.codeHash)] with
  | some e => pure e
  | none => throw "stateless: trie account too large to encode"
where
  /-- Turn an `Option`-valued RLP encoding into this monad's failure. -/
  liftOpt (o : Option ByteArray) : Except String ByteArray :=
    match o with
    | some e => .ok e
    | none => .error "stateless: RLP field too large to encode"

----------------------------------------------------------------------------
-- The witness
----------------------------------------------------------------------------

/-- The verified witness: the partial world-state trie, the per-account
    storage tries (keyed by hashed address, as a `Nat` so it can index a
    `HashMap`), the bytecodes by code hash, and the `BLOCKHASH` window
    the ancestor headers establish. -/
structure Witness where
  /-- The partial world-state trie. -/
  state : WitnessTrie.Trie
  /-- Storage tries by `keccak256(address)`. -/
  storage : Std.HashMap Nat WitnessTrie.Trie
  /-- Bytecodes by `keccak256(code)`. -/
  code : Std.HashMap Nat ByteArray
  /-- `(block number, block hash)` for every ancestor the witness
      proves. -/
  blockHashes : List (Nat × UInt256)
  deriving Inhabited

/-- `keccak256(address)`, the world-state trie key for an account. -/
def hashedAddress (a : AccountAddress) : ByteArray :=
  WitnessTrie.keccak (Rlp.addressBytes a)

/-- `keccak256(slot)`, a storage trie key. -/
def hashedSlot (k : UInt256) : ByteArray :=
  WitnessTrie.keccak (Rlp.uint256ToBytes32 k)

/-- Read the trie account at `a`. `none` means the state trie *proves*
    the account absent; `.unresolved` means the witness says nothing about
    that path, which is only acceptable for an address the execution never
    touches (see this module's header). -/
def witnessAccount (w : Witness) (a : AccountAddress) :
    Except String (Option (Option TrieAccount)) := do
  match WitnessTrie.probe w.state (hashedAddress a) with
  | .absent => pure (some none)
  | .value raw => pure (some (some (← decodeTrieAccount raw)))
  | .unresolved _ => pure none

/-- Read storage slot `k` of `a` from the witness. The stored value is an
    RLP-encoded integer and an absent key reads `0`; `none` means the
    witness does not prove this slot either way. -/
def witnessSlot (w : Witness) (a : AccountAddress) (ta : TrieAccount)
    (k : UInt256) : Except String (Option UInt256) := do
  let ha := bytesToBigEndianNat (hashedAddress a)
  match w.storage[ha]? with
  | none =>
    -- No storage trie shipped: a slot of an account with an empty
    -- storage trie is provably zero, anything else is unproven.
    if ta.storageRoot == WitnessTrie.emptyRoot then pure (some ⟨0⟩)
    else pure none
  | some st =>
    match WitnessTrie.probe st (hashedSlot k) with
    | .absent => pure (some ⟨0⟩)
    | .unresolved _ => pure none
    | .value raw =>
      match Rlp.decode raw with
      | some (.bytes v) => pure (some (UInt256.ofNat (bytesToBigEndianNat v)))
      | _ => throw "stateless: malformed storage value"

----------------------------------------------------------------------------
-- Demand sets
----------------------------------------------------------------------------

/-- The addresses and storage slots the verifier has resolved from the
    witness so far. Grows monotonically as execution reports what it
    read; see this module's header. -/
structure Demand where
  /-- Addresses whose accounts are materialized. -/
  accounts : Std.HashMap AccountAddress Unit
  /-- Storage slots that are materialized, as `(owner, slot)`. -/
  slots : Std.HashMap (AccountAddress × UInt256) Unit
  deriving Inhabited

namespace Demand

/-- The empty demand set. -/
def empty : Demand := { accounts := ∅, slots := ∅ }

/-- Total number of resolved entries — the measure whose growth drives
    the fixed-point loop. -/
def size (d : Demand) : Nat := d.accounts.size + d.slots.size

/-- Demand an account. -/
def addAccount (d : Demand) (a : AccountAddress) : Demand :=
  { d with accounts := d.accounts.insert a () }

/-- Demand a storage slot (and its owning account). -/
def addSlot (d : Demand) (a : AccountAddress) (k : UInt256) : Demand :=
  { d.addAccount a with slots := d.slots.insert (a, k) () }

/-- Demand several accounts. -/
def addAccounts (d : Demand) (as : List AccountAddress) : Demand :=
  as.foldl (fun acc a => acc.addAccount a) d

/-- Demand several slots. -/
def addSlots (d : Demand) (ks : List (AccountAddress × UInt256)) : Demand :=
  ks.foldl (fun acc (a, k) => acc.addSlot a k) d

/-- The slots demanded for one account. -/
def slotsOf (d : Demand) (a : AccountAddress) : List UInt256 :=
  d.slots.toList.filterMap (fun ((a', k), _) => if a' = a then some k else none)

end Demand

/-- The materialized pre-state: the `AccountMap` the EVM executes
    against, plus, per resolved address, the trie account it came from
    (`none` when the state trie proves the address absent) and whether
    the witness actually shipped its code. The latter two are what let
    the post-state pass rewrite a leaf correctly even for an account
    whose code was never needed. -/
structure PreState where
  /-- The world the block executes against. -/
  map : AccountMap
  /-- The trie accounts behind `map`, by address. -/
  tries : Std.HashMap AccountAddress (Option TrieAccount)
  /-- Addresses whose code hash is non-empty but whose code the witness
      did not ship. -/
  codeMissing : Std.HashMap AccountAddress Unit
  /-- Demanded addresses the witness does not prove either way. Harmless
      for a speculative seed; a witness defect if the execution turns out
      to read one (`checkResolved`). -/
  unresolvedAccounts : Std.HashMap AccountAddress Unit
  /-- Demanded slots the witness does not prove either way. -/
  unresolvedSlots : Std.HashMap (AccountAddress × UInt256) Unit
  deriving Inhabited

/-- Materialize the demanded accounts and slots from the witness.
    Addresses and slots the witness leaves unproven are recorded rather
    than rejected — the demand set is *speculative* until the fixed point
    tells us what execution really read. -/
def materialize (w : Witness) (d : Demand) : Except String PreState := do
  let mut map : AccountMap := AccountMap.empty
  let mut tries : Std.HashMap AccountAddress (Option TrieAccount) := ∅
  let mut codeMissing : Std.HashMap AccountAddress Unit := ∅
  let mut unresolvedAccounts : Std.HashMap AccountAddress Unit := ∅
  let mut unresolvedSlots : Std.HashMap (AccountAddress × UInt256) Unit := ∅
  for (a, _) in d.accounts.toList do
    match ← witnessAccount w a with
    | none => unresolvedAccounts := unresolvedAccounts.insert a ()
    | some none => tries := tries.insert a none
    | some (some ta) =>
      let mut code := ByteArray.empty
      if ta.codeHash ≠ Block.emptyCodeHash then
        match w.code[bytesToBigEndianNat ta.codeHash]? with
        | some c => code := c
        | none => codeMissing := codeMissing.insert a ()
      let mut storage : Storage := Storage.empty
      for k in d.slotsOf a do
        match ← witnessSlot w a ta k with
        | none => unresolvedSlots := unresolvedSlots.insert (a, k) ()
        | some v => if v.toNat ≠ 0 then storage := storage.set k v
      map := map.set a
        { nonce := UInt256.ofNat ta.nonce, balance := UInt256.ofNat ta.balance,
          code := code, storage := storage, tstorage := Storage.empty }
      tries := tries.insert a (some ta)
  -- EIP-7702: an account whose code is a delegation designator executes
  -- the *delegate's* code, so the delegate has to be resolved as well.
  -- Inside the step loop `resolveStep` picks this up (a call warms the
  -- delegate), but a transaction whose recipient is delegated enters its
  -- frame from `buildInitState`, outside the loop — and would otherwise
  -- run with no code at all.
  for (a, acc) in map.toList do
    match EVM.delegationTarget acc.code with
    | none => pure ()
    | some target =>
      if !map.contains target then
        match ← witnessAccount w target with
        | none => unresolvedAccounts := unresolvedAccounts.insert target ()
        | some none => tries := tries.insert target none
        | some (some ta) =>
          let mut code := ByteArray.empty
          if ta.codeHash ≠ Block.emptyCodeHash then
            match w.code[bytesToBigEndianNat ta.codeHash]? with
            | some c => code := c
            | none => codeMissing := codeMissing.insert target ()
          map := map.set target
            { nonce := UInt256.ofNat ta.nonce,
              balance := UInt256.ofNat ta.balance, code := code,
              storage := Storage.empty, tstorage := Storage.empty }
          tries := tries.insert target (some ta)
      let _ := a
  pure { map, tries, codeMissing, unresolvedAccounts, unresolvedSlots }

/-- Whether `a` is an address the EVM warms *without* reading its state:
    the precompiles, which EIP-2929 makes unconditionally warm at the
    start of every transaction, and `SYSTEM_ADDRESS`, which block-level
    system calls warm as their caller. Their presence in an accessed set
    therefore does not imply the block read them, so a witness has no
    reason to prove them — and since each of them is empty in practice, a
    host that *did* see a read of one would have proved it.

    The other pre-warmed-without-read entries are a transaction's own
    EIP-2930 access list, which is a *hint*: it buys cheaper access to
    addresses and slots the transaction may or may not go on to touch.
    Those are supplied separately (`preWarmed`) because they vary per
    block. -/
def warmedWithoutRead (a : AccountAddress) : Bool :=
  a = systemAddress ∨ a.val = 0x100 ∨ (1 ≤ a.val ∧ a.val ≤ 0x11)

/-- Everything the block's access lists pre-warm: addresses and slots the
    EVM marks warm before execution, whether or not it ever reads
    them. -/
def preWarmedByAccessLists (i : Input) :
    Std.HashMap AccountAddress Unit ×
      Std.HashMap (AccountAddress × UInt256) Unit := Id.run do
  let mut accounts : Std.HashMap AccountAddress Unit := ∅
  let mut slots : Std.HashMap (AccountAddress × UInt256) Unit := ∅
  for t in i.transactions do
    for it in t.accessList do
      let a := AccountAddress.ofNat (bytesToBigEndianNat it.address)
      accounts := accounts.insert a ()
      for k in it.storageKeys do
        slots := slots.insert (a, UInt256.ofNat (bytesToBigEndianNat k)) ()
  return (accounts, slots)

/-- Check that everything the block read was proved by the witness. This
    is the stateless-verification counterpart of openvm-eth's
    `NodeNotResolved` error: there, a read that walks into an unresolved
    node fails on the spot; here reads are served from a pre-materialized
    map, so the same condition is checked once the fixed point has told
    us which reads happened.

    The EIP-2929 accessed sets are the read record, minus the addresses
    `warmedWithoutRead` names. Note that this check is a *refinement*, not
    the only line of defence: an unproven account is materialized as
    empty, so if its true state mattered the post-state root would
    diverge and the final root check would reject the block anyway. -/
def checkResolved (pre : PreState) (i : Input) (accounts : List AccountAddress)
    (slots : List (AccountAddress × UInt256)) : Except String Unit := do
  let (warmAccounts, warmSlots) := preWarmedByAccessLists i
  for a in accounts do
    if pre.unresolvedAccounts.contains a ∧ !warmedWithoutRead a ∧
       !warmAccounts.contains a then
      throw s!"stateless: the witness does not prove account {a.val}, which \
               the block reads"
  for (a, k) in slots do
    if pre.unresolvedSlots.contains (a, k) ∧ !warmSlots.contains (a, k) then
      throw s!"stateless: the witness does not prove slot {k.toNat} of \
               account {a.val}, which the block reads"

----------------------------------------------------------------------------
-- Resolving state during execution
----------------------------------------------------------------------------

/-- How many of the accessed sets' newest entries a single step can
    contribute. A step warms at most a handful of addresses (a CALL warms
    its target and, under EIP-7702, that target's delegate) and one
    storage slot, so scanning a small window of the (prepended) accessed
    lists finds everything the step just touched — without walking lists
    that grow to hundreds of entries over a transaction. -/
def warmWindow : Nat := 16

/-- Install `acc` at `a` in both the live world and the pre-transaction
    snapshot that SSTORE's gas rules read as the slot's "original" value.
    Used only for addresses absent from both, so it never overwrites a
    change execution has already made. -/
def installAccount (s : EVM.State) (a : AccountAddress) (acc : Account) :
    EVM.State :=
  { s with
      accountMap := s.accountMap.set a acc
      substate :=
        { s.substate with
            originalAccountMap := s.substate.originalAccountMap.set a acc } }

/-- Resolve `a` from the witness into `s`. An address the witness does not
    prove is installed as the empty account — which is what reading it
    would have yielded anyway — so that the resolver makes progress; a
    witness that omits state the block truly depends on is then caught by
    the post-state root check. -/
def resolveAccountInto (w : Witness) (s : EVM.State) (a : AccountAddress) :
    EVM.State :=
  let acc :=
    match witnessAccount w a with
    | .ok (some (some ta)) =>
      let code :=
        if ta.codeHash == Block.emptyCodeHash then ByteArray.empty
        else (w.code[bytesToBigEndianNat ta.codeHash]?).getD ByteArray.empty
      { nonce := UInt256.ofNat ta.nonce, balance := UInt256.ofNat ta.balance,
        code := code, storage := Storage.empty, tstorage := Storage.empty }
    | _ => Account.empty
  installAccount s a acc

/-- Resolve storage slot `k` of `a` from the witness into `s`, leaving any
    value execution has already written alone. -/
def resolveSlotInto (w : Witness) (s : EVM.State) (a : AccountAddress)
    (k : UInt256) : EVM.State :=
  let s := if s.accountMap.contains a then s else resolveAccountInto w s a
  let v :=
    match witnessAccount w a with
    | .ok (some (some ta)) =>
      match witnessSlot w a ta k with
      | .ok (some v) => v
      | _ => ⟨0⟩
    | _ => ⟨0⟩
  let acc := s.accountMap a
  let orig := s.substate.originalAccountMap a
  { s with
      accountMap := s.accountMap.set a { acc with storage := acc.storage.set k v }
      substate :=
        { s.substate with
            originalAccountMap :=
              s.substate.originalAccountMap.set a
                { orig with storage := orig.storage.set k v } } }

/-- The state the *next* opcode names outright: the address operand of an
    account-touching instruction, or the slot operand of `SLOAD`/`SSTORE`.

    This complements the trial-step method below, and is what makes the
    resolver correct rather than merely usually-right. A step that runs
    out of gas *computing its own cost* never reaches the point where it
    warms its operand — and the archetypal case is exactly the one that
    matters here: `CALL`'s cost includes the `G_newaccount` surcharge iff
    the target is empty, so an unresolved target is charged 25000 gas it
    does not owe, runs out of gas, and reports no accessed address for the
    trial to learn from. Reading the operand off the stack breaks that
    circularity. -/
def structuralReads (s : EVM.State) :
    List AccountAddress × List (AccountAddress × UInt256) :=
  let code := s.executionEnv.code
  let pc := s.pc.toNat
  if pc ≥ code.size then ([], [])
  else
    let stk := s.stack
    let addrAt (n : Nat) : List AccountAddress :=
      match stk[n]? with
      | some v => [AccountAddress.ofUInt256 v]
      | none => []
    match code[pc]!.toNat with
    -- BALANCE, EXTCODESIZE, EXTCODECOPY, EXTCODEHASH, SELFDESTRUCT.
    | 0x31 | 0x3b | 0x3c | 0x3f | 0xff => (addrAt 0, [])
    -- CALL, CALLCODE, DELEGATECALL, STATICCALL: `[gas, address, …]`.
    | 0xf1 | 0xf2 | 0xf4 | 0xfa => (addrAt 1, [])
    -- SLOAD / SSTORE, against the executing account.
    | 0x54 | 0x55 =>
      match stk[0]? with
      | some k => ([], [(s.executionEnv.address, k)])
      | none => ([], [])
    | _ => ([], [])

/-- Fill in whatever the next step is about to read.

    The step itself says what that is: `stepF` warms every account and
    storage slot it touches (EIP-2929 prices reads by warmth, so the
    bookkeeping is already there), so trial-stepping and looking at the
    newest entries of the accessed sets identifies the reads without
    duplicating `stepF`'s opcode dispatch. Anything missing from the world
    is resolved from the witness and the trial is repeated, because a
    resolved value can change *which* address the step goes on to touch (a
    CALL whose target came from storage, say). The trial's result is
    discarded; `Tx.run` performs the real step on the returned state.

    Reads outside the step loop — the sender's nonce and balance, the
    recipient, the fee recipient, the EIP-7702 authorities — are not
    covered here and are seeded into the pre-state instead
    (`seedDemand`). -/
partial def resolveStep (w : Witness) (s : EVM.State) : EVM.State :=
  let (structAccounts, structSlots) := structuralReads s
  let s := structAccounts.foldl (fun st a =>
    if st.accountMap.contains a then st else resolveAccountInto w st a) s
  let s := structSlots.foldl (fun st (a, k) =>
    if (st.accountMap a).storage.contains k then st else resolveSlotInto w st a k) s
  let trial := EVM.stepF s
  let newAccounts :=
    (trial.substate.accessedAccounts.take warmWindow).filter
      (fun a => !s.accountMap.contains a)
  let newSlots :=
    (trial.substate.accessedStorageKeys.take warmWindow).filter
      (fun (a, k) => !(s.accountMap a).storage.contains k)
  if newAccounts.isEmpty ∧ newSlots.isEmpty then s
  else
    let s := newAccounts.foldl (fun st a => resolveAccountInto w st a) s
    let s := newSlots.foldl (fun st (a, k) => resolveSlotInto w st a k) s
    resolveStep w s

----------------------------------------------------------------------------
-- EIP-7685 execution requests
----------------------------------------------------------------------------

/-- EIP-6110 deposit contract. -/
def depositContractAddress : AccountAddress :=
  AccountAddress.ofNat 0x00000000219ab540356cbb839cbe05303d7705fa

/-- `DepositEvent`'s topic, i.e. `keccak256("DepositEvent(bytes,bytes,bytes,
    bytes,bytes)")`. -/
def depositEventTopic : ByteArray :=
  Rlp.uint256ToBytes32 (UInt256.ofNat
    0x649bbc62d0e31342afea4e5cd82d4049e7e1ee912fc0889aa790803be39038c5)

/-- EIP-7685 request type bytes. -/
def depositRequestType : UInt8 := 0x00

/-- EIP-7002 withdrawal-request type byte. -/
def withdrawalRequestType : UInt8 := 0x01

/-- EIP-7251 consolidation-request type byte. -/
def consolidationRequestType : UInt8 := 0x02

/-- Extract an EIP-6110 deposit request from a `DepositEvent` log's data.

    The log is ABI-encoded as five dynamic `bytes` fields, but every one
    of them has a fixed length, so the payload's layout is constant: the
    validator public key at 192, the withdrawal credentials at 288, the
    amount at 352, the signature at 416 and the deposit index at 544. The
    request is their concatenation — the flat 192-byte encoding EIP-6110
    defines. -/
def depositRequestOfLog (data : ByteArray) : Except String ByteArray := do
  if data.size < 576 then
    throw s!"stateless: deposit log data is {data.size} bytes, expected 576"
  pure (data.extract 192 240 ++ data.extract 288 320 ++ data.extract 352 360
        ++ data.extract 416 512 ++ data.extract 544 552)

/-- Every deposit request the block's receipts log, in order. -/
def depositRequests (receipts : Array Block.Receipt) :
    Except String ByteArray := do
  let mut out := ByteArray.empty
  for r in receipts do
    for l in r.logs do
      if l.address.toList = (Rlp.addressBytes depositContractAddress).toList ∧
         l.topics.size > 0 ∧ l.topics[0]!.toList = depositEventTopic.toList then
        out := out ++ (← depositRequestOfLog l.data)
  pure out

/-- EIP-7685 `requests_hash`: `sha256` over the `sha256` of each non-empty
    request list, in type order. A list whose only content would be its
    type byte contributes nothing, so a block with no requests at all
    hashes the empty string. -/
def requestsHash (deposits withdrawals consolidations : ByteArray) :
    ByteArray :=
  let one (ty : UInt8) (body : ByteArray) : ByteArray :=
    if body.size = 0 then ByteArray.empty
    else Crypto.Sha256.hash (ByteArray.mk #[ty] ++ body)
  Crypto.Sha256.hash
    (one depositRequestType deposits
      ++ one withdrawalRequestType withdrawals
      ++ one consolidationRequestType consolidations)

----------------------------------------------------------------------------
-- Execution
----------------------------------------------------------------------------

/-- What one block run produced: the post-state world, the receipts, the
    total gas used, and the state the run read (so the caller can grow
    the demand set). -/
structure BlockRun where
  /-- The world after the whole block. -/
  map : AccountMap
  /-- One receipt per transaction, in order. -/
  receipts : Array Block.Receipt
  /-- Total gas used by the block's transactions. -/
  gasUsed : Nat
  /-- Every account the run accessed. -/
  accounts : List AccountAddress
  /-- Every storage slot the run accessed. -/
  slots : List (AccountAddress × UInt256)
  /-- EIP-7002 withdrawal requests, as the system call returned them. -/
  withdrawalRequests : ByteArray
  /-- EIP-7251 consolidation requests, as the system call returned them. -/
  consolidationRequests : ByteArray
  deriving Inhabited

/-- Build the EVM's view of the block header. `blockHash` answers
    `BLOCKHASH` from the verified ancestor window and `0` outside it,
    which is also what a node does. -/
def execHeader (w : Witness) (h : Block.Header) (fork : Fork) : BlockHeader :=
  let hashes := w.blockHashes
  { coinbase := AccountAddress.ofNat (bytesToBigEndianNat h.beneficiary)
    timestamp := UInt256.ofNat h.timestamp
    number := UInt256.ofNat h.number
    prevRandao :=
      if fork ≥ .Paris then UInt256.ofNat (bytesToBigEndianNat h.mixHash)
      else UInt256.ofNat h.difficulty
    gasLimit := UInt256.ofNat h.gasLimit
    baseFeePerGas := UInt256.ofNat (h.baseFeePerGas.getD 0)
    chainId := ⟨1⟩
    blobBaseFee :=
      UInt256.ofNat (Block.fakeExponential 1 (h.excessBlobGas.getD 0)
        (blobUpdateFraction h.timestamp))
    blockHash := fun n =>
      match hashes.find? (fun (num, _) => num = n.toNat) with
      | some (_, bh) => bh
      | none => ⟨0⟩ }

/-- Run a block-level system call: execute `target`'s code with
    `calldata`, as `SYSTEM_ADDRESS`, committing its state writes but with
    none of the transaction-level accounting. Returns the new world, the
    call's return data (which EIP-7002/7251 use as their request list)
    and the state the call read. A target with no code is a no-op; a
    failing call leaves the world unchanged. -/
def systemCall (w : Witness) (m : AccountMap) (header : BlockHeader)
    (fork : Fork) (target : AccountAddress) (calldata : ByteArray) :
    AccountMap × ByteArray × List AccountAddress ×
      List (AccountAddress × UInt256) :=
  let code := (m target).code
  if code.size == 0 then (m, ByteArray.empty, [target], [])
  else
    let execEnv : ExecutionEnv :=
      { address := target, origin := systemAddress, caller := systemAddress,
        weiValue := ⟨0⟩, calldata := calldata, code := code, codeAddr := target,
        gasPrice := ⟨0⟩, header := header, depth := 0,
        permitStateMutation := true, blobVersionedHashes := #[], fork := fork }
    let s0 : EVM.State :=
      { toMachineState :=
          { gasAvailable := systemCallGas, activeWords := ⟨0⟩, memory := .empty,
            returnData := .empty, hReturn := .empty }
        accountMap := m
        substate :=
          { Substate.empty with
              originalAccountMap := m
              accessedAccounts := [systemAddress, target] }
        executionEnv := execEnv
        pc := ⟨0⟩, stack := [], execLength := 0, halt := .Running }
    match Tx.run s0 (2 * systemCallGas + 100000) (resolveStep w) with
    | .ok sf =>
      -- `SYSTEM_ADDRESS` is a pseudo-account: the system call pre-warms
      -- it for gas accounting and the system contracts only ever compare
      -- it against `CALLER`, so its *state* is never read and a witness
      -- has no reason to prove it. Drop it from the reported read set.
      let reads := sf.substate.accessedAccounts.filter (· ≠ systemAddress)
      let slots := sf.substate.accessedStorageKeys
      match sf.halt with
      | .Exception _ => (m, ByteArray.empty, reads, slots)
      | _ => (sf.accountMap, sf.hReturn, reads, slots)
    | .error _ => (m, ByteArray.empty, [target], [])

/-- Build the semantics' `Tx.Transaction` from a wire transaction, its
    recovered sender and the block's base fee. The effective gas price of
    a fee-market transaction is `min(maxFee, baseFee + maxPriorityFee)`,
    which is what the sender is charged and what the coinbase's tip is
    computed from. -/
def buildTx (t : Block.Tx) (sender : AccountAddress) (baseFee : Nat)
    (auths : List Tx.Authorization) : Tx.Transaction :=
  let gasPrice :=
    if t.txType = 0 ∨ t.txType = 1 then t.gasPrice
    else Nat.min t.maxFeePerGas (baseFee + t.maxPriorityFeePerGas)
  { sender := sender
    recipient :=
      match t.to with
      | .create => none
      | .call a => some (AccountAddress.ofNat (bytesToBigEndianNat a))
    value := UInt256.ofNat t.value
    data := t.input
    gasLimit := t.gasLimit
    gasPrice := UInt256.ofNat gasPrice
    nonce := UInt256.ofNat t.nonce
    accessList := t.accessList.toList.map (fun it =>
      (AccountAddress.ofNat (bytesToBigEndianNat it.address),
       it.storageKeys.toList.map (fun k =>
         UInt256.ofNat (bytesToBigEndianNat k))))
    maxFeePerBlobGas := UInt256.ofNat t.maxFeePerBlobGas
    authList := auths }

/-- Execute the whole block against a materialized pre-state. -/
def runBlock (w : Witness) (i : Input) (senders : Array AccountAddress)
    (auths : Array (List Tx.Authorization)) (pre : PreState) :
    Except String BlockRun := do
  let h := i.header
  let fork := mainnetFork h.number h.timestamp
  let header := execHeader w h fork
  let baseFee := h.baseFeePerGas.getD 0
  let mut m := pre.map
  let mut accounts : List AccountAddress := [header.coinbase]
  let mut slots : List (AccountAddress × UInt256) := []
  -- EIP-4788: record the parent beacon block root (Cancun+).
  if fork ≥ .Cancun then
    match h.parentBeaconBlockRoot with
    | some root =>
      let (m', _, as, ks) := systemCall w m header fork beaconRootsAddress root
      m := m'; accounts := as ++ accounts; slots := ks ++ slots
    | none => pure ()
  -- EIP-2935: record the parent block hash (Prague+).
  if fork ≥ .Prague then
    let (m', _, as, ks) :=
      systemCall w m header fork historyStorageAddress h.parentHash
    m := m'; accounts := as ++ accounts; slots := ks ++ slots
  -- The transactions, in order.
  let mut receipts : Array Block.Receipt := #[]
  let mut cumulative := 0
  for idx in [0:i.transactions.size] do
    let t := i.transactions[idx]!
    let tx := buildTx t senders[idx]! baseFee auths[idx]!
    let blobHashes := t.blobHashes.map (fun b =>
      UInt256.ofNat (bytesToBigEndianNat b))
    let fuel := 2 * t.gasLimit + 100000
    let res := Tx.execute m header tx fork fuel blobHashes
      (applyReward := false) (resolve := resolveStep w)
    match res.outcome with
    | .fuelExhausted =>
      throw s!"stateless: transaction {idx} exhausted the evaluator's fuel"
    | _ => pure ()
    if res.rejected then
      throw s!"stateless: transaction {idx} is invalid (rejected before \
               execution), so the block cannot be valid"
    m := res.finalAccounts
    accounts := res.finalSubstate.accessedAccounts ++ accounts
    slots := res.finalSubstate.accessedStorageKeys ++ slots
    cumulative := cumulative + res.gasUsed
    let succeeded := match res.outcome with | .success => true | _ => false
    receipts := receipts.push
      { txType := t.txType
        status := if succeeded then 1 else 0
        cumulativeGasUsed := cumulative
        logs :=
          if succeeded then res.finalSubstate.logSeries.map Block.Log.ofEntry
          else #[] }
  -- End-of-block request system calls (Prague+).
  let mut withdrawalRequests := ByteArray.empty
  let mut consolidationRequests := ByteArray.empty
  if fork ≥ .Prague then
    let (m1, out1, as1, ks1) :=
      systemCall w m header fork withdrawalRequestAddress ByteArray.empty
    m := m1; accounts := as1 ++ accounts; slots := ks1 ++ slots
    withdrawalRequests := out1
    let (m2, out2, as2, ks2) :=
      systemCall w m header fork consolidationRequestAddress ByteArray.empty
    m := m2; accounts := as2 ++ accounts; slots := ks2 ++ slots
    consolidationRequests := out2
  -- Withdrawals (EIP-4895): credit `amount` Gwei to each recipient.
  match i.withdrawals with
  | some ws =>
    for wd in ws do
      let addr := AccountAddress.ofNat (bytesToBigEndianNat wd.address)
      accounts := addr :: accounts
      let wei := wd.amount * 1000000000
      if wei ≠ 0 then
        let acc := m addr
        m := m.set addr { acc with balance := acc.balance + UInt256.ofNat wei }
  | none => pure ()
  -- The pre-Merge block subsidy (zero from Paris onwards).
  m := Tx.applyBlockReward m header.coinbase fork
  pure { map := m, receipts, gasUsed := cumulative, accounts, slots,
         withdrawalRequests, consolidationRequests }

----------------------------------------------------------------------------
-- The post-state
----------------------------------------------------------------------------

/-- Whether two accounts differ in anything the world trie commits to:
    nonce, balance, code, or any storage slot either of them binds. -/
def accountChanged (a b : Account) : Bool :=
  if a.nonce ≠ b.nonce ∨ a.balance ≠ b.balance ∨ a.code.toList ≠ b.code.toList
  then true
  else
    let keys := (a.storage.toList.map (·.1)) ++ (b.storage.toList.map (·.1))
    keys.any (fun k => a.storage k ≠ b.storage k)

/-- Apply an account's storage diff to its storage trie and return the new
    storage root. Slots that became zero are deleted, per the Yellow
    Paper's convention that a zero slot is absent from the trie. -/
def updateStorage (w : Witness) (a : AccountAddress) (ta : Option TrieAccount)
    (pre post : Storage) : Except String (ByteArray × Witness) := do
  let ha := bytesToBigEndianNat (hashedAddress a)
  let keys := (pre.toList.map (·.1)) ++ (post.toList.map (·.1))
  let changed := keys.filter (fun k => pre k ≠ post k)
  if changed.isEmpty then
    let root :=
      match ta with
      | some t => t.storageRoot
      | none => WitnessTrie.emptyRoot
    pure (root, w)
  else
    let trie ←
      match w.storage[ha]? with
      | some t => pure t
      | none =>
        -- A brand-new account (or one with an empty storage trie) starts
        -- from the empty trie; anything else would need a witness.
        match ta with
        | none => pure WitnessTrie.empty
        | some t =>
          if t.storageRoot == WitnessTrie.emptyRoot then pure WitnessTrie.empty
          else throw s!"stateless: no storage trie for modified account {a.val}"
    let mut t := trie
    for k in changed do
      let v := post k
      let key := hashedSlot k
      if v.toNat = 0 then
        let (_, t') ← StateT.run (WitnessTrie.delete key) t
        t := t'
      else
        match Rlp.encodeInt v.toNat with
        | none => throw "stateless: storage value too large to encode"
        | some enc =>
          let (_, t') ← StateT.run (WitnessTrie.insert key enc) t
          t := t'
    pure (WitnessTrie.rootHash t, { w with storage := w.storage.insert ha t })

/-- Apply the whole block's state diff to the witness tries and return the
    resulting world-state root.

    An account whose post-state is *empty* (zero nonce, zero balance, no
    code) is deleted from the trie, which is EIP-161's touched-empty rule:
    from Spurious Dragon onwards no empty account may remain, and an
    account that was already absent compares equal to empty here and so is
    left alone. An account whose code the witness never shipped keeps its
    original code hash unless execution actually replaced its code.

    Storage is diffed slot by slot, which is right for every account that
    keeps its identity but *not* for one destroyed and recreated within a
    single transaction: that account's storage trie must be reset
    wholesale, and slots this witness never resolved would survive the
    diff. EIP-6780 (Cancun) confines `SELFDESTRUCT`'s deletion to accounts
    created in the same transaction, whose storage trie is empty anyway,
    so the case cannot arise on any fork this verifier targets; a
    pre-Cancun block would need the destroyed set threaded through from
    `Tx.execute`'s substate. -/
def applyDiff (w : Witness) (pre : PreState) (post : AccountMap) :
    Except String ByteArray := do
  let addrs :=
    ((pre.tries.toList.map (·.1)) ++ (post.toList.map (·.1))).eraseDups
  let mut wit := w
  let mut state := w.state
  for a in addrs do
    let preAcc := pre.map a
    let postAcc := post a
    if !accountChanged preAcc postAcc then continue
    let ta := (pre.tries[a]?).getD none
    let key := hashedAddress a
    if postAcc.nonce.toNat = 0 ∧ postAcc.balance.toNat = 0 ∧
       postAcc.code.size = 0 then
      let (_, s') ← StateT.run (WitnessTrie.delete key) state
      state := s'
    else
      let (sroot, wit') ← updateStorage wit a ta preAcc.storage postAcc.storage
      wit := wit'
      let codeHash :=
        if postAcc.code.toList = preAcc.code.toList then
          match ta with
          | some t => t.codeHash
          | none =>
            if postAcc.code.size = 0 then Block.emptyCodeHash
            else WitnessTrie.keccak postAcc.code
        else if postAcc.code.size = 0 then Block.emptyCodeHash
        else WitnessTrie.keccak postAcc.code
      let leaf ← encodeTrieAccount
        { nonce := postAcc.nonce.toNat, balance := postAcc.balance.toNat,
          storageRoot := sroot, codeHash := codeHash }
      let (_, s') ← StateT.run (WitnessTrie.insert key leaf) state
      state := s'
  pure (WitnessTrie.rootHash state)

----------------------------------------------------------------------------
-- Ancestor headers and the header consensus checks
----------------------------------------------------------------------------

/-- Check the ancestor headers form a consecutive, hash-linked chain back
    from the block being verified, and return the `BLOCKHASH` window they
    prove. Each ancestor must hash to the `parentHash` of the header
    after it, which is what makes the parent `stateRoot` — the anchor for
    the whole witness — trustworthy. -/
def verifyAncestors (i : Input) : Except String (List (Nat × UInt256)) := do
  let mut out : List (Nat × UInt256) := []
  let mut child := i.header
  for a in i.ancestorHeaders do
    if a.number + 1 ≠ child.number then
      throw s!"stateless: non-consecutive headers {a.number} -> {child.number}"
    match a.hash with
    | none => throw "stateless: ancestor header does not encode"
    | some ah =>
      if ah.toList ≠ child.parentHash.toList then
        throw s!"stateless: ancestor {a.number} does not hash to its child's \
                 parentHash"
      out := (a.number, UInt256.ofNat (bytesToBigEndianNat ah)) :: out
    child := a
  pure out

/-- The header checks a node performs *before* executing the block: the
    body commitments (ommers hash, transactions root, withdrawals root),
    the blob-gas accounting, and the header's own well-formedness. -/
def checkHeaderPreExecution (i : Input) : Except String Unit := do
  let h := i.header
  let fork := mainnetFork h.number h.timestamp
  if h.extraData.size > 32 then
    throw s!"stateless: extraData is {h.extraData.size} bytes (max 32)"
  if h.gasUsed > h.gasLimit then
    throw s!"stateless: gasUsed {h.gasUsed} exceeds gasLimit {h.gasLimit}"
  if fork ≥ .London ∧ h.baseFeePerGas.isNone then
    throw "stateless: post-London header without a base fee"
  match Block.ommersHash i.ommers with
  | none => throw "stateless: ommer list does not encode"
  | some oh =>
    if oh.toList ≠ h.ommersHash.toList then
      throw "stateless: ommers hash mismatch"
  match Block.transactionsRoot i.transactions with
  | none => throw "stateless: transaction list does not encode"
  | some tr =>
    if tr.toList ≠ h.transactionsRoot.toList then
      throw "stateless: transactions root mismatch"
  match i.withdrawals, h.withdrawalsRoot with
  | some ws, some wr =>
    match Block.withdrawalsRoot ws with
    | none => throw "stateless: withdrawal list does not encode"
    | some computed =>
      if computed.toList ≠ wr.toList then
        throw "stateless: withdrawals root mismatch"
  | none, none => pure ()
  | _, _ => throw "stateless: withdrawals and withdrawalsRoot disagree"
  -- EIP-4844 blob gas: the header must account for exactly the blobs the
  -- block's transactions carry, and stay within the fork's per-block cap.
  if fork ≥ .Cancun then
    let blobs := i.transactions.foldl (fun n t => n + t.blobHashes.size) 0
    let used := blobs * Tx.gasPerBlob
    if h.blobGasUsed.getD 0 ≠ used then
      throw s!"stateless: header blobGasUsed {h.blobGasUsed.getD 0} but the \
               transactions carry {used}"
    if used > blobMax h.timestamp then
      throw s!"stateless: blob gas {used} exceeds the per-block cap"

/-- The header checks a node performs *after* executing the block. -/
def checkHeaderPostExecution (i : Input) (run : BlockRun) :
    Except String Unit := do
  let h := i.header
  if run.gasUsed ≠ h.gasUsed then
    throw s!"stateless: computed gasUsed {run.gasUsed}, header says {h.gasUsed}"
  match Block.receiptsRoot run.receipts with
  | none => throw "stateless: receipt list does not encode"
  | some rr =>
    if rr.toList ≠ h.receiptsRoot.toList then
      throw s!"stateless: receipts root mismatch (computed \
               {Hex.bytesToHex rr})"
  let bloom := run.receipts.foldl
    (fun b r => Block.bloomOr b (Block.logsBloom r.logs))
    (ByteArray.mk (Array.replicate 256 0))
  if bloom.toList ≠ h.logsBloom.toList then
    throw "stateless: logs bloom mismatch"
  -- EIP-7685: the header commits to the block's execution requests —
  -- EIP-6110 deposits (read out of the receipts' logs), EIP-7002
  -- withdrawal requests and EIP-7251 consolidation requests (returned by
  -- their end-of-block system calls).
  match h.requestsHash with
  | none => pure ()
  | some expected =>
    let deposits ← depositRequests run.receipts
    let computed := requestsHash deposits run.withdrawalRequests
      run.consolidationRequests
    if computed.toList ≠ expected.toList then
      throw s!"stateless: requests hash mismatch (computed \
               {Hex.bytesToHex computed})"

----------------------------------------------------------------------------
-- The driver
----------------------------------------------------------------------------

/-- What a successful verification establishes. -/
structure Report where
  /-- The verified block's hash — the guest's public output. -/
  blockHash : ByteArray
  /-- The block number. -/
  number : Nat
  /-- Total gas the block used. -/
  gasUsed : Nat
  /-- How many execution passes the witness resolution needed. -/
  passes : Nat
  /-- How many accounts and storage slots were resolved from the
      witness. -/
  resolved : Nat × Nat
  /-- Accounts whose code the witness did not ship (their leaves keep
      their original code hash; see the module header). -/
  codeMissing : Nat
  /-- Per-transaction `(status, gas used)`, in block order. -/
  txs : Array (Nat × Nat)
  deriving Inhabited

/-- Build and verify the witness state: decode the world trie and every
    storage trie, and check each root against what the state commits
    to. -/
def buildWitness (i : Input) (blockHashes : List (Nat × UInt256)) :
    Except String Witness := do
  let (_, stateBytes) := i.parentState.stateTrie
  let state ← WitnessTrie.decode stateBytes
  let expected := i.parentHeader.stateRoot
  let got := WitnessTrie.rootHash state
  if got.toList ≠ expected.toList then
    throw s!"stateless: parent state root mismatch: got {Hex.bytesToHex got}, \
             expected {Hex.bytesToHex expected}"
  let mut storage : Std.HashMap Nat WitnessTrie.Trie := ∅
  for (ha, _, bytes) in i.parentState.storageTries do
    let t ← WitnessTrie.decode bytes
    let expectedRoot ←
      match ← WitnessTrie.lookup state ha with
      | none => pure WitnessTrie.emptyRoot
      | some raw => pure (← decodeTrieAccount raw).storageRoot
    if (WitnessTrie.rootHash t).toList ≠ expectedRoot.toList then
      throw s!"stateless: storage root mismatch for hashed account \
               {Hex.bytesToHex ha}"
    storage := storage.insert (bytesToBigEndianNat ha) t
  let mut code : Std.HashMap Nat ByteArray := ∅
  for b in i.bytecodes do
    code := code.insert (bytesToBigEndianNat (WitnessTrie.keccak b.code)) b.code
  pure { state, storage, code, blockHashes }

/-- The addresses and slots the block names outright — the seed of the
    resolution fixed point (see the module header). Everything else is
    discovered from what execution reports it read. -/
def seedDemand (i : Input) (senders : Array AccountAddress)
    (authorities : Array (List Tx.Authorization)) : Demand := Id.run do
  let h := i.header
  let mut d := Demand.empty
  d := d.addAccount (AccountAddress.ofNat (bytesToBigEndianNat h.beneficiary))
  d := d.addAccounts [beaconRootsAddress, historyStorageAddress,
                      withdrawalRequestAddress, consolidationRequestAddress,
                      systemAddress]
  -- The precompiles: they run code-free, but a call still reads the
  -- account (and can create it by transferring value).
  for n in [1:18] do
    d := d.addAccount (AccountAddress.ofNat n)
  d := d.addAccount (AccountAddress.ofNat 0x100)
  for s in senders do d := d.addAccount s
  for idx in [0:i.transactions.size] do
    let t := i.transactions[idx]!
    match t.to with
    | .call a =>
      d := d.addAccount (AccountAddress.ofNat (bytesToBigEndianNat a))
    | .create =>
      -- The address a creating transaction will occupy, which the
      -- collision check reads before any code runs.
      match Rlp.encodeAddrNonce senders[idx]! t.nonce with
      | some enc =>
        let digest := WitnessTrie.keccak enc
        d := d.addAccount
          (AccountAddress.ofNat (bytesToBigEndianNat (digest.extract 12 32)))
      | none => pure ()
    for it in t.accessList do
      let a := AccountAddress.ofNat (bytesToBigEndianNat it.address)
      d := d.addAccount a
      for k in it.storageKeys do
        d := d.addSlot a (UInt256.ofNat (bytesToBigEndianNat k))
    for auth in authorities[idx]! do
      d := d.addAccounts [auth.authority, auth.address]
  match i.withdrawals with
  | some ws =>
    for wd in ws do
      d := d.addAccount (AccountAddress.ofNat (bytesToBigEndianNat wd.address))
  | none => pure ()
  return d

/-- Recover every transaction's sender and every authorization's
    authority. -/
def recoverSenders (i : Input) :
    Except String (Array AccountAddress × Array (List Tx.Authorization)) := do
  let mut senders : Array AccountAddress := Array.mkEmpty i.transactions.size
  let mut auths : Array (List Tx.Authorization) :=
    Array.mkEmpty i.transactions.size
  for idx in [0:i.transactions.size] do
    let t := i.transactions[idx]!
    match t.sender with
    | none => throw s!"stateless: cannot recover sender of transaction {idx}"
    | some s =>
      senders := senders.push (AccountAddress.ofNat (bytesToBigEndianNat s))
    let mut list : List Tx.Authorization := []
    for a in t.authList do
      match Block.Tx.authorityOf a with
      | none =>
        throw s!"stateless: cannot recover an authority in transaction {idx}"
      | some auth =>
        let entry : Tx.Authorization :=
          { chainId := a.chainId
            address := AccountAddress.ofNat (bytesToBigEndianNat a.address)
            nonce := a.nonce
            authority := AccountAddress.ofNat (bytesToBigEndianNat auth) }
        list := list ++ [entry]
    auths := auths.push list
  pure (senders, auths)

/-- Per-transaction `(status, gas used)` from a receipt list, undoing the
    cumulative-gas accumulation. -/
def txGas (rs : Array Block.Receipt) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := Array.mkEmpty rs.size
  let mut prev := 0
  for r in rs do
    out := out.push (r.status, r.cumulativeGasUsed - prev)
    prev := r.cumulativeGasUsed
  return out

/-- Maximum resolution passes before giving up. Each pass strictly grows
    the demand set, so this only bounds pathology, not the normal case
    (which settles in a few). -/
def maxPasses : Nat := 12

/-- What the resolution fixed point produced: the verified witness, the
    pre-state the final pass ran against, that pass's result, how many
    passes it took, and the settled demand set. -/
structure Execution where
  /-- The verified witness. -/
  witness : Witness
  /-- The pre-state of the final pass. -/
  pre : PreState
  /-- The final pass's result. -/
  run : BlockRun
  /-- Number of passes the fixed point took. -/
  passes : Nat
  /-- The settled demand set. -/
  demand : Demand
  deriving Inhabited

/-- Verify the witness and the pre-execution header checks, then execute
    the block to the resolution fixed point. Split out of `verify` so a
    caller can inspect the execution (per-transaction gas, receipts) even
    when a later consensus check rejects the block. -/
def execute (i : Input) : Except String Execution := do
  let blockHashes ← verifyAncestors i
  let w ← buildWitness i blockHashes
  checkHeaderPreExecution i
  let (senders, auths) ← recoverSenders i
  let mut demand := seedDemand i senders auths
  let mut passes := 0
  for _ in [0:maxPasses] do
    passes := passes + 1
    let pre ← materialize w demand
    let run ← runBlock w i senders auths pre
    let grown := (demand.addAccounts run.accounts).addSlots run.slots
    if grown.size = demand.size then
      return { witness := w, pre, run, passes, demand }
    demand := grown
  throw s!"stateless: witness resolution did not settle in {maxPasses} passes"

/-- The checks that follow execution: that the witness proved everything
    the block read, that the header's post-execution commitments hold, and
    that the post-state root matches. Split from `execute` so a driver can
    time or inspect the two halves separately. -/
def finish (i : Input) (e : Execution) : Except String Report := do
  checkResolved e.pre i e.run.accounts e.run.slots
  checkHeaderPostExecution i e.run
  let root ← applyDiff e.witness e.pre e.run.map
  if root.toList ≠ i.header.stateRoot.toList then
    throw s!"stateless: post-state root mismatch: computed \
             {Hex.bytesToHex root}, header says \
             {Hex.bytesToHex i.header.stateRoot}"
  match i.header.hash with
  | none => throw "stateless: block header does not encode"
  | some bh =>
    pure { blockHash := bh, number := i.header.number,
           gasUsed := e.run.gasUsed, passes := e.passes,
           resolved := (e.demand.accounts.size, e.demand.slots.size),
           codeMissing := e.pre.codeMissing.size,
           txs := txGas e.run.receipts }

/-- Verify a block against its witness. See this module's header for the
    stages; the returned `Report` carries the block hash a zkVM guest
    would reveal. -/
def verify (i : Input) : Except String Report := do
  finish i (← execute i)

end Stateless
end EvmSemantics
