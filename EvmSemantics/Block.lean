module

public import EvmSemantics.Data.Rlp
public import EvmSemantics.Data.Mpt
public import EvmSemantics.Crypto.Ecrecover
public import EvmSemantics.State.Substate
public import EvmSemantics.Tx

/-!
`EvmSemantics.Block` — the *consensus* block layer: the full block header,
the signed-transaction envelope, withdrawals and receipts, together with
the RLP encodings that define the header's block hash and the four
Merkle-Patricia roots a block commits to.

The EVM semantics proper only needs the handful of header fields
`EvmSemantics.BlockHeader` carries (COINBASE, NUMBER, …). A *block
verifier* needs the rest: every field that goes into
`keccak256(RLP(header))`, the transaction envelopes as they appear on the
wire (so their trie root and their signing hashes can be recomputed), the
withdrawal records, and the receipts that the `receiptsRoot` and
`logsBloom` commit to.

Byte-oriented, deliberately: hashes and addresses are `ByteArray`s of
their wire width rather than `UInt256`/`AccountAddress`, because every
consumer here is an encoder feeding keccak. The conversions to the
semantics' own types happen at the execution boundary in
`EvmSemantics.Stateless.Verify`.

Transactions are one flat `Tx` record with a `txType` tag rather than a
five-constructor inductive: the five envelope shapes overlap heavily
(everything has a nonce, a gas limit, a value and an input), only the fee
fields and the trailing lists differ, and the encoders switch on `txType`
anyway. `Tx.signingPayload` / `Tx.sender` implement EIP-155 (legacy `v`),
EIP-2718 (typed envelopes) and EIP-7702 authority recovery.
-/

@[expose] public section

namespace EvmSemantics
namespace Block

open EvmSemantics.Data.Bytes

/-- keccak-256 of `bs` as raw bytes (the trie/header hashing primitive). -/
def keccak (bs : ByteArray) : ByteArray := Crypto.Keccak.hash bs

/-- The keccak-256 hash of the empty byte string, i.e. the code hash of
    an account with no code. -/
def emptyCodeHash : ByteArray := keccak ByteArray.empty

/-- The root hash of an empty Merkle-Patricia trie: `keccak(RLP(""))`. -/
def emptyTrieRoot : ByteArray := keccak (ByteArray.mk #[0x80])

----------------------------------------------------------------------------
-- RLP helpers (the encoders in `Data.Rlp` are `Option`-valued).
----------------------------------------------------------------------------

/-- RLP-encode a byte string. -/
def encB (bs : ByteArray) : Option ByteArray := Rlp.encodeBytes bs

/-- RLP-encode a natural as a minimal big-endian integer. -/
def encN (n : Nat) : Option ByteArray := Rlp.encodeInt n

/-- RLP-encode a list of already-encoded items. -/
def encL (items : List ByteArray) : Option ByteArray := Rlp.encodeRawList items

/-- RLP-encode a list of items, each of which encodes to an `Option`. -/
def encLM (items : List (Option ByteArray)) : Option ByteArray := do
  encL (← items.mapM id)

----------------------------------------------------------------------------
-- EIP-4844 blob base fee
----------------------------------------------------------------------------

/-- The summation loop of EIP-4844's `fake_exponential`, approximating
    `factor · e^(numerator / denominator)` by the Taylor series with
    *factorial* denominators
    (`Σ factor·num^i / (denom^i · i!)`). The running term is `numAccum`,
    seeded at `factor·denominator` and updated
    `numAccum := numAccum · numerator / (denominator · i)` each step (so
    the `i!` accumulates), summed until it underflows to `0`; the total is
    then divided by `denominator`.

    A plain `num^i` polynomial (without the `/i!`) truncates after the
    first term for any `numerator < denominator`, understating the blob
    base fee (`0x240000` excess must give fee `2`, not `1`) and letting an
    `INSUFFICIENT_MAX_FEE_PER_BLOB_GAS` transaction through — a drift two
    separate audits of the test runners' duplicated copies flagged, which
    is why there is now exactly one copy and it lives here. -/
def fakeExponentialAux (numerator denominator i output numAccum fuel : Nat) :
    Nat :=
  if fuel = 0 ∨ numAccum = 0 then output
  else
    fakeExponentialAux numerator denominator (i + 1) (output + numAccum)
      (numAccum * numerator / (denominator * i)) (fuel - 1)
termination_by fuel
decreasing_by omega

/-- See `fakeExponentialAux` for the series; this is the entry point,
    with the loop bound that terminates it. -/
def fakeExponential (factor numerator denominator : Nat) : Nat :=
  fakeExponentialAux numerator denominator 1 0 (factor * denominator) 100000
    / denominator

-- Compile-time regression pins for a drift two separate audits found in
-- the test runners' (since removed) duplicated copies: a variant that
-- multiplied the accumulator by `numerator` without folding in the
-- `denominator · i` division returned 1 for `0x240000` excess blob gas at
-- the Cancun update fraction, where the spec answer is 2 — understating
-- the blob base fee enough to let an `INSUFFICIENT_MAX_FEE_PER_BLOB_GAS`
-- transaction through. Zero excess must give the `MIN_BLOB_BASE_FEE` of 1.
/-- info: 2 -/
#guard_msgs in
#eval fakeExponential 1 0x240000 3338477

/-- info: 1 -/
#guard_msgs in
#eval fakeExponential 1 0 3338477

----------------------------------------------------------------------------
-- Header
----------------------------------------------------------------------------

/-- A consensus block header: every field that enters
    `keccak256(RLP(header))`. The trailing fork-gated fields are
    `Option`s, present exactly when their fork is active — London
    (`baseFeePerGas`), Shanghai (`withdrawalsRoot`), Cancun
    (`blobGasUsed`, `excessBlobGas`, `parentBeaconBlockRoot`) and Prague
    (`requestsHash`). -/
structure Header where
  /-- `H_p` — keccak of the parent header's RLP. -/
  parentHash : ByteArray
  /-- `H_o` — keccak of the RLP-encoded ommer list. -/
  ommersHash : ByteArray
  /-- `H_c` — the fee recipient (20 bytes). -/
  beneficiary : ByteArray
  /-- `H_r` — world-state trie root after this block. -/
  stateRoot : ByteArray
  /-- `H_t` — root of the trie of this block's transactions. -/
  transactionsRoot : ByteArray
  /-- `H_e` — root of the trie of this block's receipts. -/
  receiptsRoot : ByteArray
  /-- `H_w` — root of the trie of this block's withdrawals (Shanghai+). -/
  withdrawalsRoot : Option ByteArray
  /-- `H_b` — the 256-byte logs bloom filter. -/
  logsBloom : ByteArray
  /-- `H_d` — difficulty (zero post-Merge). -/
  difficulty : Nat
  /-- `H_i` — block number. -/
  number : Nat
  /-- `H_l` — block gas limit. -/
  gasLimit : Nat
  /-- `H_g` — total gas consumed by this block's transactions. -/
  gasUsed : Nat
  /-- `H_s` — block timestamp. -/
  timestamp : Nat
  /-- `H_m` — the PREVRANDAO mix (post-Merge) or PoW mix hash. -/
  mixHash : ByteArray
  /-- `H_n` — the 8-byte PoW nonce (zero post-Merge). -/
  nonce : ByteArray
  /-- `H_f` — EIP-1559 base fee per gas (London+). -/
  baseFeePerGas : Option Nat
  /-- EIP-4844 blob gas consumed by this block (Cancun+). -/
  blobGasUsed : Option Nat
  /-- EIP-4844 running excess blob gas (Cancun+). -/
  excessBlobGas : Option Nat
  /-- EIP-4788 parent beacon block root (Cancun+). -/
  parentBeaconBlockRoot : Option ByteArray
  /-- EIP-7685 hash of this block's execution requests (Prague+). -/
  requestsHash : Option ByteArray
  /-- `H_x` — the extra-data field (at most 32 bytes on mainnet). -/
  extraData : ByteArray
  deriving Inhabited

namespace Header

/-- RLP-encode a header. The 15 pre-London fields are unconditional; the
    six fork-gated ones append in order and stop at the first absent
    field, which is exactly the RLP shape each fork defines. -/
def encode (h : Header) : Option ByteArray := do
  let base : List ByteArray ←
    [encB h.parentHash, encB h.ommersHash, encB h.beneficiary,
     encB h.stateRoot, encB h.transactionsRoot, encB h.receiptsRoot,
     encB h.logsBloom, encN h.difficulty, encN h.number,
     encN h.gasLimit, encN h.gasUsed, encN h.timestamp,
     encB h.extraData, encB h.mixHash, encB h.nonce].mapM id
  -- The optional tail, in RLP order. `takeWhile`-style: once a field is
  -- absent no later field may appear (guaranteed by the fork ordering).
  let mut tail : List ByteArray := []
  let mut stop := false
  for item in [h.baseFeePerGas.bind encN, h.withdrawalsRoot.bind encB,
               h.blobGasUsed.bind encN, h.excessBlobGas.bind encN,
               h.parentBeaconBlockRoot.bind encB,
               h.requestsHash.bind encB] do
    match item with
    | some e => if !stop then tail := tail ++ [e]
    | none   => stop := true
  encL (base ++ tail)

/-- The block hash: `keccak256(RLP(header))`. -/
def hash (h : Header) : Option ByteArray := (h.encode).map keccak

end Header

----------------------------------------------------------------------------
-- Withdrawals (EIP-4895)
----------------------------------------------------------------------------

/-- A consensus-layer withdrawal record. `amount` is in Gwei. -/
structure Withdrawal where
  /-- Monotonic withdrawal index. -/
  index : Nat
  /-- Index of the validator being withdrawn from. -/
  validatorIndex : Nat
  /-- Recipient address (20 bytes). -/
  address : ByteArray
  /-- Amount in Gwei (multiply by `10^9` for wei). -/
  amount : Nat
  deriving Inhabited

/-- RLP-encode a withdrawal as `[index, validatorIndex, address, amount]`. -/
def Withdrawal.encode (w : Withdrawal) : Option ByteArray :=
  encLM [encN w.index, encN w.validatorIndex, encB w.address, encN w.amount]

----------------------------------------------------------------------------
-- Transactions
----------------------------------------------------------------------------

/-- A transaction's destination: a contract creation, or a call to an
    address. -/
inductive TxKind where
  /-- A contract-creating transaction (empty `to` field). -/
  | create
  /-- A call to `addr` (20 bytes). -/
  | call (addr : ByteArray)
  deriving Inhabited

/-- One EIP-2930 access-list entry. -/
structure AccessListItem where
  /-- The pre-warmed address. -/
  address : ByteArray
  /-- The pre-warmed storage keys of that address (32 bytes each). -/
  storageKeys : Array ByteArray
  deriving Inhabited

/-- One EIP-7702 signed authorization. -/
structure AuthItem where
  /-- Chain ID the authorization is valid for (`0` means any chain). -/
  chainId : Nat
  /-- The address to install as the authority's delegation target. -/
  address : ByteArray
  /-- The authority's expected nonce. -/
  nonce : Nat
  /-- Signature `y` parity. -/
  yParity : Nat
  /-- Signature `r`. -/
  r : Nat
  /-- Signature `s`. -/
  s : Nat
  deriving Inhabited

/-- A signed transaction, flattened across the five EIP-2718 envelope
    types. `txType` selects which fields are meaningful: `0` legacy,
    `1` EIP-2930, `2` EIP-1559, `3` EIP-4844, `4` EIP-7702. -/
structure Tx where
  /-- EIP-2718 transaction type (`0` for legacy). -/
  txType : Nat
  /-- EIP-155 chain ID; `none` only for a pre-155 legacy transaction. -/
  chainId : Option Nat
  /-- Sender nonce. -/
  nonce : Nat
  /-- Legacy / EIP-2930 gas price. -/
  gasPrice : Nat
  /-- EIP-1559 fee cap. -/
  maxFeePerGas : Nat
  /-- EIP-1559 priority fee (tip) cap. -/
  maxPriorityFeePerGas : Nat
  /-- Gas limit. -/
  gasLimit : Nat
  /-- Destination. -/
  to : TxKind
  /-- Value transferred, in wei. -/
  value : Nat
  /-- Calldata (or init code for a creation). -/
  input : ByteArray
  /-- EIP-2930 access list. -/
  accessList : Array AccessListItem
  /-- EIP-4844 blob versioned hashes. -/
  blobHashes : Array ByteArray
  /-- EIP-4844 blob-gas fee cap. -/
  maxFeePerBlobGas : Nat
  /-- EIP-7702 authorization list. -/
  authList : Array AuthItem
  /-- Signature `r`. -/
  sigR : Nat
  /-- Signature `s`. -/
  sigS : Nat
  /-- Signature `y` parity (`0` or `1`). -/
  sigParity : Nat
  deriving Inhabited

namespace Tx

/-- The `to` field as RLP: the empty string for a creation. -/
def encodeTo (k : TxKind) : Option ByteArray :=
  match k with
  | .create      => encB ByteArray.empty
  | .call addr   => encB addr

/-- RLP-encode an access list as `[[address, [key, …]], …]`. -/
def encodeAccessList (al : Array AccessListItem) : Option ByteArray := do
  encL (← al.toList.mapM (fun it => do
    encLM [encB it.address, encLM (it.storageKeys.toList.map encB)]))

/-- RLP-encode an authorization list as
    `[[chainId, address, nonce, yParity, r, s], …]`. -/
def encodeAuthList (al : Array AuthItem) : Option ByteArray := do
  encL (← al.toList.mapM (fun a =>
    encLM [encN a.chainId, encB a.address, encN a.nonce,
           encN a.yParity, encN a.r, encN a.s]))

/-- The legacy `v` value: `27 + parity` pre-EIP-155, `chainId·2 + 35 +
    parity` after. -/
def legacyV (t : Tx) : Nat :=
  match t.chainId with
  | none     => 27 + t.sigParity
  | some cid => cid * 2 + 35 + t.sigParity

/-- The transaction's canonical EIP-2718 encoding: the RLP list itself
    for a legacy transaction, and `txType || RLP(payload)` for a typed
    envelope. This is what the transactions trie stores and what
    `keccak` gives the transaction hash. -/
def encode (t : Tx) : Option ByteArray := do
  match t.txType with
  | 0 =>
    encLM [encN t.nonce, encN t.gasPrice, encN t.gasLimit, encodeTo t.to,
           encN t.value, encB t.input, encN t.legacyV, encN t.sigR, encN t.sigS]
  | 1 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce, encN t.gasPrice,
      encN t.gasLimit, encodeTo t.to, encN t.value, encB t.input,
      encodeAccessList t.accessList, encN t.sigParity, encN t.sigR, encN t.sigS]
    pure (ByteArray.mk #[1] ++ body)
  | 2 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce,
      encN t.maxPriorityFeePerGas, encN t.maxFeePerGas, encN t.gasLimit,
      encodeTo t.to, encN t.value, encB t.input,
      encodeAccessList t.accessList, encN t.sigParity, encN t.sigR, encN t.sigS]
    pure (ByteArray.mk #[2] ++ body)
  | 3 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce,
      encN t.maxPriorityFeePerGas, encN t.maxFeePerGas, encN t.gasLimit,
      encodeTo t.to, encN t.value, encB t.input,
      encodeAccessList t.accessList, encN t.maxFeePerBlobGas,
      encLM (t.blobHashes.toList.map encB),
      encN t.sigParity, encN t.sigR, encN t.sigS]
    pure (ByteArray.mk #[3] ++ body)
  | 4 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce,
      encN t.maxPriorityFeePerGas, encN t.maxFeePerGas, encN t.gasLimit,
      encodeTo t.to, encN t.value, encB t.input,
      encodeAccessList t.accessList, encodeAuthList t.authList,
      encN t.sigParity, encN t.sigR, encN t.sigS]
    pure (ByteArray.mk #[4] ++ body)
  | _ => none

/-- The bytes whose keccak the sender signed: the same envelope as
    `encode` minus the three signature fields (and, for a legacy EIP-155
    transaction, with the chain ID and two zeros appended instead). -/
def signingPayload (t : Tx) : Option ByteArray := do
  match t.txType with
  | 0 =>
    let core := [encN t.nonce, encN t.gasPrice, encN t.gasLimit, encodeTo t.to,
                 encN t.value, encB t.input]
    match t.chainId with
    | none     => encLM core
    | some cid => encLM (core ++ [encN cid, encN 0, encN 0])
  | 1 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce, encN t.gasPrice,
      encN t.gasLimit, encodeTo t.to, encN t.value, encB t.input,
      encodeAccessList t.accessList]
    pure (ByteArray.mk #[1] ++ body)
  | 2 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce,
      encN t.maxPriorityFeePerGas, encN t.maxFeePerGas, encN t.gasLimit,
      encodeTo t.to, encN t.value, encB t.input, encodeAccessList t.accessList]
    pure (ByteArray.mk #[2] ++ body)
  | 3 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce,
      encN t.maxPriorityFeePerGas, encN t.maxFeePerGas, encN t.gasLimit,
      encodeTo t.to, encN t.value, encB t.input, encodeAccessList t.accessList,
      encN t.maxFeePerBlobGas, encLM (t.blobHashes.toList.map encB)]
    pure (ByteArray.mk #[3] ++ body)
  | 4 =>
    let body ← encLM [encN (t.chainId.getD 0), encN t.nonce,
      encN t.maxPriorityFeePerGas, encN t.maxFeePerGas, encN t.gasLimit,
      encodeTo t.to, encN t.value, encB t.input, encodeAccessList t.accessList,
      encodeAuthList t.authList]
    pure (ByteArray.mk #[4] ++ body)
  | _ => none

/-- The transaction hash, `keccak` of the canonical envelope. -/
def hash (t : Tx) : Option ByteArray := t.encode.map keccak

/-- Recover the sender address (20 bytes) from the signature. `none` if
    the envelope cannot be encoded or the signature does not recover to a
    point on the curve. -/
def sender (t : Tx) : Option ByteArray := do
  let payload ← t.signingPayload
  let h := bytesToBigEndianNat (keccak payload)
  let padded ← Crypto.Ecrecover.recoverAddress h (27 + t.sigParity) t.sigR t.sigS
  pure (padded.extract 12 32)

/-- Recover an EIP-7702 authority address from its authorization
    signature. The signed payload is `MAGIC(0x05) || RLP([chainId,
    address, nonce])`. -/
def authorityOf (a : AuthItem) : Option ByteArray := do
  let body ← encLM [encN a.chainId, encB a.address, encN a.nonce]
  let h := bytesToBigEndianNat (keccak (ByteArray.mk #[0x05] ++ body))
  let padded ← Crypto.Ecrecover.recoverAddress h (27 + a.yParity) a.r a.s
  pure (padded.extract 12 32)

end Tx

----------------------------------------------------------------------------
-- Receipts and the logs bloom
----------------------------------------------------------------------------

/-- A log record in wire form (byte-oriented, ready for RLP). -/
structure Log where
  /-- Emitting contract address (20 bytes). -/
  address : ByteArray
  /-- Indexed topics (32 bytes each). -/
  topics : Array ByteArray
  /-- Unindexed data. -/
  data : ByteArray
  deriving Inhabited

/-- Convert a semantics-level `LogEntry` to its wire form. -/
def Log.ofEntry (e : LogEntry) : Log :=
  { address := Rlp.addressBytes e.address
    topics  := e.topics.map Rlp.uint256ToBytes32
    data    := e.data }

/-- RLP-encode a log as `[address, [topic, …], data]`. -/
def Log.encode (l : Log) : Option ByteArray :=
  encLM [encB l.address, encLM (l.topics.toList.map encB), encB l.data]

/-- A transaction receipt. The `txType` tag selects the EIP-2718 envelope
    the receipts trie stores. -/
structure Receipt where
  /-- EIP-2718 type of the transaction this receipt belongs to. -/
  txType : Nat
  /-- `1` if the top-level call succeeded, `0` if it reverted or faulted. -/
  status : Nat
  /-- Cumulative gas used by this and all preceding transactions. -/
  cumulativeGasUsed : Nat
  /-- Logs emitted by the transaction (empty unless it succeeded). -/
  logs : Array Log
  deriving Inhabited

/-- Set the three bloom bits a 32-byte keccak digest selects: bytes
    `(0,1)`, `(2,3)` and `(4,5)` read big-endian, each taken mod `2048`,
    index a bit of the 2048-bit filter. -/
def bloomAdd (bloom : ByteArray) (item : ByteArray) : ByteArray := Id.run do
  let h := keccak item
  let mut out := bloom
  for i in [0:3] do
    let bit := (h[2 * i]!.toNat * 256 + h[2 * i + 1]!.toNat) % 2048
    -- Bit `bit` counted from the *most* significant bit of the filter.
    let byteIdx := 255 - bit / 8
    let mask : UInt8 := 1 <<< UInt8.ofNat (bit % 8)
    out := out.set! byteIdx (out[byteIdx]! ||| mask)
  return out

/-- The 256-byte bloom filter over a receipt's logs: every log address
    and every topic contributes three bits. -/
def logsBloom (logs : Array Log) : ByteArray := Id.run do
  let mut bloom := ByteArray.mk (Array.replicate 256 0)
  for l in logs do
    bloom := bloomAdd bloom l.address
    for t in l.topics do
      bloom := bloomAdd bloom t
  return bloom

/-- Bitwise-or two blooms (used to fold per-receipt blooms into the
    block's `logsBloom`). -/
def bloomOr (a b : ByteArray) : ByteArray := Id.run do
  let mut out := a
  for i in [0:256] do
    out := out.set! i (a[i]! ||| b[i]!)
  return out

namespace Receipt

/-- RLP-encode a receipt: `[status, cumulativeGasUsed, bloom, logs]`,
    prefixed by the type byte for a typed transaction. -/
def encode (r : Receipt) : Option ByteArray := do
  let body ← encLM [encN r.status, encN r.cumulativeGasUsed,
    encB (logsBloom r.logs), encLM (r.logs.toList.map Log.encode)]
  if r.txType = 0 then pure body
  else pure (ByteArray.mk #[UInt8.ofNat r.txType] ++ body)

end Receipt

----------------------------------------------------------------------------
-- The three list roots
----------------------------------------------------------------------------

/-- The root of a trie keyed by RLP-encoded list index — the shape the
    transactions, receipts and withdrawals roots all use. -/
def listRoot (items : Array ByteArray) : Option ByteArray := do
  let pairs ← items.toList.zipIdx.mapM (fun (v, i) => do
    let k ← encN i
    pure (k, v))
  let root ← Mpt.rootHash pairs
  pure (Rlp.uint256ToBytes32 root)

/-- The transactions root of a block. -/
def transactionsRoot (txs : Array Tx) : Option ByteArray := do
  listRoot (← txs.mapM Tx.encode)

/-- The receipts root of a block. -/
def receiptsRoot (rs : Array Receipt) : Option ByteArray := do
  listRoot (← rs.mapM Receipt.encode)

/-- The withdrawals root of a block. -/
def withdrawalsRoot (ws : Array Withdrawal) : Option ByteArray := do
  listRoot (← ws.mapM Withdrawal.encode)

/-- The ommers hash of a block: `keccak(RLP([header, …]))`. -/
def ommersHash (os : Array Header) : Option ByteArray := do
  let encs ← os.toList.mapM Header.encode
  pure (keccak (← encL encs))

end Block
end EvmSemantics
