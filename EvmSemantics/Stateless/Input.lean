module

public import EvmSemantics.Data.Bincode
public import EvmSemantics.Block

/-!
`EvmSemantics.Stateless.Input` — the witness the stateless block verifier
consumes, and its bincode decoder.

This is openvm-eth's `StatelessExecutorInput` (see
`crates/stateless-executor/src/io.rs` in that repository), as written to
disk by its host: the block to execute, the reverse-chronological ancestor
headers that anchor the parent state root and the `BLOCKHASH` window, the
serialized partial state and storage tries, and the bytecodes of every
account the block touches.

## Wire format

The file is `bincode::serde::encode_to_vec(&input, bincode::config::standard())`
of a Rust struct tree, so the layout is the Rust *field order*, not the RLP
order — `withdrawals_root` sits between `receipts_root` and `logs_bloom` in
`alloy`'s bincode-compat header, and `extra_data` comes last. Field widths
follow the Rust type: a plain `u64` is a bincode varint, whereas `alloy`'s
`U64`/`U128`/`U256` and `B64`/`B256` are length-prefixed *big-endian byte
strings*. That distinction is not cosmetic — it differs **between
transaction types**: the EIP-1559 and EIP-7702 envelopes carry varint
integer fields while the EIP-4844 envelope carries fixed big-endian ones,
because the two families were declared with different integer types
upstream. Each layout below is pinned per field accordingly.

Two block encodings exist in the wild. Upstream openvm-eth caches the
block as its canonical **RLP** bytes (`serde_bincode_compat::Block` there
encodes to `Vec<u8>`), while the powdr fork serializes the block
**field-by-field** via `reth_primitives_traits::serde_bincode_compat`.
`decode` accepts both and tells them apart by the first byte: a
field-encoded block starts with the 32-byte `parent_hash` string (lead
byte `0x20`), an RLP-encoded one with the varint length of a block that
is never 32 bytes long.

The decoder is validated end-to-end rather than by inspection: the header
fields it produces must re-encode to the block hash the reference
implementation reports, the transactions must hash to the header's
`transactionsRoot`, and the trie bytes must hash to the parent header's
`stateRoot`. `EvmSemantics.Stateless.Verify` performs all three.
-/

@[expose] public section

namespace EvmSemantics
namespace Stateless

open EvmSemantics.Bincode

/-- The serialized partial state: the world-state trie plus one storage
    trie per account the block touches, each as `(node count, node
    stream)` — the stream being openvm-eth's pre-order,
    4-byte-aligned encoding of the trie's RLP nodes. -/
structure StateBytes where
  /-- Node count and node stream of the world-state trie. -/
  stateTrie : Nat × ByteArray
  /-- Per-account storage tries, keyed by `keccak256(address)`. -/
  storageTries : Array (ByteArray × Nat × ByteArray)
  deriving Inhabited

/-- One account bytecode from the witness. EIP-7702 delegation
    designators arrive as their own variant upstream, but both reduce to
    the raw code bytes an account holds. -/
structure Bytecode where
  /-- The account's code as the EVM sees it. -/
  code : ByteArray
  deriving Inhabited

/-- The stateless verifier's input. -/
structure Input where
  /-- The block to execute. -/
  header : Block.Header
  /-- Its transactions, in block order. -/
  transactions : Array Block.Tx
  /-- Its ommers (always empty post-Merge). -/
  ommers : Array Block.Header
  /-- Its withdrawals (`none` pre-Shanghai). -/
  withdrawals : Option (Array Block.Withdrawal)
  /-- Ancestor headers, most recent (the parent) first. -/
  ancestorHeaders : Array Block.Header
  /-- The partial state as of the parent block. -/
  parentState : StateBytes
  /-- Bytecodes of the accounts the block touches. -/
  bytecodes : Array Bytecode
  deriving Inhabited

namespace Input

/-- The parent header, which anchors the pre-state root. -/
def parentHeader (i : Input) : Block.Header := i.ancestorHeaders[0]!

end Input

----------------------------------------------------------------------------
-- Field decoders
----------------------------------------------------------------------------

/-- A header in `alloy`'s bincode-compat field order (see the module
    header — this is *not* the RLP order). -/
def decHeader : Dec Block.Header := do
  let parentHash ← fixed 32
  let ommersHash ← fixed 32
  let beneficiary ← fixed 20
  let stateRoot ← fixed 32
  let transactionsRoot ← fixed 32
  let receiptsRoot ← fixed 32
  let withdrawalsRoot ← option (fixed 32)
  let logsBloom ← fixed 256
  let difficulty ← beNat
  let number ← varint
  let gasLimit ← varint
  let gasUsed ← varint
  let timestamp ← varint
  let mixHash ← fixed 32
  let nonce ← fixed 8
  let baseFeePerGas ← option varint
  let blobGasUsed ← option varint
  let excessBlobGas ← option varint
  let parentBeaconBlockRoot ← option (fixed 32)
  let requestsHash ← option (fixed 32)
  let extraData ← bytes
  pure { parentHash, ommersHash, beneficiary, stateRoot, transactionsRoot,
         receiptsRoot, withdrawalsRoot, logsBloom, difficulty, number,
         gasLimit, gasUsed, timestamp, mixHash, nonce, baseFeePerGas,
         blobGasUsed, excessBlobGas, parentBeaconBlockRoot, requestsHash,
         extraData }

/-- `TxKind`: variant `0` is a creation, variant `1` a call. -/
def decTxKind : Dec Block.TxKind := do
  let p ← pos
  match (← varint) with
  | 0 => pure .create
  | 1 => .call <$> fixed 20
  | v => throw s!"stateless: bad TxKind variant {v} at {p}"

/-- An EIP-2930 access list: `Vec<(Address, Vec<B256>)>`. -/
def decAccessList : Dec (Array Block.AccessListItem) :=
  vec do
    let address ← fixed 20
    let storageKeys ← vec (fixed 32)
    pure { address, storageKeys }

/-- An EIP-7702 signed authorization. The signature arrives as an
    `Option`-tagged triple of parity byte, `r` and `s`. -/
def decAuthItem : Dec Block.AuthItem := do
  let chainId ← beNat
  let address ← fixed 20
  let nonce ← beNat
  let p ← pos
  match ← option (do
      let yParity ← u8
      let r ← beNat
      let s ← beNat
      pure (yParity.toNat, r, s)) with
  | some (yParity, r, s) => pure { chainId, address, nonce, yParity, r, s }
  | none => throw s!"stateless: authorization without signature at {p}"

/-- A signed transaction: the signature (`r`, `s`, then the parity as an
    8-byte big-endian string), then the typed envelope. -/
def decTx : Dec Block.Tx := do
  let sigR ← beNat
  let sigS ← beNat
  let sigParity ← beNat
  let p ← pos
  let txType ← varint
  let base : Block.Tx :=
    { txType, chainId := none, nonce := 0, gasPrice := 0, maxFeePerGas := 0,
      maxPriorityFeePerGas := 0, gasLimit := 0, to := .create, value := 0,
      input := ByteArray.empty, accessList := #[], blobHashes := #[],
      maxFeePerBlobGas := 0, authList := #[], sigR, sigS, sigParity }
  match txType with
  | 0 => do
    -- Legacy: the EIP-155 chain ID is an `Option<U64>`, the rest varints.
    let chainId ← option beNat
    let nonce ← varint
    let gasPrice ← varint
    let gasLimit ← varint
    let to ← decTxKind
    let value ← beNat
    let input ← bytes
    pure { base with chainId, nonce, gasPrice, gasLimit, to, value, input }
  | 1 => do
    let chainId ← varint
    let nonce ← varint
    let gasPrice ← varint
    let gasLimit ← varint
    let to ← decTxKind
    let value ← beNat
    let accessList ← decAccessList
    let input ← bytes
    pure { base with chainId := some chainId, nonce, gasPrice, gasLimit, to,
                     value, accessList, input }
  | 2 => do
    let chainId ← varint
    let nonce ← varint
    let gasLimit ← varint
    let maxFeePerGas ← varint
    let maxPriorityFeePerGas ← varint
    let to ← decTxKind
    let value ← beNat
    let accessList ← decAccessList
    let input ← bytes
    pure { base with chainId := some chainId, nonce, gasLimit, maxFeePerGas,
                     maxPriorityFeePerGas, to, value, accessList, input,
                     gasPrice := maxFeePerGas }
  | 3 => do
    -- EIP-4844: fixed big-endian integer fields (see the module header).
    let chainId ← beNat
    let nonce ← beNat
    let gasLimit ← beNat
    let maxFeePerGas ← beNat
    let maxPriorityFeePerGas ← beNat
    let to ← fixed 20
    let value ← beNat
    let accessList ← decAccessList
    let blobHashes ← vec (fixed 32)
    let maxFeePerBlobGas ← beNat
    let input ← bytes
    pure { base with chainId := some chainId, nonce, gasLimit, maxFeePerGas,
                     maxPriorityFeePerGas, to := .call to, value, accessList,
                     blobHashes, maxFeePerBlobGas, input,
                     gasPrice := maxFeePerGas }
  | 4 => do
    let chainId ← varint
    let nonce ← varint
    let gasLimit ← varint
    let maxFeePerGas ← varint
    let maxPriorityFeePerGas ← varint
    let to ← fixed 20
    let value ← beNat
    let accessList ← decAccessList
    let authList ← vec decAuthItem
    let input ← bytes
    pure { base with chainId := some chainId, nonce, gasLimit, maxFeePerGas,
                     maxPriorityFeePerGas, to := .call to, value, accessList,
                     authList, input, gasPrice := maxFeePerGas }
  | _ => throw s!"stateless: unsupported transaction type {txType} at {p}"

/-- A withdrawal record; all four fields are fixed big-endian strings. -/
def decWithdrawal : Dec Block.Withdrawal := do
  let index ← beNat
  let validatorIndex ← beNat
  let address ← fixed 20
  let amount ← beNat
  pure { index, validatorIndex, address, amount }

/-- An account bytecode. Variant `0` is an EIP-7702 delegation
    designator (delegate address, version byte, then the raw
    `0xef0100‖address` code); variant `1` is revm's analyzed legacy
    bytecode: the padded code, its original length, and a `bitvec`
    jump table (type-name string, `BitIdx` width/index pair, bit count
    and the packed bits) which we discard — the semantics recomputes
    valid jump destinations itself. -/
def decBytecode : Dec Bytecode := do
  let p ← pos
  match (← varint) with
  | 0 => do
    let _delegate ← fixed 20
    let _version ← u8
    let raw ← bytes
    pure { code := raw }
  | 1 => do
    let padded ← bytes
    let originalLen ← varint
    let _order ← bytes
    let _width ← u8
    let _index ← u8
    let _bits ← varint
    let _data ← bytes
    if originalLen > padded.size then
      throw s!"stateless: bytecode length {originalLen} exceeds {padded.size}"
    pure { code := padded.extract 0 originalLen }
  | v => throw s!"stateless: bad Bytecode variant {v} at {p}"

/-- The serialized partial state. -/
def decStateBytes : Dec StateBytes := do
  let n ← varint
  let b ← bytes
  let storageTries ← vec do
    let hashedAddress ← fixed 32
    let count ← varint
    let nodes ← bytes
    pure (hashedAddress, count, nodes)
  pure { stateTrie := (n, b), storageTries }

/-- Decode a block whose body was serialized field-by-field. -/
def decFieldBlock :
    Dec (Block.Header × Array Block.Tx × Array Block.Header ×
         Option (Array Block.Withdrawal)) := do
  let header ← decHeader
  let transactions ← vec decTx
  let ommers ← vec decHeader
  let withdrawals ← option (vec decWithdrawal)
  pure (header, transactions, ommers, withdrawals)

/-- Decode the whole witness. -/
def decInput : Dec Input := do
  let (header, transactions, ommers, withdrawals) ← decFieldBlock
  let ancestorHeaders ← vec decHeader
  let parentState ← decStateBytes
  let bytecodes ← vec decBytecode
  expectEnd
  if ancestorHeaders.isEmpty then
    throw "stateless: witness has no ancestor headers"
  pure { header, transactions, ommers, withdrawals, ancestorHeaders,
         parentState, bytecodes }

/-- Decode a witness file's bytes. -/
def decode (buf : ByteArray) : Except String Input := do
  if buf.isEmpty then throw "stateless: empty input"
  if buf[0]! ≠ 0x20 then
    throw "stateless: input does not start with a field-encoded block \
           header (an RLP-encoded block body is not yet supported)"
  let (i, _) ← Bincode.run decInput buf
  pure i

end Stateless
end EvmSemantics
