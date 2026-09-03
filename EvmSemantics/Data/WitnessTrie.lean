module

public import EvmSemantics.Data.Rlp
public import EvmSemantics.Crypto.Keccak256
public import EvmSemantics.Data.Hex

/-!
`EvmSemantics.WitnessTrie` — a *partial* Merkle-Patricia trie: the trie a
stateless verifier works with, where the subtries the block never touches
are present only as their 32-byte digests.

`EvmSemantics.Data.Mpt` builds a trie from a complete key→value list and
returns its root. That is the right tool for the transactions, receipts
and withdrawals roots, which are built from scratch every block. It
cannot serve the *world state*: a stateless verifier never sees the whole
state trie, only the paths its block reads, with every sibling subtrie
collapsed to a hash. So this module adds the fifth node shape a partial
trie needs — `digest` — plus the operations a state transition performs
on it: resolve a key, insert, delete, and rehash.

## Representation

Nodes live in a flat arena (`nodes : Array NodeData`) and reference each
other by index, rather than as a recursive tree. That is how openvm-eth's
`Mpt` is laid out and it matters here for the same two reasons: node
`0` is a shared `null` so "absent child" needs no `Option`, and an
in-place `Array.set!` on a linearly-threaded arena updates a node without
rebuilding the spine above it.

`refs` caches, per node, the bytes its *parent* embeds for it — the node's
own RLP when that is under 32 bytes, otherwise its keccak digest. The
decoder fills this cache for every node it reads, and every mutation
clears it along the path it touched, so recomputing the root after a block
only rehashes the nodes the block actually changed.

## The node stream

`decode` reads openvm-eth's `encode_trie` format: a pre-order walk in
which each node appears as its RLP encoding, zero-padded up to a
multiple of `4` bytes, followed immediately by the encodings of its
non-null children. No node carries its own hash — instead each node's
reference is checked against the reference its parent embedded, and the
root's against the state root in the parent header. That check is what
makes the witness trustworthy: a stream that decodes without a
`ref mismatch` is a genuine subtrie of the committed state.

Unresolved nodes are honest about it: `get`, `insert` and `delete` fail
with `unresolved node` when they reach a `digest`, rather than treating
the missing subtrie as empty. A witness that omits something the block
needs is therefore reported, not silently mis-executed.
-/

@[expose] public section

namespace EvmSemantics
namespace WitnessTrie

open EvmSemantics.Data.Bytes

/-- keccak-256 as raw bytes. -/
def keccak (bs : ByteArray) : ByteArray := Crypto.Keccak.hash bs

/-- The root of an empty trie: `keccak(RLP(""))`. -/
def emptyRoot : ByteArray := keccak (ByteArray.mk #[0x80])

/-- The RLP encoding of a null node reference (`RLP("")`). -/
def nullRef : ByteArray := ByteArray.mk #[0x80]

/-- Alignment the node stream pads each node's RLP up to. -/
def minAlign : Nat := 4

----------------------------------------------------------------------------
-- Nibbles and hex-prefix paths
----------------------------------------------------------------------------

/-- A nibble path: one entry per nibble, each in `0..15`. -/
abbrev Nibbles := Array UInt8

/-- Split bytes into nibbles, high nibble first. -/
def toNibbles (bs : ByteArray) : Nibbles := Id.run do
  let mut out : Nibbles := Array.mkEmpty (2 * bs.size)
  for i in [0:bs.size] do
    out := out.push (bs[i]! >>> 4)
    out := out.push (bs[i]! &&& 0x0f)
  return out

/-- Pack an even-length nibble path back into bytes. -/
def ofNibbles (ns : Nibbles) : ByteArray := Id.run do
  let mut out : Array UInt8 := Array.mkEmpty (ns.size / 2)
  let mut i := 0
  while i + 1 < ns.size + 1 ∧ i < ns.size do
    out := out.push ((ns[i]! <<< 4) ||| ns[i + 1]!)
    i := i + 2
  return ByteArray.mk out

/-- Hex-prefix encode a nibble path: the high nibble of the first byte
    carries the leaf flag (`2`) and the odd-length flag (`1`). -/
def toCompact (ns : Nibbles) (leaf : Bool) : ByteArray :=
  let t : UInt8 := if leaf then 2 else 0
  let odd := ns.size % 2 = 1
  let head : UInt8 :=
    if odd then ((t ||| 1) <<< 4) ||| ns[0]! else t <<< 4
  let rest : Nibbles := if odd then ns.extract 1 ns.size else ns
  ByteArray.mk #[head] ++ ofNibbles rest

/-- The nibbles a hex-prefix path encodes (its flags stripped). -/
def fromCompact (bs : ByteArray) : Nibbles :=
  let ns := toNibbles bs
  if ns.isEmpty then ns
  else if ns[0]! &&& 1 == 1 then ns.extract 1 ns.size
  else ns.extract 2 ns.size

/-- Whether a hex-prefix path terminates at a leaf. -/
def compactIsLeaf (bs : ByteArray) : Bool :=
  !bs.isEmpty && (bs[0]! &&& 0x20) != 0

/-- Length of the longest common prefix of two nibble paths. -/
def lcp (a b : Nibbles) : Nat := Id.run do
  let n := Nat.min a.size b.size
  let mut i := 0
  while i < n ∧ a[i]! = b[i]! do i := i + 1
  return i

/-- Whether `p` is a prefix of `k`. -/
def isPrefix (p k : Nibbles) : Bool :=
  p.size ≤ k.size && lcp p k == p.size

----------------------------------------------------------------------------
-- The arena
----------------------------------------------------------------------------

/-- A trie node. Children of a `branch` are arena indices, with `0`
    (the arena's shared `null` node) meaning "no child". -/
inductive NodeData where
  /-- The absent node; encodes as `RLP("")`. -/
  | null
  /-- A 16-way branch. Our state and storage tries never store a value in
      a branch, and the decoder rejects one that does. -/
  | branch (children : Array Nat)
  /-- A leaf: a hex-prefix path remainder and the stored value. -/
  | leaf (path : ByteArray) (value : ByteArray)
  /-- An extension: a shared hex-prefix path and the child it skips to. -/
  | ext (path : ByteArray) (child : Nat)
  /-- An *unresolved* subtrie, known only by its 32-byte keccak digest. -/
  | digest (d : ByteArray)
  deriving Inhabited

/-- A partial trie: the node arena, the per-node parent-reference cache,
    and the root's index. -/
structure Trie where
  /-- The nodes. Index `0` is always `null`. -/
  nodes : Array NodeData
  /-- Cached parent references, parallel to `nodes`. -/
  refs : Array (Option ByteArray)
  /-- Index of the root node. -/
  root : Nat
  deriving Inhabited

/-- The empty trie. -/
def empty : Trie := { nodes := #[.null], refs := #[some nullRef], root := 0 }

/-- Trie operations that can fail (an unresolved node, a malformed
    stream, a value in a branch). -/
abbrev TrieM (α : Type) : Type := StateT Trie (Except String) α

/-- Read a node from the arena. -/
def node (t : Trie) (id : Nat) : NodeData := t.nodes[id]!

/-- Append a node, optionally with its parent reference already known,
    and return its index. -/
def addNode (d : NodeData) (r : Option ByteArray) : TrieM Nat := do
  let t ← get
  let id := t.nodes.size
  set { t with nodes := t.nodes.push d, refs := t.refs.push r }
  pure id

/-- Overwrite node `id` in place and invalidate its cached reference. -/
def setNode (id : Nat) (d : NodeData) : TrieM Unit := do
  let t ← get
  set { t with nodes := t.nodes.set! id d, refs := t.refs.set! id none }

----------------------------------------------------------------------------
-- Encoding and hashing
----------------------------------------------------------------------------

/-- Turn a node reference into the bytes its parent embeds: an under-32
    reference inline, a 32-byte digest as an RLP byte string. -/
def embed (r : ByteArray) : ByteArray :=
  if r.size < 32 then r else ByteArray.mk #[0xa0] ++ r

mutual

/-- The RLP encoding of node `id`. -/
partial def encodeNode (t : Trie) (id : Nat) : ByteArray :=
  match node t id with
  | .null => nullRef
  | .digest d => (Rlp.encodeBytes d).getD nullRef
  | .leaf path value =>
    (Rlp.encodeRawList [(Rlp.encodeBytes path).getD nullRef,
                        (Rlp.encodeBytes value).getD nullRef]).getD nullRef
  | .ext path child =>
    (Rlp.encodeRawList [(Rlp.encodeBytes path).getD nullRef,
                        embed (nodeRef t child)]).getD nullRef
  | .branch children =>
    (Rlp.encodeRawList
      ((children.toList.map (fun c => embed (nodeRef t c))) ++ [nullRef])).getD
      nullRef

/-- The reference for node `id`: the cached one when still valid, else
    the node's RLP if that is under 32 bytes, else its keccak digest. -/
partial def nodeRef (t : Trie) (id : Nat) : ByteArray :=
  match t.refs[id]! with
  | some r => r
  | none =>
    let enc := encodeNode t id
    if enc.size < 32 then enc else keccak enc

end

/-- The trie's root hash. -/
def rootHash (t : Trie) : ByteArray :=
  match node t t.root with
  | .null => emptyRoot
  | _ =>
    let r := nodeRef t t.root
    if r.size = 32 then r else keccak r

----------------------------------------------------------------------------
-- Lookup
----------------------------------------------------------------------------

/-- Resolve a nibble path against node `id`. -/
partial def getPath (t : Trie) (id : Nat) (k : Nibbles) :
    Except String (Option ByteArray) :=
  match node t id with
  | .null => .ok none
  | .digest d =>
    .error s!"witness trie: unresolved node {(EvmSemantics.Hex.bytesToHex d)}"
  | .leaf path value =>
    if fromCompact path == k then .ok (some value) else .ok none
  | .ext path child =>
    let p := fromCompact path
    if isPrefix p k then getPath t child (k.extract p.size k.size) else .ok none
  | .branch children =>
    if k.isEmpty then .ok none
    else
      let c := children[k[0]!.toNat]!
      if c = 0 then .ok none else getPath t c (k.extract 1 k.size)

/-- Look up `key` (a full byte-string key, hashed by the caller). -/
def lookup (t : Trie) (key : ByteArray) : Except String (Option ByteArray) :=
  getPath t t.root (toNibbles key)

/-- The three outcomes of resolving a key against a *partial* trie. The
    middle one is a genuine proof of absence; the last one means the
    witness says nothing either way. -/
inductive Found where
  /-- The trie binds the key to `v`. -/
  | value (v : ByteArray)
  /-- The trie proves the key is unbound. -/
  | absent
  /-- The path ran into an unresolved subtrie with this digest. -/
  | unresolved (digest : ByteArray)
  deriving Inhabited

/-- Resolve a nibble path, distinguishing "proved absent" from "not
    proved either way" instead of failing on the latter. -/
partial def probePath (t : Trie) (id : Nat) (k : Nibbles) : Found :=
  match node t id with
  | .null => .absent
  | .digest d => .unresolved d
  | .leaf path value =>
    if fromCompact path == k then .value value else .absent
  | .ext path child =>
    let p := fromCompact path
    if isPrefix p k then probePath t child (k.extract p.size k.size)
    else .absent
  | .branch children =>
    if k.isEmpty then .absent
    else
      let c := children[k[0]!.toNat]!
      if c = 0 then .absent else probePath t c (k.extract 1 k.size)

/-- Resolve `key`, distinguishing absence from non-proof. Callers that
    are *speculating* (asking about a key the block may never touch) use
    this and tolerate `unresolved`; callers serving a read the execution
    actually performed must treat `unresolved` as a witness defect. -/
def probe (t : Trie) (key : ByteArray) : Found :=
  probePath t t.root (toNibbles key)

----------------------------------------------------------------------------
-- Insertion
----------------------------------------------------------------------------

/-- A fresh 16-slot child array with everything absent. -/
def emptyChildren : Array Nat := Array.replicate 16 0

/-- Insert `value` at nibble path `k` under node `id`. Returns whether
    anything changed; the caller invalidates its own cached reference
    when it did. Mirrors openvm-eth's `insert_internal`, including its
    rejection of the "value stored in a branch" shapes that a
    fixed-length-key trie never produces. -/
partial def insertPath (id : Nat) (k : Nibbles) (value : ByteArray) :
    TrieM Bool := do
  let t ← get
  let changed ←
    match node t id with
    | .digest d => throw s!"witness trie: unresolved node {EvmSemantics.Hex.bytesToHex d}"
    | .null => do
      setNode id (.leaf (toCompact k true) value)
      pure true
    | .leaf path old =>
      let p := fromCompact path
      if p == k then
        if old == value then pure false
        else do setNode id (.leaf path value); pure true
      else do
        let c := lcp p k
        if c = p.size ∨ c = k.size then
          throw "witness trie: value in branch (leaf split)"
        let split := c + 1
        let l1 ← addNode (.leaf (toCompact (p.extract split p.size) true) old) none
        let l2 ← addNode (.leaf (toCompact (k.extract split k.size) true) value) none
        let children := (emptyChildren.set! p[c]!.toNat l1).set! k[c]!.toNat l2
        if c > 0 then
          let br ← addNode (.branch children) none
          setNode id (.ext (toCompact (p.extract 0 c) false) br)
        else
          setNode id (.branch children)
        pure true
    | .ext path child =>
      let p := fromCompact path
      if isPrefix p k then do
        let sub ← insertPath child (k.extract p.size k.size) value
        if sub then setNode id (.ext path child)
        pure sub
      else do
        let c := lcp p k
        if c = k.size then throw "witness trie: value in branch (ext split)"
        let split := c + 1
        let branchChild ←
          if split < p.size then
            addNode (.ext (toCompact (p.extract split p.size) false) child) none
          else pure child
        let leafId ← addNode
          (.leaf (toCompact (k.extract split k.size) true) value) none
        let children :=
          (emptyChildren.set! p[c]!.toNat branchChild).set! k[c]!.toNat leafId
        if c > 0 then
          let br ← addNode (.branch children) none
          setNode id (.ext (toCompact (p.extract 0 c) false) br)
        else
          setNode id (.branch children)
        pure true
    | .branch children => do
      if k.isEmpty then throw "witness trie: value in branch (empty key)"
      let i := k[0]!.toNat
      let c := children[i]!
      if c = 0 then do
        let leafId ← addNode
          (.leaf (toCompact (k.extract 1 k.size) true) value) none
        setNode id (.branch (children.set! i leafId))
        pure true
      else do
        let sub ← insertPath c (k.extract 1 k.size) value
        if sub then setNode id (.branch children)
        pure sub
  pure changed

/-- Insert `key ↦ value`.

    The empty trie is the one case the recursive walk cannot handle in
    place: its root *is* node `0`, and node `0` is also what a branch's
    child slot holds to mean "no child", so overwriting it with the new
    leaf would make every later absent child alias the root. Allocate a
    fresh node instead and re-point the root at it, leaving node `0`
    null for the life of the trie. -/
def insert (key value : ByteArray) : TrieM Bool := do
  let t ← get
  if t.root = 0 then
    let id ← addNode (.leaf (toCompact (toNibbles key) true) value) none
    modify (fun t' => { t' with root := id })
    pure true
  else insertPath t.root (toNibbles key) value

----------------------------------------------------------------------------
-- Deletion
----------------------------------------------------------------------------

/-- Prepend `n` to a child node's path when a branch or extension
    collapses onto it. -/
def collapse (t : Trie) (childId : Nat) (pre : Nibbles) :
    Except String NodeData :=
  match node t childId with
  | .leaf path value =>
    .ok (.leaf (toCompact (pre ++ fromCompact path) true) value)
  | .ext path child =>
    .ok (.ext (toCompact (pre ++ fromCompact path) false) child)
  | .branch _ => .ok (.ext (toCompact pre false) childId)
  | .digest d => .error s!"witness trie: unresolved node {EvmSemantics.Hex.bytesToHex d}"
  | .null => .error "witness trie: collapse onto null child"

/-- Delete nibble path `k` under node `id`, returning whether the key was
    present. Mirrors openvm-eth's `delete_internal`: a branch left with a
    single child collapses into a leaf or extension, and an extension
    whose child vanished or degenerated is rewritten. -/
partial def deletePath (id : Nat) (k : Nibbles) : TrieM Bool := do
  let t ← get
  match node t id with
  | .digest d => throw s!"witness trie: unresolved node {EvmSemantics.Hex.bytesToHex d}"
  | .null => pure false
  | .leaf path _ =>
    if fromCompact path == k then do setNode id .null; pure true
    else pure false
  | .ext path child => do
    let p := fromCompact path
    if !isPrefix p k then pure false
    else do
      let sub ← deletePath child (k.extract p.size k.size)
      if !sub then pure false
      else do
        let t' ← get
        match node t' child with
        | .null => do setNode id .null; pure true
        | _ => do
          let d ← liftM (m := Except String) (collapse t' child p)
          setNode id d
          pure true
  | .branch children => do
    if k.isEmpty then throw "witness trie: value in branch (empty key)"
    let i := k[0]!.toNat
    let c := children[i]!
    if c = 0 then pure false
    else do
      let sub ← deletePath c (k.extract 1 k.size)
      if !sub then pure false
      else do
        let t' ← get
        let children :=
          match node t' c with
          | .null => children.set! i 0
          | _ => children
        let live := (List.range 16).filter (fun j => children[j]! ≠ 0)
        match live with
        | [j] => do
          let d ← liftM (m := Except String)
            (collapse t' children[j]! #[UInt8.ofNat j])
          setNode id d
          pure true
        | _ => do
          setNode id (.branch children)
          pure true

/-- Delete `key`, reporting whether it was present. -/
def delete (key : ByteArray) : TrieM Bool := do
  let t ← get
  deletePath t.root (toNibbles key)

----------------------------------------------------------------------------
-- Leaf enumeration
----------------------------------------------------------------------------

/-- Collect every *resolved* leaf under node `id` as
    `(full key nibbles, value)`. Unresolved subtries contribute nothing;
    they are exactly the parts of the state the block never reads. -/
partial def leavesFrom (t : Trie) (id : Nat) (prefix' : Nibbles)
    (acc : Array (ByteArray × ByteArray)) : Array (ByteArray × ByteArray) :=
  match node t id with
  | .null => acc
  | .digest _ => acc
  | .leaf path value => acc.push (ofNibbles (prefix' ++ fromCompact path), value)
  | .ext path child => leavesFrom t child (prefix' ++ fromCompact path) acc
  | .branch children => Id.run do
    let mut out := acc
    for i in [0:16] do
      let c := children[i]!
      if c ≠ 0 then
        out := leavesFrom t c (prefix' ++ #[UInt8.ofNat i]) out
    return out

/-- Every resolved `(key, value)` pair in the trie. Keys are packed back
    into bytes, so a state trie yields 32-byte hashed addresses. -/
def leaves (t : Trie) : Array (ByteArray × ByteArray) :=
  leavesFrom t t.root #[] #[]

----------------------------------------------------------------------------
-- Decoding the node stream
----------------------------------------------------------------------------

/-- Decoder state: the node stream, the cursor, and the arena being
    built. -/
structure DecState where
  /-- The node stream. -/
  buf : ByteArray
  /-- Cursor into `buf`. -/
  pos : Nat
  /-- Nodes decoded so far. -/
  nodes : Array NodeData
  /-- Their parent references. -/
  refs : Array (Option ByteArray)
  deriving Inhabited

/-- The node-stream decoding monad. -/
abbrev NDec (α : Type) : Type := StateT DecState (Except String) α

/-- Parse an RLP header at `off`, returning whether it introduces a list,
    the payload offset and length, and the total encoded length. A byte
    below `0x80` is a one-byte string that *is* its own payload. -/
def rlpHeaderAt (buf : ByteArray) (off : Nat) :
    Except String (Bool × Nat × Nat × Nat) := do
  if off ≥ buf.size then throw s!"witness trie: rlp header past end at {off}"
  let p := buf[off]!.toNat
  if p < 0x80 then .ok (false, off, 1, 1)
  else if p < 0xb8 then .ok (false, off + 1, p - 0x80, 1 + (p - 0x80))
  else if p < 0xc0 then
    let n := p - 0xb7
    let len := bytesToBigEndianNat (buf.extract (off + 1) (off + 1 + n))
    .ok (false, off + 1 + n, len, 1 + n + len)
  else if p < 0xf8 then .ok (true, off + 1, p - 0xc0, 1 + (p - 0xc0))
  else
    let n := p - 0xf7
    let len := bytesToBigEndianNat (buf.extract (off + 1) (off + 1 + n))
    .ok (true, off + 1 + n, len, 1 + n + len)

/-- The reference a parent's item slice denotes: a 33-byte item is an RLP
    byte string wrapping a 32-byte digest, anything shorter is an inline
    node encoding. -/
def refOfItem (item : ByteArray) : ByteArray :=
  if item.size = 33 then item.extract 1 33 else item

/-- Append a node to the arena under construction. -/
def push (d : NodeData) (r : Option ByteArray) : NDec Nat := do
  let s ← get
  let id := s.nodes.size
  set { s with nodes := s.nodes.push d, refs := s.refs.push r }
  pure id

/-- Decode the node at the cursor, checking its reference against
    `expected`, and recursively decode its children. -/
partial def decodeNodeAt (expected : ByteArray) : NDec Nat := do
  let s ← get
  let start := s.pos
  let (isList, payOff, payLen, total) ←
    liftM (m := Except String) (rlpHeaderAt s.buf start)
  if start + total > s.buf.size then
    throw s!"witness trie: node at {start} overruns the stream"
  let enc := s.buf.extract start (start + total)
  let pad := (minAlign - total % minAlign) % minAlign
  set { s with pos := start + total + pad }
  -- Reference check (openvm-eth `decode_trie_internal`).
  let ref ←
    if total < 32 then
      if enc == expected then pure enc
      else throw s!"witness trie: ref mismatch (inline) at {start}"
    else if payLen = 32 ∧ !isList then
      let payload := s.buf.extract payOff (payOff + payLen)
      if payload == expected then pure expected
      else throw s!"witness trie: ref mismatch (digest) at {start}"
    else
      if keccak enc == expected then pure expected
      else throw s!"witness trie: ref mismatch (hash) at {start}"
  if !isList then
    if payLen = 0 then pure 0
    else if payLen = 32 then
      push (.digest (s.buf.extract payOff (payOff + payLen))) (some ref)
    else throw s!"witness trie: string node of {payLen} bytes at {start}"
  else
    -- Split the payload into its items (2 for leaf/extension, 17 for a
    -- branch), each as `(offset, total length, payload offset, payload
    -- length)`.
    let mut items : Array (Nat × Nat × Nat × Nat) := #[]
    let mut j := payOff
    let stop := payOff + payLen
    while j < stop do
      let (_, ipo, ipl, itl) ← liftM (m := Except String) (rlpHeaderAt s.buf j)
      items := items.push (j, itl, ipo, ipl)
      j := j + itl
    if j ≠ stop then throw s!"witness trie: item overrun in node at {start}"
    if items.size = 2 then
      let (o0, _, p0, l0) := items[0]!
      let (o1, t1, p1, l1) := items[1]!
      let path := s.buf.extract p0 (p0 + l0)
      let _ := o0
      if compactIsLeaf path then
        push (.leaf path (s.buf.extract p1 (p1 + l1))) (some ref)
      else
        let childRef := refOfItem (s.buf.extract o1 (o1 + t1))
        let child ← decodeNodeAt childRef
        push (.ext path child) (some ref)
    else if items.size = 17 then
      let mut children : Array Nat := Array.mkEmpty 16
      for i in [0:16] do
        let (o, tl, _, _) := items[i]!
        let itemBytes := s.buf.extract o (o + tl)
        if itemBytes == nullRef then children := children.push 0
        else
          let child ← decodeNodeAt (refOfItem itemBytes)
          children := children.push child
      let (ov, tv, _, _) := items[16]!
      if s.buf.extract ov (ov + tv) ≠ nullRef then
        throw s!"witness trie: branch with a value at {start}"
      push (.branch children) (some ref)
    else throw s!"witness trie: node with {items.size} items at {start}"

/-- Decode a whole node stream into a trie. The root's reference is
    derived from the stream itself (there is no parent to check it
    against); the caller must compare `rootHash` with the state root the
    block header commits to — that is the check that anchors the whole
    witness. -/
def decode (buf : ByteArray) : Except String Trie := do
  if buf.size = 0 then return empty
  -- The all-empty stream openvm-eth writes for an empty trie.
  if buf.size = 4 ∧ buf[0]! = 0x80 ∧ buf[1]! = 0 ∧ buf[2]! = 0 ∧ buf[3]! = 0 then
    return empty
  let (isList, payOff, payLen, total) ← rlpHeaderAt buf 0
  let enc := buf.extract 0 total
  let rootRef :=
    if total < 32 then enc
    else if !isList then buf.extract payOff (payOff + payLen)
    else keccak enc
  let init : DecState :=
    { buf := buf, pos := 0, nodes := #[.null], refs := #[some nullRef] }
  let (root, s) ← StateT.run (decodeNodeAt rootRef) init
  pure { nodes := s.nodes, refs := s.refs, root := root }

end WitnessTrie
end EvmSemantics
