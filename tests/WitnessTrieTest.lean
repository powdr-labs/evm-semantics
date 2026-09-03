module

public import EvmSemantics.Data.WitnessTrie
public import EvmSemantics.Data.Mpt
public import EvmSemantics.Data.Hex

/-!
`witnesstrietests` — a differential test of the *partial* trie
(`EvmSemantics.Data.WitnessTrie`, which inserts and deletes incrementally
and rehashes only what changed) against the *full* trie
(`EvmSemantics.Data.Mpt`, which rebuilds from the complete key→value list
and is already covered by the `trietests` conformance suite).

The two share no code, so agreeing on a root is real evidence. Each round
builds a pseudo-random key/value set, inserts it into an empty
`WitnessTrie` one key at a time, and checks the resulting root against
`Mpt.rootHash` of the same pairs; then deletes a third of the keys and
checks again against the rebuilt root of what remains. That exercises
every structural transition the two implementations can disagree on —
leaf splits, extension splits, branch collapse on delete, and the
inline-vs-hashed node reference boundary at 32 bytes.

Keys are 32 bytes, as they are in a state or storage trie. Values vary in
length across the 32-byte reference boundary, so both the inline and the
hashed child-reference paths are hit.
-/

@[expose] public section

namespace WitnessTrieTest

open EvmSemantics

/-- A 64-bit linear congruential generator (the constants are Knuth's
    MMIX), so the corpus is pseudo-random but identical on every run. -/
def next (seed : UInt64) : UInt64 := seed * 6364136223846793005 + 1442695040888963407

/-- `n` bytes derived from `seed`, plus the seed to continue from. -/
def bytesOf (seed : UInt64) (n : Nat) : ByteArray × UInt64 := Id.run do
  let mut s := seed
  let mut out : Array UInt8 := Array.mkEmpty n
  for _ in [0:n] do
    s := next s
    out := out.push (UInt8.ofNat ((s >>> 33).toNat % 256))
  return (ByteArray.mk out, s)

/-- A corpus of `n` distinct 32-byte keys with values of varying length. -/
def corpus (seed : UInt64) (n : Nat) : Array (ByteArray × ByteArray) := Id.run do
  let mut s := seed
  let mut out : Array (ByteArray × ByteArray) := Array.mkEmpty n
  for i in [0:n] do
    let (k, s1) := bytesOf s 32
    -- Value lengths sweep 1 … 40 bytes, straddling the 32-byte boundary
    -- at which a child stops being inlined and becomes a hash.
    let (v, s2) := bytesOf s1 (1 + i % 40)
    s := s2
    out := out.push (k, v)
  return out

/-- The full-trie root of `pairs`, as a hex string. -/
def fullRoot (pairs : List (ByteArray × ByteArray)) : String :=
  match Mpt.rootHash pairs with
  | some r => Hex.bytesToHex (Rlp.uint256ToBytes32 r)
  | none => "<encode failed>"

/-- Insert `pairs` into an empty partial trie and return its root as a hex
    string, or the failure message. -/
def incrementalRoot (pairs : List (ByteArray × ByteArray))
    (deletions : List ByteArray) : Except String String := do
  let mut t := WitnessTrie.empty
  for (k, v) in pairs do
    let (_, t') ← StateT.run (WitnessTrie.insert k v) t
    t := t'
  for k in deletions do
    let (_, t') ← StateT.run (WitnessTrie.delete k) t
    t := t'
  pure (Hex.bytesToHex (WitnessTrie.rootHash t))

/-- One round: build `n` pairs, compare the two roots, then delete every
    third key and compare again. Returns the failures. -/
def round (seed : UInt64) (n : Nat) : List String := Id.run do
  let pairs := (corpus seed n).toList
  let mut msgs : List String := []
  -- Insert-only.
  let expected := fullRoot pairs
  match incrementalRoot pairs [] with
  | .error e => msgs := s!"n={n}: insert failed: {e}" :: msgs
  | .ok got =>
    if got ≠ expected then
      msgs := s!"n={n}: insert root {got} ≠ {expected}" :: msgs
  -- Insert, then delete every third key.
  let deleted := pairs.zipIdx.filterMap
    (fun (kv, i) => if i % 3 = 0 then some kv.1 else none)
  let kept := pairs.zipIdx.filterMap
    (fun (kv, i) => if i % 3 = 0 then none else some kv)
  let expected2 := fullRoot kept
  match incrementalRoot pairs deleted with
  | .error e => msgs := s!"n={n}: delete failed: {e}" :: msgs
  | .ok got =>
    if got ≠ expected2 then
      msgs := s!"n={n}: post-delete root {got} ≠ {expected2}" :: msgs
  return msgs

/-- The empty trie's root, which both implementations must agree is
    `keccak(RLP(""))`. -/
def emptyRootOk : Bool :=
  Hex.bytesToHex WitnessTrie.emptyRoot ==
    "56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421"

end WitnessTrieTest

open WitnessTrieTest in
/-- Run the differential rounds and report. -/
def main : IO UInt32 := do
  let mut failures : List String := []
  if !emptyRootOk then
    failures := "empty root mismatch" :: failures
  -- Sizes chosen to cover a single leaf, a shallow branch, and a trie
  -- deep enough for extension nodes and hashed references.
  for (seed, n) in [(1, 1), (2, 2), (3, 5), (4, 17), (5, 64), (6, 200)] do
    failures := failures ++ round (UInt64.ofNat seed) n
  if failures.isEmpty then
    IO.println "witnesstrietests: all rounds agree with the full-trie root"
    pure 0
  else
    for f in failures do IO.eprintln s!"FAIL {f}"
    pure 1
