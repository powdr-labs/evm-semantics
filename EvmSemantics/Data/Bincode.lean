module

public import EvmSemantics.Data.UInt256
public import EvmSemantics.Data.Bytes

/-!
`EvmSemantics.Bincode` — a reader for the [bincode](https://docs.rs/bincode)
`config::standard()` wire format, which is what the openvm-eth host writes
when it caches a stateless-verifier witness (`bincode::serde::encode_into_std_write`
with the standard config).

Only the decoding direction is implemented, and only the subset the witness
uses:

* **varints** — integers are length-prefixed by magnitude: a lead byte
  `< 251` *is* the value; `251` introduces a 2-byte, `252` a 4-byte, `253`
  an 8-byte and `254` a 16-byte little-endian payload.
* **byte strings / sequences** — a varint element count, then the elements.
  `serialize_bytes` and `Vec<u8>` coincide on the wire, so both read with
  `bytes`.
* **`Option`** — a single `0` / `1` tag byte, then the payload when `1`.
* **enums** — a varint variant index, then the variant's fields.

Fixed-width integers of the *hashed* kind (`alloy`'s `U64`/`U128`/`U256`,
`B64`/`B256`) are not varints at all: they serialize as byte strings holding
their big-endian representation, which is why `beNat` exists alongside
`varint`. Which of the two a given field uses is a property of the Rust type
that field was declared with, so the layouts in
`EvmSemantics.Stateless.Input` pin it per field.

Decoding runs in `Dec := StateT Reader (Except String)`: every primitive
either advances the cursor or fails with a message naming the offset, so a
malformed witness is reported rather than silently misparsed.
-/

@[expose] public section

namespace EvmSemantics
namespace Bincode

/-- A cursor into an input buffer: the bytes plus the current offset. -/
structure Reader where
  /-- The full input buffer. -/
  buf : ByteArray
  /-- Offset of the next unread byte. -/
  pos : Nat
  deriving Inhabited

/-- The decoding monad: a `Reader` cursor threaded through `Except String`. -/
abbrev Dec (α : Type) : Type := StateT Reader (Except String) α

/-- Run a decoder over `buf` from offset `0`, returning the value and the
    offset reached. -/
def run {α : Type} (d : Dec α) (buf : ByteArray) : Except String (α × Nat) := do
  let (a, r) ← StateT.run d { buf := buf, pos := 0 }
  pure (a, r.pos)

/-- The current offset. -/
def pos : Dec Nat := do pure (← get).pos

/-- Whether the cursor has reached the end of the buffer. -/
def atEnd : Dec Bool := do
  let r ← get
  pure (r.pos ≥ r.buf.size)

/-- Read one byte, failing at end of input. -/
def u8 : Dec UInt8 := do
  let r ← get
  if r.pos ≥ r.buf.size then
    throw s!"bincode: unexpected end of input at {r.pos}"
  set { r with pos := r.pos + 1 }
  pure r.buf[r.pos]!

/-- Read exactly `n` bytes, failing if fewer remain. -/
def take (n : Nat) : Dec ByteArray := do
  let r ← get
  if r.pos + n > r.buf.size then
    throw s!"bincode: want {n} bytes at {r.pos}, only {r.buf.size - r.pos} left"
  set { r with pos := r.pos + n }
  pure (r.buf.extract r.pos (r.pos + n))

/-- Little-endian value of `n` freshly read bytes. -/
def leNat (n : Nat) : Dec Nat := do
  let bs ← take n
  let mut acc := 0
  for i in [0:n] do
    acc := acc + bs[i]!.toNat * 256 ^ i
  pure acc

/-- A bincode variable-length integer (see this module's header). -/
def varint : Dec Nat := do
  let b ← u8
  match b.toNat with
  | 251 => leNat 2
  | 252 => leNat 4
  | 253 => leNat 8
  | 254 => leNat 16
  | 255 => throw s!"bincode: reserved varint lead byte 255 at {← pos}"
  | v   => pure v

/-- A length-prefixed byte string (`serialize_bytes` / `Vec<u8>` / `&str`). -/
def bytes : Dec ByteArray := do
  let n ← varint
  take n

/-- A length-prefixed byte string read as a big-endian natural. This is how
    `alloy`'s `U64`/`U128`/`U256` and `B64`/`B256` reach the wire. -/
def beNat : Dec Nat := do
  let bs ← bytes
  pure (EvmSemantics.Data.Bytes.bytesToBigEndianNat bs)

/-- A byte string that must have exactly `n` bytes (a fixed-size hash or
    address). -/
def fixed (n : Nat) : Dec ByteArray := do
  let p ← pos
  let bs ← bytes
  if bs.size ≠ n then
    throw s!"bincode: expected {n}-byte string at {p}, got {bs.size}"
  pure bs

/-- An `Option`: tag byte `0` for `none`, `1` followed by the payload for
    `some`. -/
def option {α : Type} (d : Dec α) : Dec (Option α) := do
  let p ← pos
  match (← u8).toNat with
  | 0 => pure none
  | 1 => some <$> d
  | t => throw s!"bincode: bad Option tag {t} at {p}"

/-- A `Vec<α>`: a varint element count followed by that many elements. -/
def vec {α : Type} (d : Dec α) : Dec (Array α) := do
  let n ← varint
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (← d)
  pure out

/-- A `bool`, as bincode's single `0` / `1` byte. -/
def bool : Dec Bool := do
  let p ← pos
  match (← u8).toNat with
  | 0 => pure false
  | 1 => pure true
  | t => throw s!"bincode: bad bool byte {t} at {p}"

/-- Fail unless the cursor is exactly at end of input. Used as the final
    check on a witness file: trailing bytes mean the layout is wrong. -/
def expectEnd : Dec Unit := do
  let r ← get
  if r.pos ≠ r.buf.size then
    throw s!"bincode: {r.buf.size - r.pos} trailing bytes at {r.pos}"

end Bincode
end EvmSemantics
