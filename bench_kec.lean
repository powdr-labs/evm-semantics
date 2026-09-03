import EvmSemantics.Crypto.Keccak256

open EvmSemantics

/-- Hash `n` distinct buffers of `sz` bytes and return a checksum, to
    measure keccak throughput on witness-node-sized inputs. -/
def main : IO Unit := do
  let sz := 300
  let n := 20000
  let base := ByteArray.mk (Array.replicate sz 0x5a)
  let t0 ← IO.monoMsNow
  let mut acc : UInt64 := 0
  for i in [0:n] do
    let b := base.set! 0 (UInt8.ofNat (i % 256))
    let h := Crypto.Keccak.hash b
    acc := acc + (UInt8.toUInt64 h[0]!)
  let t1 ← IO.monoMsNow
  IO.println s!"{n} keccak of {sz}B: {t1 - t0} ms (checksum {acc})"
