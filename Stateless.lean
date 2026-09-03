import EvmSemantics.Stateless.Verify
import EvmSemantics.Data.Hex

/-!
`stateless` — the stateless block verifier's command line.

Same shape as openvm-eth's zkVM guest (`bin/stateless-guest`): read one
`StatelessExecutorInput`, verify the state transition it witnesses, and
emit the block hash. The guest reads its input from a zkVM hint stream
and reveals the hash as its public output; this binary reads a file and
prints it, so the two can be run against the same witness and diffed.

```
stateless <witness-file> [--quiet] [--trace]
```

Exit status is `0` when the block verifies, `1` when it does not, and `2`
on a usage error. `BLOCK_HASH=0x…` is printed on success, preceded by a
short report unless `--quiet` is given.

`--trace` executes the block and prints a per-transaction summary
(status, gas, log count) plus what the witness resolution had to do,
*without* the consensus checks — the way to see how far a block gets when
verification rejects it.
-/

open EvmSemantics

/-- Print the verification report. -/
def printReport (r : Stateless.Report) : IO Unit := do
  IO.println s!"block          : {r.number}"
  IO.println s!"gas used       : {r.gasUsed}"
  IO.println s!"resolution     : {r.passes} pass(es), \
{r.resolved.1} accounts / {r.resolved.2} storage slots"
  if r.codeMissing > 0 then
    IO.println s!"code not shipped for {r.codeMissing} resolved account(s)"

/-- Verify the witness at `path`. -/
def verifyFile (path : String) (quiet : Bool) : IO UInt32 := do
  let buf ← IO.FS.readBinFile path
  unless quiet do
    IO.println s!"witness        : {path} ({buf.size} bytes)"
  let t0 ← IO.monoMsNow
  match Stateless.decode buf with
  | .error e =>
    IO.eprintln s!"stateless: {e}"
    pure 1
  | .ok input =>
    let t1 ← IO.monoMsNow
    match Stateless.execute input with
    | .error e =>
      IO.eprintln s!"VERIFICATION FAILED: {e}"
      pure 1
    | .ok exec =>
      let t2 ← IO.monoMsNow
      match Stateless.finish input exec with
      | .error err =>
        IO.eprintln s!"VERIFICATION FAILED: {err}"
        pure 1
      | .ok report =>
        let t3 ← IO.monoMsNow
        unless quiet do
          printReport report
          IO.println s!"timing         : decode {t1 - t0}ms, \
execute {t2 - t1}ms, post-state {t3 - t2}ms"
        IO.println s!"BLOCK_HASH=0x{Hex.bytesToHex report.blockHash}"
        pure 0

/-- Execute the block and print a per-transaction trace, skipping the
    consensus checks. -/
def traceFile (path : String) : IO UInt32 := do
  let buf ← IO.FS.readBinFile path
  match Stateless.decode buf with
  | .error e => IO.eprintln s!"stateless: {e}"; pure 1
  | .ok input =>
    match Stateless.execute input with
    | .error e => IO.eprintln s!"EXECUTION FAILED: {e}"; pure 1
    | .ok e =>
      IO.println s!"passes {e.passes}  gasUsed {e.run.gasUsed} \
(header {input.header.gasUsed})"
      let mut prev := 0
      for idx in [0:e.run.receipts.size] do
        let r := e.run.receipts[idx]!
        let t := input.transactions[idx]!
        IO.println s!"tx {idx}: type {t.txType} status {r.status} \
gas {r.cumulativeGasUsed - prev} limit {t.gasLimit} logs {r.logs.size}"
        prev := r.cumulativeGasUsed
      IO.println s!"resolved {e.demand.accounts.size} accounts, \
{e.demand.slots.size} slots; unproven: {e.pre.unresolvedAccounts.size} \
accounts, {e.pre.unresolvedSlots.size} slots; \
{e.pre.codeMissing.size} account(s) without code"
      pure 0

/-- Entry point. -/
def main (args : List String) : IO UInt32 := do
  let flags := args.filter (fun a => a.startsWith "--")
  match args.filter (fun a => !a.startsWith "--") with
  | [path] =>
    if flags.contains "--trace" then traceFile path
    else verifyFile path (flags.contains "--quiet")
  | _ =>
    IO.eprintln "usage: stateless <witness-file> [--quiet] [--trace]"
    pure 2
