import EvmSemantics.Stateless.Input
import EvmSemantics.Data.Hex
import EvmSemantics.Data.WitnessTrie
import EvmSemantics.Data.RlpDecode

open EvmSemantics

/-- Temporary stage-1 driver: decode a witness and report the header,
    block hash and transaction root. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let buf ← IO.FS.readBinFile path
    IO.println s!"input: {buf.size} bytes"
    match Stateless.decode buf with
    | .error e => IO.println s!"decode error: {e}"; pure 1
    | .ok i =>
      let h := i.header
      IO.println s!"block number  : {h.number}"
      IO.println s!"gas used/limit: {h.gasUsed} / {h.gasLimit}"
      IO.println s!"txs           : {i.transactions.size}"
      IO.println s!"withdrawals   : {(i.withdrawals.map (·.size)).getD 0}"
      IO.println s!"ancestors     : {i.ancestorHeaders.size}"
      IO.println s!"state nodes   : {i.parentState.stateTrie.1}"
      IO.println s!"storage tries : {i.parentState.storageTries.size}"
      IO.println s!"bytecodes     : {i.bytecodes.size}"
      match h.hash with
      | none => IO.println "block hash: <encode failed>"
      | some bh => IO.println s!"block hash    : {EvmSemantics.Hex.bytesToHex bh}"
      match Block.transactionsRoot i.transactions with
      | none => IO.println "tx root: <encode failed>"
      | some tr =>
        IO.println s!"tx root       : {EvmSemantics.Hex.bytesToHex tr}"
        IO.println s!"tx root expect: {EvmSemantics.Hex.bytesToHex h.transactionsRoot}"
        IO.println s!"tx root match : {tr.toList == h.transactionsRoot.toList}"
      let (n, sb) := i.parentState.stateTrie
      match WitnessTrie.decode sb with
      | .error e => IO.println s!"state trie decode error: {e}"; return 1
      | .ok t =>
        IO.println s!"state nodes   : decoded {t.nodes.size} (expected {n})"
        let rh := WitnessTrie.rootHash t
        IO.println s!"state root    : {EvmSemantics.Hex.bytesToHex rh}"
        let exp := i.parentHeader.stateRoot
        IO.println s!"state root exp: {EvmSemantics.Hex.bytesToHex exp}"
        IO.println s!"state root ok : {rh.toList == exp.toList}"
        let mut bad := 0
        let mut slots := 0
        for (ha, cnt, sbytes) in i.parentState.storageTries do
          let _ := cnt
          match WitnessTrie.decode sbytes with
          | .error e => IO.println s!"storage trie decode error: {e}"; bad := bad + 1
          | .ok st =>
            slots := slots + (WitnessTrie.leaves st).size
            match WitnessTrie.lookup t ha with
            | .error e => IO.println s!"account lookup error: {e}"; bad := bad + 1
            | .ok acc =>
              let expRoot :=
                match acc with
                | none => WitnessTrie.emptyRoot
                | some raw =>
                  match EvmSemantics.Rlp.decode raw with
                  | some (EvmSemantics.Rlp.Item.list [_, _, EvmSemantics.Rlp.Item.bytes sr, _]) => sr
                  | _ => ByteArray.empty
              if (WitnessTrie.rootHash st).toList != expRoot.toList then
                bad := bad + 1
        IO.println s!"storage roots : {i.parentState.storageTries.size - bad} ok, {bad} bad"
        IO.println s!"resolved slots: {slots}"
        IO.println s!"account leaves: {(WitnessTrie.leaves t).size}"
      pure 0
  | _ => IO.println "usage: stateless <witness-file>"; pure 2
