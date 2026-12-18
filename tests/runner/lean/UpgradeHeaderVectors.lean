import LanternReference.UpgradeHeader

open Lantern.Reference Lantern.Reference.UpgradeHeader
open EthLib.Base

private def decode (p : EthLib.Consensus.Preset) (k : Stage) (xs : Array Nat) :
    Option (EthLib.Consensus.ExecutionPayloadHeader p k.source) := do
  let bytes := (xs.toList.flatMap fun v => (ByteOrder.toLE 8 v).toList).toArray
  let take (i n : Nat) := Vector.ofFn (n := n) fun j => bytes[i+j.val]!
  let data := bytes.extract (old k) (old k + xs[57]!)
  if ok : data.size ≤ p.MAX_EXTRA_DATA_BYTES.toNat then
    return { parentHash := take 8 32
             feeRecipient := take 40 20
             stateRoot := take 60 32
             receiptsRoot := take 92 32
             logsBloom := take 124 p.BYTES_PER_LOGS_BLOOM.toNat
             prevRandao := take 380 32
             blockNumber := UInt64.ofNat xs[52]!
             gasLimit := UInt64.ofNat xs[53]!
             gasUsed := UInt64.ofNat xs[54]!
             timestamp := UInt64.ofNat xs[55]!
             extraData := ⟨data,ok⟩
             baseFeePerGas := BitVec.ofNat 256 (ByteOrder.ofLE (take 464 32))
             blockHash := take 496 32
             transactionsRoot := take 528 32
             withdrawalsRoot := fun _ => take 560 32
             blobGasUsed := fun _ => 0
             excessBlobGas := fun _ => 0 }
  else none

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1056 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    let some (fork :: fill :: status :: data) := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad vector")
    let k := if fork = 0 then Stage.capella else Stage.deneb
    let words := old k / 8 + 4
    let xs := (data.take words).toArray
    if fork != i / 528 || fill != (i % 528 / 33) * 17 || status != 0 ||
       xs[57]! != i % 33 || data.length != words + slots k then
      throw (IO.userError s!"bad layout at {i}")
    for p in [EthLib.Consensus.Preset.mainnet, EthLib.Consensus.Preset.minimal] do
      let some h := decode p k xs | throw (IO.userError "bad previous header")
      let after := h.upgrade k.target
      for (word,j) in (data.drop words).zipIdx do
        if encode k after j != word then throw (IO.userError s!"ETHLIB mismatch at {i}/{j}")
  IO.println s!"checked {rows.length} header upgrades with ETHLIB for both presets"
  return 0
