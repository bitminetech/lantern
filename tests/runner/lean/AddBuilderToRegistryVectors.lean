import EthLib.Consensus.Transition.Upgrade
import LanternReference.AddBuilderToRegistry
import EthLib.Consensus.Transition.Genesis

open Lantern.Reference.AddBuilderToRegistry EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

private def base (p : Lantern.Models.Preset) :=
  Lantern.Reference.GetIndexForNewBuilder.stateAt p (fun _ => 0) 0

private def verify (model : Lantern.Models.Preset) (rows : List String) : IO Unit := do
  let p := Lantern.Reference.GetIndexForNewBuilder.toEthLibPreset model
  let initial := base model
  for (row,i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if fields.length != 22 || fields.any (· >= 2^64) then throw (IO.userError "invalid u64 vector")
    let t := fields.toArray
    let bytes := ((fields.drop 8 |>.take 9).flatMap fun v => (ByteOrder.toLE 8 v).toList).toArray
    let key : EthLib.Cryptography.Bls.BLSPubkey := ⟨Vector.ofFn fun j => bytes[j.val]!⟩
    let recipient : ExecutionAddress := Vector.ofFn fun j => bytes[48+j.val]!
    let now := computeEpochAtSlot p t[0]!.toUInt64
    let old : Array Builder := (Array.range t[4]!).map fun j =>
      ⟨key,0,recipient,if t[7]!.testBit j then 0 else 1,0,if t[6]!.testBit j then now else now+1⟩
    let state := { initial with slot := t[0]!.toUInt64, builders := fun _ => ⟨old⟩ }
    let idx := getIndexForNewBuilder state (by decide)
    let .ok post := addBuilderToRegistry state (by decide) key t[3]!.toUInt8 recipient
        t[2]!.toUInt64 t[1]!.toUInt64 | throw (IO.userError "unexpected failure")
    let result := (post.builders (by decide)).data
    let some inserted := result[idx]? | throw (IO.userError "missing entry")
    let code : Nat := if result.size * 96 > old.size * 96 + t[5]! then 1 else 0
    if idx != t[17]! || code != t[18]! || (if code == 0 then result.size else old.size) != t[19]! ||
        inserted.depositEpoch.toNat != t[if p.SLOTS_PER_EPOCH == 32 then 20 else 21]! ||
        inserted.balance.toNat != t[2]! || inserted.version.toNat != t[3]! ||
        inserted.pubkey != key || inserted.executionAddress != recipient ||
        inserted.withdrawableEpoch != FAR_FUTURE_EPOCH then
      throw (IO.userError s!"ETHLIB mismatch at row {i}")

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  verify .mainnet rows
  verify .minimal rows
  IO.println "checked 256 ETHLIB registry cases"
  return 0
