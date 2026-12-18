import LanternReference.UpgradeBid
import EthLib.Consensus.Transition.Genesis

open Lantern.Reference.UpgradeBid EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

private def base (p : Preset) (c : Config) : BeaconState p .fusaka :=
  let z := Vector.replicate 32 (0 : UInt8)
  let initial : BeaconState p .phase0 := emptyGenesisState c (by decide) 0 z 0 z
  carryFields c .fusaka initial (by decide) (by decide)

private def verify (p : Preset) (c : Config) (rows : List String) : IO Unit := do
  let initial := base p c
  let .ok root := SszType.hashTreeRoot (ExecutionRequests.empty p .glamsterdam)
    | throw (IO.userError "empty requests rejected")
  for (row,i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if fields.length != 49 || fields.any (· >= 2^64) then throw (IO.userError "invalid u64 vector")
    let input := (fields.take 18).toArray
    let bytes := ((fields.take 16).flatMap fun v => (ByteOrder.toLE 8 v).toList).toArray
    let take (k : Nat) := Vector.ofFn (n := 32) fun j => bytes[k+j.val]!
    let header := { ExecutionPayloadHeader.empty p .fusaka with
      parentHash := take 0, blockHash := take 64, prevRandao := take 96, gasLimit := input[16]!.toUInt64 }
    let s := { initial with
      latestExecutionPayloadHeader := fun _ => header
      latestBlockHeader := { initial.latestBlockHeader with
        parentRoot := take 32, slot := input[17]!.toUInt64 } }
    let bid := upgradeBid s root
    for (word,j) in (fields.drop 18).zipIdx do
      if encode bid j != word then throw (IO.userError s!"ETHLIB mismatch at {i}/{j}")

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  verify .mainnet .mainnet rows
  verify .minimal .minimal rows
  IO.println "checked 256 ETHLIB bid cases"
  return 0
