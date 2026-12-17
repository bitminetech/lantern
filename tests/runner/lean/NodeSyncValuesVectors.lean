import LanternReference.NodeSyncValues

open Lantern.Reference.NodeSyncValues

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected a CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1458 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    let some [t,r,p,q,m,n] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError s!"bad row {i}")
    if t < 1000000000 || t ≥ 2^64 || r > 2097152 then
      throw (IO.userError s!"invalid input at {i}")
    for (preset,x,y) in [(Lantern.Models.Preset.mainnet,p,q),(.minimal,m,n)] do
      let a : Args := ⟨preset,4096,8192,UInt64.ofNat t,UInt64.ofNat r⟩
      let .ok u := resolved a | throw (IO.userError s!"participant error at {i}")
      let .ok v := EthLib.Consensus.syncProposerReward u | throw (IO.userError s!"proposer error at {i}")
      if u.toNat != x || v.toNat != y then throw (IO.userError s!"reward mismatch at {i}")
  IO.println s!"checked {rows.length} reward pairs for mainnet and minimal"
  return 0
