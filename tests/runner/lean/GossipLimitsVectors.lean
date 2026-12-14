import LanternReference.ExecutionRequestsLimits
import LanternReference.BlockBodyOperationLimits

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected gossip limits CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 221 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [tag, a, b, c, d, e, f, g, status] =>
      if tag != (if i < 44 then 0 else 1) || [a,b,c,d,e,f,g].any (· ≥ 2^64) ||
          (tag == 0 && e + f + g != 0) then throw (IO.userError s!"invalid vector {i}")
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let actual := if tag = 0 then ExecutionRequestsLimits.reference preset [a,b,c,d]
                      else BlockBodyOperationLimits.reference preset [a,b,c,d,e,f,g]
        if actual != status then throw (IO.userError s!"gossip limit mismatch {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} vectors against Gloas ETHLIB bounds for both presets"
  return 0
