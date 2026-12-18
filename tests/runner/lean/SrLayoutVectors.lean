import LanternReference.SrLayout

open Lantern.Models Lantern.Reference Lantern.Reference.SrLayout

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected layout vectors")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 488 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let mainnet::gloas::count::mode::size::trees::words := fields | throw (IO.userError s!"short {k}")
    let preset : Preset := if mainnet = 1 then .mainnet else .minimal
    let fork : Fork := if gloas = 1 then .gloas else .phase0
    let rs := tableFor preset fork
    if mainnet > 1 || gloas > 1 || mode > 1 ||
        count > (StoreSize.parameters preset).VALIDATOR_REGISTRY_LIMIT.toNat ||
        trees != rs.length || size != finish count (header rs) rs ||
        words != headers count (header rs) rs then
      throw (IO.userError s!"layout mismatch {k}")
  IO.println s!"checked {rows.length} state cache layouts"
  return 0
