import LanternReference.SrLevelsUsed

open Lantern.Reference Lantern.Reference.SrLevelsUsed EthLib.Base

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected SrLevelsUsed CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 568 then throw (IO.userError "wrong row count in SrLevelsUsed CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [initial, status, count] =>
      if initial ≥ 2 ^ 64 || status != Status.OK || count != ByteOrder.ofLE ref then
        throw (IO.userError s!"SrLevelsUsed mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed SrLevelsUsed row {i + 1}")
  IO.println s!"checked {rows.length} SrLevelsUsed rows using pinned ETHLIB progressive windows and byte order"
  return 0
