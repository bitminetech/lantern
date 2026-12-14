import LanternReference.AppLineClear

open Lantern.Reference Lantern.Reference.AppLineClear EthLib.Base

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected AppLineClear CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.isEmpty then throw (IO.userError "empty AppLineClear CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [initial, status, count] =>
      if initial ≥ 2 ^ 64 || status != Status.OK || count != ByteOrder.ofLE ref then
        throw (IO.userError s!"AppLineClear mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed AppLineClear row {i + 1}")
  IO.println s!"checked {rows.length} AppLineClear rows using pinned ETHLIB byte order"
  return 0
