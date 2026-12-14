import LanternReference.AppLineStart

open Lantern.Reference Lantern.Reference.AppLineStart EthLib.Base

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected AppLineStart CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.isEmpty then throw (IO.userError "empty AppLineStart CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [initial, status, count] =>
      if initial ≥ 2 ^ 64 || status != Status.OK || count != ByteOrder.ofLE ref then
        throw (IO.userError s!"AppLineStart mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed AppLineStart row {i + 1}")
  IO.println s!"checked {rows.length} AppLineStart rows using pinned ETHLIB byte order"
  return 0
