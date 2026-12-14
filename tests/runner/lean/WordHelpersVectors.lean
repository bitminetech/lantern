import LanternReference.NodeOpFork
import LanternReference.AppHexDigit

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected word helper CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2328 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, value, topic, status, expected] =>
      if topic ≥ 2 ^ 64 || status != Status.OK ||
          (if i < 2072 then kind != 0 || value ≥ 8 else kind != 1 || value ≥ 256 || topic != 0) then
        throw (IO.userError s!"invalid word at line {i + 1}")
      let n := if kind = 0 then NodeOpFork.reference value topic else AppHexDigit.reference value
      if n != expected then throw (IO.userError s!"reference mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed vector at line {i + 1}")
  IO.println s!"checked {rows.length} operation fork and hex digit vectors against the ETHLIB references"
  return 0
