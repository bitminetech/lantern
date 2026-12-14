import LanternReference.NodeSegmentEnd

open Lantern.Reference Lantern.Reference.NodeSegmentEnd

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected NodeSegmentEnd CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2048 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [q, c, ce, b, be, status, expected] =>
      if [q, c, ce, b, be, expected].any (· ≥ 2 ^ 64) || status != Status.OK then
        throw (IO.userError s!"invalid word at line {i + 1}")
      let n := EthLib.Base.ByteOrder.ofLE (encode q c ce b be)
      if n != expected then throw (IO.userError s!"segment end mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed segment at line {i + 1}")
  IO.println s!"checked {rows.length} segment vectors against the ETHLIB-encoded reference"
  return 0
