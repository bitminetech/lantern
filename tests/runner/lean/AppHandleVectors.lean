import LanternReference.AppHandle

open Lantern.Reference Lantern.Reference.AppHandle

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected AppHandle CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1728 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [base, relative, generation, status, expected] =>
      if [base, relative, generation, expected].any (· ≥ 2 ^ 64) || status != Status.OK then
        throw (IO.userError s!"invalid word at line {i + 1}")
      let n := EthLib.Base.ByteOrder.ofLE (encode base relative generation)
      if n != expected then throw (IO.userError s!"connection handle mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed handle at line {i + 1}")
  IO.println s!"checked {rows.length} handle vectors against the ETHLIB-encoded reference"
  return 0
