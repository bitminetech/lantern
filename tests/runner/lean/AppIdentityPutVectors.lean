import LanternReference.AppIdentityPut

open Lantern.Reference Lantern.Reference.AppIdentityPut

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected identity event CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [fill, salt, size, kind, reserved, extent, offset, count] =>
      if fill > 255 || salt > 255 || [size, kind, reserved, extent, offset, count] !=
          (List.range 6).map ref then
        throw (IO.userError s!"wrong identity header at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB identity event cases"
  return 0
