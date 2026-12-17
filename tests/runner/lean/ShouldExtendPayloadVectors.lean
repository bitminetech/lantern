import LanternReference.ShouldExtendPayload

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected a CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 32 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [verified,timely,available,child,full,status,answer] =>
      let a : ShouldExtendPayload.Args := ⟨.mainnet,0,40,verified == 1,timely == 1,
        available == 1,child == 1,full == 1⟩
      if [verified,timely,available,child,full].any (· > 1) ||
          (Status.OK,(ShouldExtendPayload.decision a).toNat) != (status,answer) then
        throw (IO.userError s!"decision mismatch at {i}")
    | _ => throw (IO.userError s!"bad row {i}")
  IO.println s!"checked {rows.length} Gloas decisions"
  return 0
