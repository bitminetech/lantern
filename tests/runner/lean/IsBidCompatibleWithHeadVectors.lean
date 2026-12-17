import LanternReference.IsBidCompatibleWithHead

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected a CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 256 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [parent,payload,adjacent,late,equiv,head,full,block,status,answer] =>
      let a : IsBidCompatibleWithHead.Args := ⟨.mainnet,0,64,parent == 1,payload == 1,adjacent == 1,
        late == 1,equiv == 1,head == 1,full == 1,block == 1⟩
      if [parent,payload,adjacent,late,equiv,head,full,block].any (· > 1) ||
          (Status.OK,(IsBidCompatibleWithHead.decision a).toNat) != (status,answer) then
        throw (IO.userError s!"decision mismatch at {i}")
    | _ => throw (IO.userError s!"bad row {i}")
  IO.println s!"checked {rows.length} Gloas decisions"
  return 0
