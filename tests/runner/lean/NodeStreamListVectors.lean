import LanternReference.NodeStreamList

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected stream list CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 448 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [id, own, first, stride, status, expected] =>
      if status != Status.OK || [id, own, first, stride, expected].any (· ≥ 2^64) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let v := if p.toNat < 8 then id else if p.toNat < 16 then own
          else if p.toNat < 24 then first else stride
        BitVec.ofNat 8 (v >>> (8*(p.toNat%8)))
      if NodeStreamList.ref m ⟨.mainnet, 0, 8, 32⟩ != expected then
        throw (IO.userError s!"ETHLIB stream list mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB stream list vectors"
  return 0
