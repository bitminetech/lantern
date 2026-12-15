import LanternReference.NodeBlobsHeld

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected blob CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 264 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 7 || v[0]! == 0 || v[0]! > 64 || v[1]! > 67 || v.size != 7 + v[1]! * 9 ||
        v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    let m : Memory := fun p => BitVec.ofNat 8 (v[p.toNat / 8]! >>> (8 * (p.toNat%8)))
    let a : NodeBlobsHeld.Args := ⟨.mainnet,48,16,0,8192,v[1]!⟩
    if NodeBlobsHeld.ref m a != v.back! then throw (IO.userError s!"blob index mismatch {k}")
  IO.println s!"checked {rows.length} preset-independent ETHLIB blob identifier sets"
  return 0
