import LanternReference.NodeServing

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected stream CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1600 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 6 || v[1]! > 5 || v[4]! < 88 || v[4]! > 216 || v[4]! % 8 != 0 ||
        v.size != 6 + v[1]! * (v[4]! / 8) ||
        v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    let m : Memory := fun p => BitVec.ofNat 8 (v[p.toNat / 8]! >>> (8 * (p.toNat%8)))
    let a : NodeServing.Args := ⟨.mainnet,40,8,0,8192,v[1]!,v[4]!⟩
    if NodeServing.ref m a != v.back! then throw (IO.userError s!"pending BufferId mismatch {k}")
  IO.println s!"checked {rows.length} preset-independent ETHLIB little-endian stream vectors"
  return 0
