import LanternReference.NodeEntryServing

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected stream CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6400 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 36 || v[31]! > 5 || v[34]! < 88 || v[34]! > 216 || v[34]! % 8 != 0 ||
        v.size != 36 + v[31]! * (v[34]! / 8) ||
        v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    let m : Memory := fun p => BitVec.ofNat 8 (v[p.toNat / 8]! >>> (8 * (p.toNat%8)))
    let a : NodeEntryServing.Args := ⟨.mainnet,280,248,0,8192,v[31]!,v[34]!⟩
    if NodeEntryServing.ref m a != v.back! then throw (IO.userError s!"pending BufferId mismatch {k}")
  IO.println s!"checked {rows.length} preset-independent ETHLIB little-endian stream vectors"
  return 0
