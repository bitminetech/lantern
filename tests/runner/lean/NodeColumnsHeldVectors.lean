import LanternReference.NodeColumnsHeld

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected column CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 288 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 31 || v[1]! > 131 || v.size != 31 + v[1]! * 9 ||
        v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    let m : Memory := fun p => BitVec.ofNat 8 (v[p.toNat / 8]! >>> (8 * (p.toNat%8)))
    let a : NodeColumnsHeld.Args := ⟨.mainnet,232,200,0,16384,v[1]!⟩
    if NodeColumnsHeld.ref m a != (v[v.size-2]!, v.back!) then throw (IO.userError s!"column mask mismatch {k}")
  IO.println s!"checked {rows.length} preset-independent ETHLIB column masks"
  return 0
