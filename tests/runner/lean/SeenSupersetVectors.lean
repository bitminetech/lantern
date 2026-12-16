import LanternReference.SeenSuperset

open Lantern.Reference Lantern.Models Lantern.Reference.SeenSuperset

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 217 || v.any (· ≥ 2^64) then throw (IO.userError s!"bad row {k}")
    let a : Args := ⟨.minimal,0,1400,1400,1432,1464,1728,v[178]!⟩
    let m : Memory := fun p =>
      let q := p.toNat
      let z := if q < 1728 then v[q/8]! else 0
      BitVec.ofNat 8 (z >>> (8*(q%8)))
    if count m a > 4 || a.size > 2112 || ref m a != v[216]! then
      throw (IO.userError s!"inclusion mismatch {k}")
  IO.println s!"checked {rows.length} Seen superset vectors"
  return 0
