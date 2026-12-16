import LanternReference.SeenAddBits

open Lantern.Reference Lantern.Models Lantern.Reference.SeenAddBits

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 390 || v.any (· ≥ 2^64) then throw (IO.userError s!"bad row {k}")
    let a : Args := ⟨.minimal,0,1400,1400,1432,1464,v[178]!⟩
    let m : Memory := fun p =>
      let q := p.toNat
      let z := if q < 1720 then v[q/8]! else 0
      BitVec.ofNat 8 (z >>> (8*(q%8)))
    let f : Memory := fun p =>
      let q := p.toNat
      BitVec.ofNat 8 (v[215+q/8]! >>> (8*(q%8)))
    if count m a ≥ 4 || a.size > 2048 || count f a != count m a+1 ||
        atRow f (dest m a) != ref m a then
      throw (IO.userError s!"appended record mismatch {k}")
    for j in [:256] do
      if f (addr (dest m a+64+j)) != payload m a j then
        throw (IO.userError s!"payload mismatch {k} byte {j}")
    for i in [:1400] do
      if !(32 ≤ i && i < 40) && !(dest m a ≤ i && i < dest m a+320) && f (addr i) != m (addr i) then
        throw (IO.userError s!"frame mismatch {k} byte {i}")
  IO.println s!"checked {rows.length} Seen append vectors"
  return 0
