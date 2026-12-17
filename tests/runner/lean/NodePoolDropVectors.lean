import LanternReference.NodePoolDrop

open Lantern.Reference Lantern.Reference.NodePoolDrop

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected pool removal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3826 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [pos, count, mask, data, after] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let w := if q < 8 then pos else if q < 16 then count else
          let j := (q-16)/96
          match (q-16)%96/8 with
          | 0 => if mask.testBit j then 2^64-1-j else 0
          | 2 => if pos = j then data else 0
          | _ => 0
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      let a : Args := ⟨0,8,16,4096,pos,count⟩
      if (ref m a 0,ref m a 1,ref m a 2) != (0,after,data) then
        throw (IO.userError s!"wrong pool removal at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB pool removal cases"
  return 0
