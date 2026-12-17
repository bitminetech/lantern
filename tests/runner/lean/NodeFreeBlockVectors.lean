import LanternReference.NodeFreeBlock

open Lantern.Reference Lantern.Reference.NodeFreeBlock

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected block release CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3240 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [ident, status, state, fill, released, x, y, z] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 72 then (255-fill)*0x0101010101010101 else
          if q < 80 then ident else if q < 88 then state else if q < 96 then status else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || ([released] ++ List.replicate 9 x ++ [y,y,z]) != (List.range 13).map (ref m a) then
        throw (IO.userError s!"wrong released ID or free block prefix at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB block release cases"
  return 0
