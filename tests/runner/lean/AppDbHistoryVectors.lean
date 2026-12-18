import LanternReference.AppDbHistory

open Lantern.Reference Lantern.Reference.AppDbHistory

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected database history CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 16384 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [last, first, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then last else if q < 16 then first else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || first > last || last + 2 ≥ 2^49 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong history layout at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB database history cases"
  return 0
