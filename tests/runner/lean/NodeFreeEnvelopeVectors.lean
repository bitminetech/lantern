import LanternReference.NodeFreeEnvelope

open Lantern.Reference Lantern.Reference.NodeFreeEnvelope

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected envelope release CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3240 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [ident, status, length, fill, released, x, y, z] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then ident else if q < 16 then status else if q < 24 then length else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || [released,x,y,z] != (List.range 4).map (ref m a) then
        throw (IO.userError s!"wrong released ID or cleared state at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB envelope release cases"
  return 0
