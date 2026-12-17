import LanternReference.AppApiDue

open Lantern.Reference Lantern.Reference.AppApiDue

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected API send notification CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6144 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [inFlight, pending, length, fill, due, x, y, z] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then inFlight else if q < 16 then pending else if q < 24 then length else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || z != length || x != inFlight || [due,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong notification or remaining debt at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB API send notification cases"
  return 0
