import LanternReference.AppApiNote

open Lantern.Reference Lantern.Reference.AppApiNote

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected API notification CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6480 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [event, value, fill, size, kind, code] =>
      let m : Memory := fun p =>
        if p.toNat < 8 then BitVec.ofNat 8 (event >>> (8*p.toNat))
        else BitVec.ofNat 8 (value >>> (8*(p.toNat-8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || [size, kind, code] != [ref m a 0, ref m a 1, ref m a 2] then
        throw (IO.userError s!"wrong API event at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB API notification cases"
  return 0
