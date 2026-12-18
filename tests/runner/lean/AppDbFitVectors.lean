import LanternReference.AppDbFit

open Lantern.Reference Lantern.Reference.AppDbFit

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected database growth CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 15625 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [roots, slots, need, fill, x] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then roots else if q < 16 then slots else if q < 24 then need else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || roots ≥ 2^64 || slots ≥ 2^64 || need ≥ 2^64 || x != ref m a 0 then
        throw (IO.userError s!"wrong growth request at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB database growth cases"
  return 0
