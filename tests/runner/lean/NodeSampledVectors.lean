import LanternReference.NodeSampled

open Lantern.Reference Lantern.Reference.NodeSampled

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected sampled column CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3240 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [lo, hi, index, fill, flag] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then lo else if q < 16 then hi else if q < 24 then index else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,16,4096⟩
      if fill > 255 || flag != ref m a then
        throw (IO.userError s!"wrong sampled bit at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB sampled column cases"
  return 0
