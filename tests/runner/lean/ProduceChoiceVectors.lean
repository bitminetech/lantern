import LanternReference.ProduceChoice

open Lantern.Reference Lantern.Reference.ProduceChoice

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected bid choice CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 16384 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [b0, b1, b2, b3, v0, v1, v2, v3, boost, fill, x] =>
      let fields := [b0, b1, b2, b3, v0, v1, v2, v3, boost]
      let m : Memory := fun p =>
        let q := p.toNat
        let word := fields[q/8]?.getD fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || fields.any (· ≥ 2^64) || x != ref m a 0 then
        throw (IO.userError s!"wrong builder flag at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB bid choice cases"
  return 0
