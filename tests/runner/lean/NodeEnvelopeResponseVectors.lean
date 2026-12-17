import LanternReference.NodeEnvelopeResponse

open Lantern.Reference Lantern.Reference.NodeEnvelopeResponse

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected envelope response CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 34272 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [block, envelope, fork, data, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then block else if q < 16 then envelope else if q < 24 then fork else if q < 32 then data else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || block ≥ 2^64 || envelope ≥ 2^64 || data ≥ 2^64 || fork ≥ 2^64 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong envelope status or availability at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB envelope response cases"
  return 0
