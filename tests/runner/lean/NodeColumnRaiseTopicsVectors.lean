import LanternReference.NodeColumnRaiseTopics

open Lantern.Reference Lantern.Reference.NodeColumnRaiseTopics

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected column topic CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 40000 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [low, oldLow, high, data, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then low else if q < 16 then oldLow else if q < 24 then high else if q < 32 then data else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || low ≥ 2^64 || oldLow ≥ 2^64 || data ≥ 2^64 || high ≥ 2^64 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong topic masks at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB column topic cases"
  return 0
