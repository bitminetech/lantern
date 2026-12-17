import LanternReference.NodeP2pNotices

open Lantern.Reference Lantern.Reference.NodeP2pNotices

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected notice CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 11088 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, time, previous, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then kind else if q < 16 then time else if q < 24 then previous else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || kind ≥ 2^64 || time ≥ 2^64 || previous ≥ 2^64 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong dispatch bit or wakeup at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB notice cases"
  return 0
