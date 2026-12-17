import LanternReference.NodeJustified

open Lantern.Reference Lantern.Reference.NodeJustified

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected justified work CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6468 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [flags, state, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then flags else if q < 16 then state else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || flags ≥ 2^64 || state ≥ 2^64 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong pending flag or work state at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB justified work cases"
  return 0
