import LanternReference.NodeShortColumns

open Lantern.Reference Lantern.Reference.NodeShortColumns

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected short column CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 18432 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [seen, custody, short, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then seen else if q < 16 then custody else if q < 24 then short else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || seen ≥ 2^64 || custody ≥ 2^64 || short ≥ 2^64 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong coverage masks at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB short column cases"
  return 0
