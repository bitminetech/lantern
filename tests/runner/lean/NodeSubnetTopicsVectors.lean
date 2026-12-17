import LanternReference.NodeSubnetTopics

open Lantern.Reference Lantern.Reference.NodeSubnetTopics

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected subnet topic CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 18432 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [includeMask, excludeMask, nextDigest, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then includeMask else if q < 16 then excludeMask else if q < 24 then nextDigest else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || includeMask ≥ 2^64 || excludeMask ≥ 2^64 || nextDigest ≥ 2^64 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong topic masks at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB subnet topic cases"
  return 0
