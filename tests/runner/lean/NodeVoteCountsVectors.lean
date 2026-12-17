import LanternReference.NodeVoteCounts

open Lantern.Reference Lantern.Reference.NodeVoteCounts

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vote count CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6912 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slashings, attestations, fill, x, y] =>
      let m : Memory := fun p =>
        if p.toNat < 8 then BitVec.ofNat 8 (slashings >>> (8*p.toNat))
        else BitVec.ofNat 8 (attestations >>> (8*(p.toNat-8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || [x, y] != [ref m a 0, ref m a 1] then
        throw (IO.userError s!"wrong vote counts at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB vote count cases"
  return 0
