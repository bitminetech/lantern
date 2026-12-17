import LanternReference.NodeVotes

open Lantern.Reference Lantern.Reference.NodeVotes

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vote scheduling CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 23232 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slashings, attestations, fill, x, y] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then slashings else if 32 ≤ q && q < 40 then attestations else 109
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || slashings ≥ 2^64 || attestations ≥ 2^64 || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong attestation or slashing budget at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB vote scheduling cases"
  return 0
