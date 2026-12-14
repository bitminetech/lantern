import LanternReference.SeenFloors

open Lantern.Reference Lantern.Reference.SeenFloors

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected pruning CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6048 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [now,genesis,duration,epochVal,ep,sync,fin,epMin,syncMin,finMin] =>
      let mem : Memory := fun p =>
        let off := p.toNat
        let x := match off / 8 with
          | 0 => now
          | 1 => genesis
          | 7 => epochVal
          | 51 => duration
          | _ => 0
        BitVec.ofNat 8 (x >>> (8 * (off % 8)))
      for (preset,answer) in [(Lantern.Models.Preset.mainnet,(ep,sync,fin)),
          (.minimal,(epMin,syncMin,finMin))] do
        let a : Args := ⟨preset,0,416⟩
        unless (firstEpoch mem a,firstSync mem a,finalized mem a) == answer do
          throw (IO.userError s!"wrong floor at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "6048 pruning vectors match ETHLIB on both presets"
  return 0
