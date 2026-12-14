import LanternReference.DbInsert

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected Db insertion CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1280 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [roots, count, key, value, distance, expected] =>
      if count != 2^(i%8) || roots != 64+104*((i/8)%11) || distance ≥ count ||
          key ≥ 2^64 || value == 0 || value ≥ 2^64 || expected ≥ count then
        throw (IO.userError s!"invalid case at {i}")
      let m : Memory := fun p =>
        let q := p.toNat
        let w := if q/8 == 5 then roots else if q/8 == 6 then count
          else if q/8 == 512 then key else if q/8 == 516 then value
          else if roots ≤ q && q < roots+count*8 then
            let index := (q-roots)/8
            if (index+count-key%count)%count < distance then index+1 else 0
          else 0
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let (slot, stored) := DbInsert.ref m ⟨preset, 0, 4096, 4128, roots+count*8, roots, count⟩
        if slot != roots+expected*8 || stored != value then
          throw (IO.userError s!"wrong insertion at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB Db insertions on both presets"
  return 0
