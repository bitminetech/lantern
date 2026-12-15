import LanternReference.E1AbiCheck

open Lantern.Reference Lantern.Reference.E1AbiCheck

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 4672 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    let flag :: bytes := row.splitOn "," | throw (IO.userError s!"malformed row {i}")
    let some expected := flag.toNat? | throw (IO.userError s!"invalid flag at row {i}")
    unless bytes.length = 576 do throw (IO.userError s!"invalid length at row {i}")
    let data ← bytes.toArray.mapM fun x => do
      let some n := x.toNat? | throw (IO.userError s!"invalid number at row {i}")
      unless n < 256 do throw (IO.userError s!"out of range at row {i}")
      return BitVec.ofNat 8 n
    let m : Memory := fun q => data[q.toNat]?.getD 0
    for preset in [Lantern.Models.Preset.mainnet,.minimal] do
      let a : Args := ⟨preset,0,4096⟩
      unless ref m a = expected do throw (IO.userError s!"wrong flag at row {i}")
  IO.println "4672 events match the ETHLIB field layout and canonical zero padding for both presets"
  return 0
