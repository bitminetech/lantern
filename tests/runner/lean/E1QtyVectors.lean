import LanternReference.E1Qty

open Lantern.Reference Lantern.Reference.E1Qty

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 8512 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    let [text,expected] := row.splitOn "," | throw (IO.userError s!"malformed row {i}")
    let some n := text.toNat? | throw (IO.userError s!"invalid number at row {i}")
    unless n < 2^64 do throw (IO.userError s!"out of range at row {i}")
    let m : Memory := fun q => BitVec.ofNat 8 (n >>> (8*(q.toNat%8)))
    for preset in [Lantern.Models.Preset.mainnet,.minimal] do
      let a : Args := ⟨preset,0,4096⟩
      let bytes := ref m a
      unless bytes.toArray == expected.toUTF8.data && cursor (digits (value m a)) == bytes.length do
        throw (IO.userError s!"wrong quantity at row {i}")
  IO.println "8512 quantities match ETHLIB and the reported byte count for both presets"
  return 0
