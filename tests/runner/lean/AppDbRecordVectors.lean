import LanternReference.AppDbRecord

open Lantern.Reference Lantern.Reference.AppDbRecord

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 4400 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    let some [off,bytes,n,size,part,expected] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError s!"malformed row {i}")
    let m : Memory := fun q =>
      let x := q.toNat
      let v := if x < 8 then off else if x < 16 then bytes else
        if x < 4096+off+64 then size else if x < 4096+off+72 then part else n
      BitVec.ofNat 8 (v >>> (8*(x%8)))
    for preset in [Lantern.Models.Preset.mainnet,.minimal] do
      let a : Args := ⟨preset,0,4096,8192,off,bytes⟩
      unless ref m a = expected do throw (IO.userError s!"wrong record at row {i}")
  IO.println "4400 mapped records match the ETHLIB byte-order reference for both presets"
  return 0
