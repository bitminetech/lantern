import LanternReference.SrHash

open Lantern.Reference

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 640 do throw (IO.userError "wrong vector count")
  for line in lines do
    let some data := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    unless data.length = 96 && data.all (· < 256) do throw (IO.userError "bad byte")
    let bytes := data.toArray
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat - 24]?.getD 0)
    let root := SrHash.digest m ⟨0, 24, 64, 96, 88⟩
    unless root.size = 32 do throw (IO.userError "invalid digest size")
    for i in [:32] do
      unless root[i]!.toNat = bytes[64+i]! do throw (IO.userError "wrong digest")
  IO.println "checked 640 ordered ETHLIB hash pairs"
