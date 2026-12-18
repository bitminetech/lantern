import LanternReference.ForkDataRoot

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
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat]?.getD 0)
    let a : ForkDataRoot.Args := ⟨0, 32, 128, 64, 1048576⟩
    let .ok root := EthLib.Consensus.computeForkDataRoot
        (ForkDataRoot.versionAt m a) (ForkDataRoot.genesisAt m a)
      | throw (IO.userError "ETHLIB rejected fork data")
    for i in [:32] do
      unless root[i]!.toNat = bytes[64+i]! do throw (IO.userError "wrong digest")
  IO.println "checked 640 ETHLIB fork data roots"
