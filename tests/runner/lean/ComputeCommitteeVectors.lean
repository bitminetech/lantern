import LanternReference.ComputeCommittee

open Lantern.Reference

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 40 do throw (IO.userError "wrong vector count")
  for line in lines do
    let some data := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    unless data.length = 888 && data.all (· < 256) do throw (IO.userError "bad byte")
    let bytes := data.toArray
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat]?.getD 0)
    for (preset, off) in [(Lantern.Models.Preset.mainnet,344), (.minimal,616)] do
      let a : ComputeCommittee.Args := ⟨preset,64,0,32,40,48,56,u64At m 64,u64At m 48,u64At m 56⟩
      let status := u64At m off
      match ComputeCommittee.reference m a with
      | .ok xs =>
        if a.outBytes < 24+8*xs.size then
          unless status = Status.BUFFER_TOO_SMALL do throw (IO.userError "capacity")
        else
          unless status = Status.OK && xs.size = u64At m (off+8) do throw (IO.userError "size")
          for i in [:xs.size] do
            unless xs[i]!.toNat = u64At m (off+16+8*i) do throw (IO.userError "wrong member")
      | .error err =>
        unless status = ComputeCommittee.errorStatus err do throw (IO.userError "committee error")
  IO.println "checked 80 ETHLIB committee and capacity cases"
