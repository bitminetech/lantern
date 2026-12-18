import LanternReference.ShuffledIndex

open Lantern.Reference

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 128 do throw (IO.userError "wrong vector count")
  for line in lines do
    let some data := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    unless data.length = 80 && data.all (· < 256) do throw (IO.userError "bad byte")
    let bytes := data.toArray
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat]?.getD 0)
    for (preset, off) in [(Lantern.Models.Preset.mainnet,48), (.minimal,64)] do
      let a : ShuffledIndex.Args := ⟨preset, 0, 8, 16, 80, 88, 8⟩
      let expected ← match ShuffledIndex.reference m a with
        | .ok j => pure (0, j.toNat)
        | .error (.indexOutOfRange ..) | .error (.countTooLarge ..) => pure (5, 0)
        | .error _ => throw (IO.userError "unexpected shuffle error")
      unless expected == (u64At m off, u64At m (off+8)) do
        throw (IO.userError "ETHLIB shuffle mismatch")
  IO.println "checked 256 ETHLIB shuffled indices"
