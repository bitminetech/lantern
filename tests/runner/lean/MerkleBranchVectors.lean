import LanternReference.MerkleBranch

open Lantern.Reference

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 256 do throw (IO.userError "wrong vector count")
  for line in lines do
    let some data := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    unless data.length ≥ 81 && data.all (· < 256) do throw (IO.userError "bad byte")
    let bytes := data.toArray
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat]?.getD 0)
    let n := u64At m 0
    unless n ≤ 96 && bytes.size = 81 + 32*n do throw (IO.userError "bad path length")
    let a : MerkleBranch.Args := ⟨16, 48, 0, 8, 48+32*n, 4096, n, u64At m 8⟩
    unless (MerkleBranch.valid m a).toNat = bytes[80+32*n]! do
      throw (IO.userError "wrong branch result")
  IO.println "checked 256 ETHLIB Merkle paths"
