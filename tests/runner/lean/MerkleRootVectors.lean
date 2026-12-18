import LanternReference.MerkleRoot

open Lantern.Reference

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 256 do throw (IO.userError "wrong vector count")
  for line in lines do
    let some data := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    unless data.length = 2608 && data.all (· < 256) do throw (IO.userError "bad byte")
    let bytes := data.toArray
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat]?.getD 0)
    let n := u64At m 0
    unless n ≤ 40 do throw (IO.userError "bad depth")
    let a : MerkleRoot.Args := ⟨8, 1296, 0, 4096, n, u64At m 8⟩
    for i in [:40] do
      unless MerkleRoot.rootAt m (1296+32*i) == EthLib.Consensus.DepositMerkleTree.zeroNode i do
        throw (IO.userError "wrong zero root")
    let .ok digest := MerkleRoot.calculate m a | throw (IO.userError "snapshot error")
    unless digest == MerkleRoot.rootAt m 2576 do throw (IO.userError "wrong list root")
  IO.println "checked 256 ETHLIB frontier roots"
