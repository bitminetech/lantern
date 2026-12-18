import LanternReference.GetDomain

open Lantern.Reference

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 640 do throw (IO.userError "wrong vector count")
  for line in lines do
    let some data := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    unless data.length = 184 && data.all (· < 256) do throw (IO.userError "bad byte")
    let bytes := data.toArray
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat]?.getD 0)
    let a : GetDomain.Args := ⟨16, 0, 8, 192, 152, 72, 1048576⟩
    let state := { GetCurrentEpoch.stateAt .mainnet m a.state with
      forkVersions := GetDomain.versions m a
      genesisValidatorsRoot := E1Hash2.rootAt m (a.state+16) }
    let .ok root := EthLib.Consensus.getDomain EthLib.Consensus.Config.mainnet state
        (GetSeed.domainTypeAt m a.kind) (some (UInt64.ofNat (u64At m a.epoch)))
      | throw (IO.userError "ETHLIB rejected domain inputs")
    for i in [:32] do
      unless root[i]!.toNat = bytes[152+i]! do throw (IO.userError "wrong digest")
  IO.println "checked 640 ETHLIB state domains"
