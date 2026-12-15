import LanternReference.NodeProtocol

open Lantern.Reference Lantern.Reference.NodeProtocol

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 5293 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [k,methodId,version] =>
      let m : Memory := fun q => BitVec.ofNat 8 (k >>> (8*(q.toNat%8)))
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096⟩
        unless ref m a == (methodId,version) do
          throw (IO.userError s!"wrong node protocol at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "5293 node indices match ETHLIB protocol versions for both presets"
  return 0
