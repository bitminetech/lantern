import LanternReference.RlpUint256

open Lantern.Reference Lantern.Reference.RlpUint256

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 5504 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some values =>
      unless 33 ≤ values.length && values.length ≤ 65 && values.all (· < 256) do
        throw (IO.userError s!"invalid bytes at row {i}")
      let input := (values.take 32).toArray
      let expected := ((values.drop 32).map UInt8.ofNat).toArray
      let m : Memory := fun q => BitVec.ofNat 8 (input[q.toNat]?.getD 0)
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096⟩
        let .ok bytes := ref m a | throw (IO.userError s!"unexpected error at row {i}")
        unless bytes.data == expected && cursor (digits (value m a)) == bytes.size do
          throw (IO.userError s!"wrong RLP scalar at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "5504 scalars match ETHLIB and the reported byte count for both presets"
  return 0
