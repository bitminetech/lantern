import LanternReference.E1Hex

open Lantern.Reference Lantern.Reference.E1Hex

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2305 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some (n :: values) =>
      unless n ≤ 256 && values.length == 3*n && values.all (· < 256) do
        throw (IO.userError s!"invalid bytes at row {i}")
      let input := (values.take n).toArray
      let expected := values.drop n
      let m : Memory := fun q => BitVec.ofNat 8 (input[q.toNat]?.getD 0)
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,1024,0,4096,n⟩
        let actual := ((List.range n).flatMap (ref m a)).map Char.toNat
        unless actual == expected do
          throw (IO.userError s!"wrong hex at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "2305 byte strings match ETHLIB byteHexDigits for both presets"
  return 0
