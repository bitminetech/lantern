import LanternReference.ProduceBidParts

open Lantern.Reference Lantern.Reference.ProduceBidParts

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3430 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some fields =>
      if fields.length != 12 then throw (IO.userError s!"wrong record length at row {i}")
      let words := fields.toArray
      let m : Memory := fun q =>
        let j := q.toNat
        BitVec.ofNat 8 (words[j/8]?.getD 0 >>> (8*(j%8)))
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,40⟩
        let some parts := ref m a | throw (IO.userError s!"rejected offsets at row {i}")
        unless parts.words == fields.drop 5 do
          throw (IO.userError s!"wrong part offsets or lengths at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "3430 signed bid layout checks match the ETHLIB-backed reference for both presets"
  return 0
