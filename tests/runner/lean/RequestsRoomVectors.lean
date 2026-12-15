import LanternReference.RequestsRoom

open Lantern.Reference Lantern.Reference.RequestsRoom

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 972 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some fields =>
      if fields.length != 15 then throw (IO.userError s!"wrong record length at row {i}")
      let words := fields.toArray
      let m : Memory := fun q =>
        let j := q.toNat
        BitVec.ofNat 8 (words[j/8]?.getD 0 >>> (8*(j%8)))
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0⟩
        unless ref m a == words[14]! do
          throw (IO.userError s!"wrong capacity status at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "972 request capacity checks match the ETHLIB-backed reference for both presets"
  return 0
