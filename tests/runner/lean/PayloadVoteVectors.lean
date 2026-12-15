import LanternReference.PayloadVote

open Lantern.Reference Lantern.Reference.PayloadVote

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3840 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some fields =>
      if fields.length != 24 then throw (IO.userError s!"wrong record length at row {i}")
      let words := fields.toArray
      let m : Memory := fun q =>
        let j := q.toNat
        BitVec.ofNat 8 (words[j/8]?.getD 0 >>> (8*(j%8)))
      let preset := if words[6]! == 8 then Lantern.Models.Preset.minimal else .mainnet
      let a : Args := ⟨preset,0,184⟩
      unless ref m a == words[23]! do
        throw (IO.userError s!"wrong majority at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "3840 payload vote checks match the ETHLIB-backed reference for both presets"
  return 0
