import LanternReference.NodePayloadRetry

open Lantern.Reference Lantern.Models Lantern.Reference.NodePayloadRetry

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected retry CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 300 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some values := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if values.length != 63 || values.any (· ≥ 2^64) then throw (IO.userError "bad words")
    let words := values.toArray
    let m : Memory := fun p =>
      let i := p.toNat
      BitVec.ofNat 8 (words[i/8]! >>> (8*(i%8)))
    for preset in [Preset.mainnet, .minimal] do
      let a : Args := ⟨preset,0,8,words[12]!,words[29]!⟩
      let mut expected := words.extract 1 32
      if let some (d,v,t) := ref m a then
        expected := (expected.set! (d/8) v).set! 16 t.toNat
      if expected != words.extract 32 63 then throw (IO.userError "wrong retry")
  IO.println s!"checked {rows.length} node-payload-retry vectors for both presets"
  return 0
