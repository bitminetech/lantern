import LanternReference.NodeElHash

open Lantern.Reference Lantern.Models Lantern.Reference.NodeElHash

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected hash CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 300 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some values := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if values.length != 38 || values.any (· ≥ 2^64) then throw (IO.userError "bad words")
    let words := values.toArray
    let m : Memory := fun p =>
      let i := p.toNat
      BitVec.ofNat 8 (words[i/8]! >>> (8*(i%8)))
    for preset in [Preset.mainnet, .minimal] do
      let a : Args := ⟨preset,16,0,272,words[0]!,words[1]!⟩
      let expected := hashAt m a.out
      if ref m a != expected then throw (IO.userError "wrong hash")
  IO.println s!"checked {rows.length} node-el-hash vectors for both presets"
  return 0
