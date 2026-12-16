import LanternReference.NodeDbEnvelope

open Lantern.Reference Lantern.Models Lantern.Reference.NodeDbEnvelope

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected slot CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2048 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [first,stop,slot,word,expected] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad vector")
    if first > stop || stop-first > 31 || stop ≥ 2^64 || slot ≥ 2^64 || word ≥ 2^64 then
      throw (IO.userError "invalid range or slot")
    let size := 72 + (stop-first)*104
    let m : Memory := fun p =>
      let i := p.toNat
      let v := if i < 64 then [size,first,stop,64,stop-first,size-8,1,0][i/8]!
        else if i ≥ 4096 then slot else if i/8 = (64+(slot-first)*104+96)/8 then word else 0
      BitVec.ofNat 8 (v >>> (8*(i%8)))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,0,4096,4104,size,first,stop,64,slot,word⟩
      if ref m a != expected then throw (IO.userError s!"wrong envelope id in {row}")
  IO.println s!"checked {rows.length} node-db-envelope vectors for both presets"
  return 0
