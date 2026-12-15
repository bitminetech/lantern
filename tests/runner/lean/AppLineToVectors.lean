import LanternReference.AppLineTo

open Lantern.Reference Lantern.Models Lantern.Reference.AppLineTo

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected line CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1026 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [room,len,fill,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if (room != 128 && room != 512) || len > 512 || fill > 255 || seed ≥ 2^64 then
      throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      if i < 16 then BitVec.ofNat 8 ((if i < 8 then room else len) >>> (8*(i%8)))
      else if i ≥ 528 then BitVec.ofNat 8 fill
      else BitVec.ofNat 8 ((seed >>> (8*(i%8))) ^^^ ((i-16)*71+(i-16)/23))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,8,0,528,len,room⟩
      let n := min (SeenSize.ethRead m 8 8) (SeenSize.ethRead m 0 8)
      let payload := (Array.range len).map fun i => m (addr (16+i))
      let taken := payload.extract 0 room
      if n != count a || taken.size != total a then throw (IO.userError "wrong truncation")
      for i in [:taken.size] do
        if dst a+i != 536+i || taken[i]! != m (addr (src a+i)) then
          throw (IO.userError "wrong byte")
  IO.println s!"checked {rows.length} app-line-to vectors for both presets"
  return 0
