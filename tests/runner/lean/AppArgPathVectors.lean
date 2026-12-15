import LanternReference.AppArgPath

open Lantern.Reference Lantern.Models Lantern.Reference.AppArgPath

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected argument CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 576 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [used,skip,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if used ≥ 2^64 || skip > 4096 || len ≥ 2^64 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then skip else if i < 16 then len else used
      if i < 24 then BitVec.ofNat 8 (word >>> (8*(i%8)))
      else BitVec.ofNat 8 ((seed >>> (8*(i%8))) ^^^ ((i-8192)*71+(i-8192)/23))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,8192,0,16,skip,len⟩
      let read := fun p => SeenSize.ethRead m p 8
      let n := if read 8 ≤ 4096 then read 8 else 0
      let stored := if read 8 ≤ 4096 then read 8 else 4097
      if n != count a || stored != total a || read 16 != used then throw (IO.userError "wrong length")
      let start := read 0
      for i in [:n] do
        if dst a+i != 24+i || m (addr (8192+start+i)) != m (addr (src a+i)) then
          throw (IO.userError "wrong byte")
  IO.println s!"checked {rows.length} app-arg-path vectors for both presets"
  return 0
