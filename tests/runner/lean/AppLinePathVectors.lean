import LanternReference.AppLinePath

open Lantern.Reference Lantern.Models Lantern.Reference.AppLinePath

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected line CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 160 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [used,skip,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if used > 512 || skip != 24 || len ≥ 2^64 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then used else if i < 2056 then 4120 else if i < 2064 then skip else len
      if i < 2072 then BitVec.ofNat 8 (word >>> (8*(i%8)))
      else BitVec.ofNat 8 ((seed >>> (8*(i%8))) ^^^ ((i-2048)*71+(i-2048)/23))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,2048,0,skip,len,used⟩
      let read := fun p => SeenSize.ethRead m p 8
      let n := min (min (read 2064) 4096) (512-read 0)
      if n != count a || read 0+n != total a then throw (IO.userError "wrong length")
      let payload := (Array.range (min len 4096)).map fun i => m (addr (2048+read 2056+i))
      let suffix := payload.extract 0 (512-used)
      if suffix.size != count a then throw (IO.userError "wrong truncation")
      for i in [:suffix.size] do
        if dst a+i != 8+used+i || suffix[i]! != m (addr (src a+i)) then
          throw (IO.userError "wrong byte")
  IO.println s!"checked {rows.length} app-line-path vectors for both presets"
  return 0
