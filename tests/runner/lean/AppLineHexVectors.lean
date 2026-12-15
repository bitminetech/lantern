import LanternReference.AppLineHex

open Lantern.Reference Lantern.Models Lantern.Reference.AppLineHex

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected line CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 640 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [used,skip,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if used > 512 || skip > 7 || len > 1025 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then skip else if i < 16 then len else used
      if i < 24 then BitVec.ofNat 8 (word >>> (8*(i%8)))
      else BitVec.ofNat 8 ((seed >>> (8*(i%8))) ^^^ ((i-2048)*71+(i-2048)/23))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,2048,0,16,skip,len,used⟩
      let read := fun p => SeenSize.ethRead m p 8
      let n := min (read 8) (512-read 16)
      if n != count a || read 16+n != total a then throw (IO.userError "wrong length")
      let payload := (Array.range ((len+1)/2)).map fun i => byteAt m (2048+read 0+i)
      let suffix := ((EthLib.Base.hexString payload.toList).toList.drop 2).toArray.extract 0 n
      if suffix.size != count a then throw (IO.userError "wrong truncation")
      for i in [:suffix.size] do
        let b := m (addr (src a+i/2))
        if dst a+i != 24+used+i || BitVec.ofNat 8 suffix[i]!.toNat != digit b i then
          throw (IO.userError "wrong digit")
  IO.println s!"checked {rows.length} app-line-hex vectors for both presets"
  return 0
