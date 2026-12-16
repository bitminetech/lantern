import LanternReference.AppDigits

open Lantern.Reference Lantern.Models Lantern.Reference.AppDigits

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected decimal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1500 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [size,num,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if size == 0 || size > 128 || num ≥ 2^64 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then num else if i < 16 then size else seed
      BitVec.ofNat 8 (word >>> (8*(i%8)))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,0,8,16,num,size⟩
      let read := fun p => SeenSize.ethRead m p 8
      let digits := (EthLib.Base.Json.writeNumber ⟨Int.ofNat (read 0),0⟩ "").toList
      let n := read 8
      if digits.length != len || n != count a then throw (IO.userError "wrong length")
      let padded := List.replicate (n-len) '0' ++ digits.drop (len-n)
      for i in [:n] do
        if BitVec.ofNat 8 padded[i]!.toNat != digit a.num a.size i then
          throw (IO.userError "wrong digit")
  IO.println s!"checked {rows.length} app-digits vectors for both presets"
  return 0
