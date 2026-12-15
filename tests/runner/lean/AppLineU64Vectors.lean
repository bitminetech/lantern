import LanternReference.AppLineU64

open Lantern.Reference Lantern.Models Lantern.Reference.AppLineU64

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected line CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1500 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [used,num,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if used > 512 || num ≥ 2^64 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then num else if i < 16 then used else seed
      BitVec.ofNat 8 (word >>> (8*(i%8)))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,0,8,num,used⟩
      let read := fun p => SeenSize.ethRead m p 8
      let digits := (EthLib.Base.Json.writeNumber ⟨Int.ofNat (read 0),0⟩ "").toList
      let n := min len (512-read 8)
      if digits.length != len || n != count a || read 8+n != total a then throw (IO.userError "wrong length")
      for i in [:n] do
        if dst a+i != 16+used+i || BitVec.ofNat 8 digits[i]!.toNat != digit num i then
          throw (IO.userError "wrong digit")
  IO.println s!"checked {rows.length} app-line-u64 vectors for both presets"
  return 0
