import LanternReference.ValidateMergeBlock

open Lantern.Reference.ValidateMergeBlock

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected a CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 848 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    let some xs := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"bad row {i}")
    let v := xs.toArray
    if v.size != 40 || v[4]! > 1 || v[5]! > 1 || v.any (· ≥ 2^64) then
      throw (IO.userError s!"invalid columns in row {i}")
    let quad (n : Nat) : Quad := ⟨v[n]!,v[n+1]!,v[n+2]!,v[n+3]!⟩
    for (preset,expected) in [(Lantern.Models.Preset.mainnet,v[38]!),(.minimal,v[39]!)] do
      let a : Args := ⟨preset,4096,8*v[4]!,128*v[5]!,8192,4096,v[2]!,v[3]!,v[0]!,v[1]!,
        quad 6,quad 10,quad 14,quad 18,quad 22,quad 26,quad 30,quad 34⟩
      if decision a != expected then throw (IO.userError s!"decision mismatch at {i}")
  IO.println s!"checked {rows.length} merge cases for mainnet and minimal"
  return 0
