import LanternReference.NodeAggregate

open Lantern.Reference Lantern.Reference.NodeAggregate

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 7020 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [s,n,f,g,status,p,len] =>
      let m : Memory := fun q =>
        let off := q.toNat
        let byte (value j : Nat) := BitVec.ofNat 8 (value >>> (8*j))
        if off < 8 then byte (s + ((n+7)/8)*8) off
        else if off < 16 then byte s (off-8)
        else if off < 24 then byte n (off-16)
        else if n ≥ 4 && s ≤ off && off < s+4 then byte f (off-s)
        else if f+12 ≤ n && s+f+8 ≤ off && off < s+f+12 then byte g (off-(s+f+8))
        else 0x6d
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096⟩
        let expected := if status == 0 then some (p,len) else none
        unless (status == 0 || status == failure) && ref m a == expected do
          throw (IO.userError s!"wrong aggregate at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "7020 aggregate vectors match the reference for both presets"
  return 0
