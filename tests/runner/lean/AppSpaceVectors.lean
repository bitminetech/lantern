import LanternReference.AppSpace

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected whitespace CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1088 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [start, n, pos, byte, expected] =>
      if start != (if i < 1024 then i/256 else i%8) || byte != i%256 ||
          pos != start + (if i < 1024 then byte%17 else i-1024) ||
          n != (if i < 1024 then pos+2 else pos) then
        throw (IO.userError s!"bad range at {i}")
      let m : Memory := fun p =>
        let j := p.toNat
        let w := if j ≥ 136 then n >>> (8*(j-136)) else
          if j ≥ 128 then start >>> (8*(j-128)) else
          if j < start || j > pos then 65 else if j = pos then byte else #[9,10,13,32][j%4]!
        BitVec.ofNat 8 w
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let a : AppSpace.Args := ⟨preset, 0, 128, 144, start, n, 0, 0⟩
        if AppSpace.ref m a != expected then
          throw (IO.userError s!"ETHLIB whitespace mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB whitespace scans on both presets"
  return 0
