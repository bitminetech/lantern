import LanternReference.NodeNewBlock

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected block reservation CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1176 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [rowsOff, count, stop, first, next] =>
      if rowsOff < 88 || rowsOff%8 != 0 || count ≥ 48 || first > count ||
         stop < rowsOff+248*next || stop > 12672 then
        throw (IO.userError s!"invalid case at {i}")
      let m : Memory := fun p =>
        let q := p.toNat
        let j := (q-rowsOff)/248
        let w := if q/8 == 8 then rowsOff else if q/8 == 9 then count else if q/8 == 10 then stop
          else if (q-rowsOff)%248/8 != 11 then 0x6d6d6d6d6d6d6d6d
          else if j == first || (first < j && j%2 == 0) then 9
          else if j%3 == 0 then 2^64-1 else if j%3 == 1 then 0 else j+10
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let (selected, size) := NodeNewBlock.ref m ⟨preset, 0, 16384, stop, rowsOff, count, stop⟩
        if selected != first || size != next then
          throw (IO.userError s!"wrong reservation at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB block reservations on both presets"
  return 0
