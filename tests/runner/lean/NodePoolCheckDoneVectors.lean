import LanternReference.NodePoolCheckDone

open Lantern.Reference Lantern.Reference.NodePoolCheckDone

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected pool completion CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3125 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [data, result, topic, state, stored, updated, drop] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := match q / 8 with
          | 6 => data
          | 9 => result
          | 10 => topic
          | 11 => state
          | 12 => stored
          | _ => 0
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,80,104⟩
      if (ref m a 0,ref m a 1) != (updated,drop) then
        throw (IO.userError s!"wrong pool completion at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB pool completion cases"
  return 0
