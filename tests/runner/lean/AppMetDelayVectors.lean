import LanternReference.AppMetDelay

open Lantern.Reference Lantern.Reference.AppMetDelay

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected message delay CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 8736 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slot, duration, now, genesis, fill, delay] =>
      let fields := #[slot,duration,now,genesis]
      let m : Memory := fun p => BitVec.ofNat 8
        (fields[p.toNat / 8]?.getD 0 >>> (8*(p.toNat%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || delay != ref m a 0 then
        throw (IO.userError s!"wrong message delay at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB message delay cases"
  return 0
