import LanternReference.E1Close

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected cursor CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 425 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [cursor, status, offset, len] =>
      let j := i - 361
      let expected := if i < 361 then i + 24 else 2 ^ (33 + j / 2) - (2 - j % 2)
      if cursor != expected || status != Status.OK then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p => BitVec.ofNat 8 (cursor >>> (8*p.toNat))
      if E1Close.ref m ⟨.mainnet, 0, 8⟩ != (offset, len) then
        throw (IO.userError s!"ETHLIB cursor mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB cursor vectors"
  return 0
