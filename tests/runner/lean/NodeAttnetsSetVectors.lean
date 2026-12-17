import LanternReference.NodeAttnetsSet

open Lantern.Reference Lantern.Reference.NodeAttnetsSet

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected attnet update CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2112 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [requested, old, seq, status, final, next] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then requested else if q < 16 then old else seq
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,8,16⟩
      if ref m a != (status,final,next) then
        throw (IO.userError s!"wrong metadata transition at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB attnet update cases"
  return 0
