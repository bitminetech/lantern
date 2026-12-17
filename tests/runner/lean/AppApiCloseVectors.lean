import LanternReference.AppApiClose

open Lantern.Reference Lantern.Reference.AppApiClose

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected close action CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6480 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [conn, fill, size, kind, code, closing] =>
      let m : Memory := fun p => BitVec.ofNat 8 (conn >>> (8*p.toNat))
      let a : Args := ⟨0,4096,8192⟩
      if fill > 255 || [size,kind,code,closing] != [ref m a 0,ref m a 1,ref m a 2,ref m a 3] then
        throw (IO.userError s!"wrong close action at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB close action cases"
  return 0
