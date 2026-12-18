import LanternReference.SortU64

open Lantern.Reference.SortU64

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected validator sort vector path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (row,k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let n::xs := fields | throw (IO.userError s!"empty row {k}")
    if xs.length != 2*n || xs.any (· ≥ 2^64) then throw (IO.userError s!"range {k}")
    let actual := sort ((xs.take n).map UInt64.ofNat)
    if actual.map UInt64.toNat != xs.drop n then throw (IO.userError s!"order {k}")
  IO.println s!"checked {rows.length} validator index sorts"
  return 0
