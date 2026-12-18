import LanternReference.SortByEligibility

open Lantern.Reference.SortByEligibility

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected validator sort vector path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (row,k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let n::v::xs := fields | throw (IO.userError s!"empty row {k}")
    if xs.length != v+2*n || xs.any (· ≥ 2^64) then throw (IO.userError s!"range {k}")
    let epochs := ((xs.take v).map UInt64.ofNat).toArray
    let ids := (xs.drop v).take n
    if ids.any (· ≥ v) then throw (IO.userError s!"index {k}")
    let actual := sort (fun i => epochs[i]?.getD 0) (ids.map UInt64.ofNat)
    if actual.map UInt64.toNat != xs.drop (v+n) then throw (IO.userError s!"order {k}")
  IO.println s!"checked {rows.length} validator index sorts"
  return 0
