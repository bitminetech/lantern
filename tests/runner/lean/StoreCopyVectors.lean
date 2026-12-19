import LanternReference.StoreCopy

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected Store resize CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 960 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let [p,b,c,n,v,cap,gap,pad,status] := fields | throw (IO.userError s!"fields {k}")
    if p != k/480 || gap != k%480%5 || pad != k%480%7 || n ≥ 2^64 || v ≥ 2^64 then
      throw (IO.userError s!"scenario {k}")
    let preset : Preset := if p == 0 then .mainnet else .minimal
    let result := StoreSize.checkedSize preset (UInt64.ofNat n) (UInt64.ofNat v)
    let expected : Nat := match result with
      | .ok bytes => if b ≤ n ∧ c ≤ v ∧ bytes.toNat ≤ cap then 0 else 1
      | .error _ => 1
    if status != expected then throw (IO.userError s!"incorrect result {k}")
  IO.println s!"checked {rows.length} Store resize cases with ETHLIB arithmetic"
  return 0
