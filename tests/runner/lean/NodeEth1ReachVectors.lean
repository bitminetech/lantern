import LanternReference.NodeEth1Reach

open Lantern.Reference Lantern.Reference.NodeEth1Reach

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected NodeEth1Reach CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3467 then throw (IO.userError "wrong reach vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [x, y, status, expected] =>
      if x ≥ 2 ^ 64 || y ≥ 2 ^ 64 then throw (IO.userError s!"unrepresentable input at line {i + 1}")
      match checkedReach (UInt64.ofNat x) (UInt64.ofNat y) with
      | .ok n =>
        if n.toNat != expected || status != Status.OK then
          throw (IO.userError s!"reach mismatch at line {i + 1}")
      | .error .overflow =>
        if status != Status.INVALID_OVERFLOW || expected != 0 then
          throw (IO.userError s!"overflow mismatch at line {i + 1}")
      | .error _ => throw (IO.userError s!"unexpected error at line {i + 1}")
    | _ => throw (IO.userError s!"malformed reach row {i + 1}")
  IO.println s!"checked {rows.length} reach cases with ETHLIB checked multiplication"
  return 0
