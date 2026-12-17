import LanternReference.ShouldBuildOnFull

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected a CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 400 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [head,requested,full,late,missing,status,answer] =>
      let a : ShouldBuildOnFull.Args := ⟨.mainnet,0,40,UInt64.ofNat head,UInt64.ofNat requested,
        full == 1,late == 1,missing == 1⟩
      let expected ← match ShouldBuildOnFull.decision a with
        | .error (.arith .overflow) => pure (Status.INVALID_OVERFLOW,0)
        | .ok b => pure (Status.OK,b.toNat)
        | _ => throw (IO.userError s!"unexpected decision error at {i}")
      if head >= 2^64 || requested >= 2^64 || [full,late,missing].any (· > 1) ||
          expected != (status,answer) then
        throw (IO.userError s!"decision mismatch at {i}")
    | _ => throw (IO.userError s!"bad row {i}")
  IO.println s!"checked {rows.length} Gloas decisions"
  return 0
