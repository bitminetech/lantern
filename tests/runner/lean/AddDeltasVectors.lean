import LanternReference.AddDeltas

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected delta CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1700 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [count, mode, failure, status] =>
      if count > 24 || mode ≥ 4 || failure > count+4 then
        throw (IO.userError s!"invalid case at {i}")
      let limit := 2^64-1
      let mut dst : Array UInt64 := #[]
      let mut src : Array UInt64 := #[]
      for j in [:count] do
        let x := if mode == 0 then 0 else if mode == 1 then limit-j
                 else if mode == 2 then 2^63-1 else 17*j+failure
        let y := if mode == 0 then j else if mode == 1 then j
                 else if mode == 2 then 2^63 else 31*j+7
        dst := dst.push (UInt64.ofNat (if j == failure then limit-j else x))
        src := src.push (UInt64.ofNat (if j == failure then j+1 else y))
      let zero := Array.replicate count (0 : UInt64)
      match EthLib.Consensus.sumDeltas dst src zero zero with
      | .ok sums =>
        if status != 0 || sums.size != count then throw (IO.userError s!"wrong status at {i}")
        for j in [:count] do
          if (sums.getD j 0).toNat != (dst.getD j 0).toNat + (src.getD j 0).toNat then
            throw (IO.userError s!"wrong sum at {i}, entry {j}")
      | .error _ =>
        if status != 4 || failure ≥ count then throw (IO.userError s!"unexpected overflow at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB Phase 0 sumDeltas cases"
  return 0
