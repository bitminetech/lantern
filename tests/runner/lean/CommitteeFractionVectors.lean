import LanternReference.CommitteeFraction

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected committee CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1164 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [total, percent, sm, vm, ss, vs] =>
      if total ≥ 2^64 || percent ≥ 2^64 then throw (IO.userError "invalid u64")
      let m : Memory := fun p =>
        let x := if p.toNat < 8 then total else percent
        BitVec.ofNat 8 (x >>> (8*(p.toNat % 8)))
      for (preset, status, output) in [(Preset.mainnet,sm,vm),(.minimal,ss,vs)] do
        let a : CommitteeFraction.Args := ⟨preset,0,8,16⟩
        let expected := if status = Status.OK then some output else none
        if (status != Status.OK && status != Status.INVALID_OVERFLOW) ||
            CommitteeFraction.ref m a != expected then
          throw (IO.userError s!"ETHLIB committee fraction mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB committee fractions under both presets"
  return 0
