import LanternReference.AppNumber

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected decimal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 712 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some (status :: expected :: n :: bytes) =>
      if n > 96 || bytes.length != n || bytes.any (· > 255) then
        throw (IO.userError s!"invalid vector {i}")
      let input := bytes.toArray
      let m : Memory := fun p => BitVec.ofNat 8 (if p.toNat = 128 then n else input[p.toNat]?.getD 0)
      let a : AppDecimal.Args := ⟨.mainnet, 0, 128, 136, n⟩
      let want := if status = Status.OK then some expected else none
      if (status != Status.OK && status != AppDecimal.invalid) ||
          AppDecimal.ref m a != want || AppNumber.ref m a != want then
        throw (IO.userError s!"ETHLIB decimal mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB decimal conversions for both parsers"
  return 0
