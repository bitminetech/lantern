import LanternReference.AppDotted

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected IPv4 CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2048 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some (status :: expected :: n :: bytes) =>
      if n > 15 || bytes.length != n || bytes.any (· > 255) then
        throw (IO.userError s!"invalid vector {i}")
      let input := bytes.toArray
      let m : Memory := fun p => BitVec.ofNat 8 (if p.toNat = 128 then n else input[p.toNat]?.getD 0)
      let a : AppIpv4.Args := ⟨.mainnet, 0, 128, 136, n⟩
      let want := if status = Status.OK then some expected else none
      if (status != Status.OK && status != AppIpv4.invalid) ||
          AppIpv4.ref m a != want || AppDotted.ref m a != want then
        throw (IO.userError s!"ETHLIB IPv4 mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB IPv4 conversions for both parsers"
  return 0
