import LanternReference.StoreSize

open Lantern.Reference.StoreSize

private def rowMatches (preset nodes validators status value : Nat) : Bool :=
  let p : Lantern.Models.Preset := if preset = 0 then .mainnet else .minimal
  preset < 2 && nodes < 2 ^ 64 && validators < 2 ^ 64 &&
    match checkedSize p (UInt64.ofNat nodes) (UInt64.ofNat validators) with
    | .ok size => status == 0 && size.toNat == value
    | .error .overflow => status == 4 && value == 0
    | .error _ => false

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected StoreSize CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.isEmpty then throw (IO.userError "empty StoreSize CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [preset, nodes, validators, status, value] =>
      unless rowMatches preset nodes validators status value do
        throw (IO.userError s!"StoreSize differs at CSV line {i + 1}")
    | _ => throw (IO.userError s!"malformed StoreSize CSV line {i + 1}")
  IO.println s!"checked {rows.length} StoreRoom rows against the pinned EthLib arithmetic"
  return 0
