import LanternReference.CommitteeCacheSize

open Lantern.Models Lantern.Reference.CommitteeCacheSize

def main (args : List String) : IO UInt32 := do
  let [name, path] := args | throw (IO.userError "usage: committee_cache_size.lean <preset> <vectors>")
  let preset ← match name with
    | "mainnet" => pure Preset.mainnet
    | "minimal" => pure Preset.minimal
    | _ => throw (IO.userError s!"unknown preset {name}")
  let data ← IO.FS.readFile path
  let rows := data.splitOn "\n" |>.filter (!·.isEmpty)
  if rows.isEmpty then throw (IO.userError "missing vectors")
  for row in rows do
    let [count, status, size] := row.splitOn "," | throw (IO.userError s!"malformed row {row}")
    let some n := count.toNat? | throw (IO.userError s!"invalid count {count}")
    let actual := match checkedSize preset n with
      | .ok v => (0, v.toNat)
      | .error _ => (4, 0)
    if (some actual.1, some actual.2) != (status.toNat?, size.toNat?) then
      throw (IO.userError s!"reference mismatch for {name}: {row}, got {actual}")
  IO.println s!"{name}: {rows.length} reference vectors passed"
  return 0
