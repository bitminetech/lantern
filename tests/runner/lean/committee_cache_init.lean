import LanternReference.CommitteeCacheInit

open Lantern.Models Lantern.Reference Lantern.Reference.CommitteeCacheInit

private def checkRow (preset : Preset) (line : String) : IO Unit := do
  let some values := (line.splitOn ",").mapM String.toNat?
    | throw (IO.userError "invalid integer in committee cache initializer vector")
  let count :: extent :: expected :: markers := values
    | throw (IO.userError "invalid committee cache initializer vector")
  unless markers.length == 4 do
    throw (IO.userError "expected four marker offsets")
  let a : Args := ⟨preset, .phase0, 0, 0, extent⟩
  let status := evaluate preset count extent
  let offsets := if status == Status.OK then ((writes a count).drop 2).map Prod.fst else [0, 0, 0, 0]
  unless status == expected && offsets == markers do
    throw (IO.userError s!"{line}: Lean reference returned {status}, {offsets}")

def main (args : List String) : IO Unit := do
  let [preset, path] := args | throw (IO.userError "expected a preset and vector file")
  let preset ← match preset with
    | "mainnet" => pure Preset.mainnet
    | "minimal" => pure Preset.minimal
    | _ => throw (IO.userError "unknown preset")
  let text ← IO.FS.readFile path
  let rows := (text.splitOn "\n").filter (!·.isEmpty)
  for row in rows do checkRow preset row
  IO.println s!"{rows.length} committee cache initializer reference vectors passed"
