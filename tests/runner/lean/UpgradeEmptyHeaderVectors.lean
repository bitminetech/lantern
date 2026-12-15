import LanternReference.UpgradeEmptyHeader

open Lantern.Reference Lantern.Models EthLib.Base

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected header CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 256 then throw (IO.userError "wrong vector count")
  for preset in [Preset.mainnet, Preset.minimal] do
    let bytes := UpgradeEmptyHeader.ref ⟨preset, 0⟩
    for (row, i) in rows.zipIdx do
      match (row.splitOn ",").mapM String.toNat? with
      | some (fill :: status :: words) =>
        let got := words.flatMap fun v => (ByteOrder.toLE 8 v).toList
        if status != Status.OK || fill != i || words.length != 70 || got != bytes.toList then
          throw (IO.userError s!"ETHLIB empty header mismatch at {i}")
      | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB empty headers for both presets"
  return 0
