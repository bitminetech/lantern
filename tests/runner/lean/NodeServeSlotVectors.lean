import LanternReference.NodeServeSlot

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected window CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2016 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slot, epochs, mainnet, minimal, status] =>
      if status != 0 || slot ≥ 2^64 || epochs ≥ 2^64 then
        throw (IO.userError s!"invalid input {k}")
      let m : Memory := fun p =>
        let x := if p.toNat < 8 then slot else epochs
        BitVec.ofNat 8 (x >>> (8*(p.toNat%8)))
      for (preset, expected) in [(Preset.mainnet,mainnet),(Preset.minimal,minimal)] do
        let a : NodeServeSlot.Args := ⟨preset,0,8,16⟩
        if NodeServeSlot.ref m a != expected then
          throw (IO.userError s!"ETHLIB epoch window mismatch at {k}")
    | _ => throw (IO.userError s!"malformed vector {k}")
  IO.println s!"checked {rows.length} block serving slots for both presets"
  return 0
