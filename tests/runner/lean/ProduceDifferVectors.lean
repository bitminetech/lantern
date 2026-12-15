import LanternReference.ProduceDiffer

open Lantern.Reference Lantern.Models EthLib.Base

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected key CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1260 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [width, seed, step, bit, side, aliasKey, status, expected] =>
      let n := if i < 486 then 20 else 32
      let index := if i < 486 then i else i-486
      let slot := index % (8*n+2)
      let fills : Array (Nat × Nat) := #[(0,0),(255,0),(91,73)]
      if status != Status.OK || width != n || (seed,step) != fills[index/(8*n+2)]! ||
          bit != slot-2 || aliasKey != (if slot == 1 then 1 else 0) ||
          side != (if slot < 2 then 0 else 1+bit%2) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let off := p.toNat%32
        let v := if off < width then seed+step*off else 0
        if side == 1+p.toNat/32 && off == bit/8 then BitVec.ofNat 8 (v ^^^ (1 <<< (bit%8)))
        else BitVec.ofNat 8 v
      for preset in [Preset.mainnet, Preset.minimal] do
        if ProduceDiffer.ref m ⟨preset, .bellatrix, 0, if aliasKey == 1 then 0 else 32, 64⟩ != expected then
          throw (IO.userError s!"ETHLIB root comparison mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB root comparisons for both presets"
  return 0
