import LanternReference.ProcessRandaoMixesReset

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected process-randao-mixes-reset CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 3 || v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet,.minimal] do
      let pos := v[if preset == .mainnet then 1 else 2]!
      let per := (ProcessRandaoMixesReset.period preset).toNat
      let src := ProcessRandaoMixesReset.offset preset + 32 * ((pos + per - 1) % per)
      let m : Memory := fun p =>
        if 48 ≤ p.toNat ∧ p.toNat < 56 then BitVec.ofNat 8 (v[0]! >>> (8*(p.toNat-48)))
        else if src ≤ p.toNat ∧ p.toNat < src + 32 then BitVec.ofNat 8 (v[0]! + (p.toNat - src)*73) else 0
      let a : ProcessRandaoMixesReset.Args := ⟨preset,0,0x400000,0x410000,0x420000,0x300000,4096,4096⟩
      if ProcessRandaoMixesReset.index m a true != pos || ProcessRandaoMixesReset.mix m a false != src ||
          (List.range 32).any (fun i => (ProcessRandaoMixesReset.ref m a)[i]! != UInt8.ofNat (v[0]! + i*73)) then
        throw (IO.userError s!"process-randao-mixes-reset mismatch {k}")
  IO.println s!"checked {rows.length} process-randao-mixes-reset vectors for both presets"
  return 0
