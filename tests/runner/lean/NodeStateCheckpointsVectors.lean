import LanternReference.NodeStateCheckpoints

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected node-state-checkpoints CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 15 || v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet,.minimal] do
      let a : NodeStateCheckpoints.Args := ⟨preset,0,0x400000,0x300000⟩
      let base := if preset == .mainnet then 0x290170 else 0x1b70
      let m : Memory := fun p =>
        let i := p.toNat - base
        if p.toNat < base || i ≥ 120 then 0 else BitVec.ofNat 8 (v[i/8]! >>> (8*(i%8)))
      let z := NodeStateCheckpoints.ref m a
      for (cp, i) in [z.1,z.2.1,z.2.2].zipIdx do
        if cp.epoch.toNat != v[5*i]! || (List.range 32).any (fun j =>
            cp.root[j]! != UInt8.ofNat (v[5*i+1+j/8]! >>> (8*(j%8)))) then
          throw (IO.userError s!"checkpoint {i} mismatch in row {k}")
  IO.println s!"checked {rows.length} node-state-checkpoints vectors for both presets"
  return 0
