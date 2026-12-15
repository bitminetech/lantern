import LanternReference.ProcessSlashingsReset

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected process-slashings-reset CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 3 || v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet,.minimal] do
      let m : Memory := fun p =>
        if 48 ≤ p.toNat ∧ p.toNat < 56 then BitVec.ofNat 8 (v[0]! >>> (8*(p.toNat-48))) else 0
      let a : ProcessSlashingsReset.Args := ⟨preset,0,0x400000,0x410000,0x420000,0x300000,4096,4096⟩
      if ProcessSlashingsReset.ref m a != v[if preset == .mainnet then 1 else 2]! then
        throw (IO.userError s!"process-slashings-reset mismatch {k}")
  IO.println s!"checked {rows.length} process-slashings-reset vectors for both presets"
  return 0
