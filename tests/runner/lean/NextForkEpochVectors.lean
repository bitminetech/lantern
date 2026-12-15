import LanternReference.NextForkEpoch

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected fork epoch CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 17 || v.size != 17 + min 32 v[1]! || v.any (· ≥ 2^64) then
      throw (IO.userError s!"invalid input {k}")
    let load (q : Nat) :=
      if q = 0 then v[0]! else if q = 8+400 then v[1]!
      else if q ≥ 8+408 && q < 8+408+16*min 32 v[1]! && (q-416)%16 = 0 then
        v[9+(q-416)/16]!
      else if q ≥ 24 && q ≤ 120 && (q-8)%16 = 0 then v[1+(q-8)/16]!
      else 0
    let m : Memory := fun p => BitVec.ofNat 8 (load (p.toNat / 8 * 8) >>> (8 * (p.toNat%8)))
    for preset in [Preset.mainnet, .minimal] do
      for fork in [Fork.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas] do
        let a : NextForkEpoch.Args := ⟨preset,fork,0,8,2048⟩
        let result := NextForkEpoch.ref m a
        if result != v[v.size-8+fork.number]! then
          throw (IO.userError s!"epoch mismatch {k}, fork {fork.number}")
  IO.println s!"checked {rows.length} epoch vectors for all eight forks and both presets"
  return 0
