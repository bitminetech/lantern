import LanternReference.CheckpointBlock

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected checkpoint_block CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 13 || v[0]! > 24 || v.size != 10+3*v[0]! || v.any (· ≥ 2^64) then
      throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet, .minimal] do
      for fork in [Fork.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas] do
        let stride := Ancestor.stride preset
        let extent := 2224 + v[0]! * stride
        let status (p : Nat) := if fork == .gloas then p else 2
        let load (q : Nat) :=
          if q = 0 then v[1]! else if q = 8 then status v[2]! else if q = 16 then v[3]!
          else if q = 32 then extent else if q = 296 then 2224 else if q = 304 then v[0]!
          else if q ≥ 2256 && q < 32 + extent then
            let j := (q - 2256) / stride
            match (q - 2256) % stride with
            | 64 => v[4+3*j]!
            | 80 => v[5+3*j]!
            | 256 => v[6+3*j]!
            | _ => 0
          else 0
        let m : Memory := fun p => BitVec.ofNat 8 (load (p.toNat / 8 * 8) >>> (8 * (p.toNat%8)))
        let a : Ancestor.Args := ⟨preset,fork,32,0,16,32768,extent,v[0]!⟩
        let z := v.size - (if preset == .mainnet then 6 else 3)
        let answer := CheckpointBlock.ref m a
        if CheckpointBlock.expected m a != v[z]! then throw (IO.userError s!"status {k}")
        if let .ok (some (i,p)) := answer then
          if i != v[z+1]! || p != status v[z+2]! then
            throw (IO.userError s!"checkpoint_block mismatch {k}, fork {fork.number}")
  IO.println s!"checked {rows.length} checkpoint_block vectors for all eight forks and both presets"
  return 0
