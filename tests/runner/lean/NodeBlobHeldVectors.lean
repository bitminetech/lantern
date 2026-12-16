import LanternReference.NodeBlobHeld

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected sidecar lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1636 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, bit, status, expected] =>
      let k := i%409
      if kind != i/409 || count > 16 || first > count || bit ≥ 256 || status != Status.OK ||
          (if k < 153 then count*(count+1)/2 + first != k || bit != (count*17+first)%256
           else count != 2 || first != 1 || bit != k-153) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if kind%2 = 0 then 72 else 64
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let delta := (bit + row*19)%256
        let key := j*71 + count*37 + bit
        let state := if kind != 1 || row%3 = 1 then 2 else if row%3 = 0 then 0 else 2^64-1
        let index := if bit%4 = 0 then 2^64-1 else bit
        let candidate := if kind = 2 || (kind != 3 && row > first) then index ^^^ (1 <<< (bit%64)) else index
        let byte := if p.toNat ≥ 4144 then index >>> (8*(j-48))
          else if p.toNat ≥ 4136 then stride >>> (8*(j-40))
          else if p.toNat ≥ 4128 then count >>> (8*(j-32))
          else if 56 ≤ j && j < 64 then state >>> (8*(j-56))
          else if 32 ≤ j && j < 40 then candidate >>> (8*(j-32))
          else if j ≥ 32 then 0x5a
          else if row < first && j = delta/8 then key ^^^ (1 <<< (delta%8)) else key
        BitVec.ofNat 8 byte
      for preset in [Preset.mainnet,.minimal] do
        let a : NodeBlobHeld.Args := ⟨preset, 0, 4096, 4152, count, stride⟩
        let actual := NodeBlobHeld.ref m a
        if actual != expected then throw (IO.userError s!"ETHLIB block root mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB sidecar lookup vectors"
  return 0
