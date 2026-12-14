import LanternReference.SeenFindBlock
import LanternReference.NodePowBlock

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected root lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 818 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, bit, status, expected] =>
      let k := i%409
      if kind != i/409 || count > 16 || first > count || bit ≥ 256 || status != Status.OK ||
          (if k < 153 then count*(count+1)/2 + first != k || bit != (count*17+first)%256
           else count != 2 || first != 1 || bit != k-153) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if kind = 0 then 48 else 96
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let delta := (bit + row*19)%256
        let key := j*71 + count*37 + bit
        let byte := if p.toNat ≥ 4136 then stride >>> (8*(j-40))
          else if p.toNat ≥ 4128 then count >>> (8*(j-32))
          else if j ≥ 32 then 0x5a
          else if row < first && j = delta/8 then key ^^^ (1 <<< (delta%8)) else key
        BitVec.ofNat 8 byte
      let a : RootLookup.Args := ⟨.mainnet, 0, 4096, 4144, count, stride⟩
      let actual := if kind = 0 then SeenFindBlock.ref m a else NodePowBlock.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB root mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB root lookup vectors"
  return 0
