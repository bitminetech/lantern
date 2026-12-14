import LanternReference.FindNode

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected newest node lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 568 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, bit, status, expected] =>
      let k := i%284
      if kind != i/284 || count > 6 || first > count || bit ≥ 256 || status != Status.OK ||
          (if k < 28 then count*(count+1)/2 + first != k || bit != (count*17+first)%256
           else count != 2 || first != 1 || bit != k-28) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if kind = 0 then 328 else 576
      let start := (count-1)*stride
      let delta := 2^64-stride
      let m : Memory := fun p =>
        let row := count - 1 - p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let changeBit := (bit + row*19)%256
        let key := j*71 + count*37 + bit
        let byte := if p.toNat ≥ 4144 then start >>> (8*(j-48))
          else if p.toNat ≥ 4136 then delta >>> (8*(j-40))
          else if p.toNat ≥ 4128 then count >>> (8*(j-32))
          else if j ≥ 32 then 0x5a
          else if p.toNat < 4096 && row < first && j = changeBit/8 then key ^^^ (1 <<< (changeBit%8)) else key
        BitVec.ofNat 8 byte
      let a : FindNode.Args := ⟨if kind = 0 then .minimal else .mainnet, 0, 4096, 4152, count, stride⟩
      if FindNode.pos a 0 != start || FindNode.delta a != delta then
        throw (IO.userError s!"reverse traversal mismatch at {i}")
      let actual := FindNode.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB block root mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB newest node lookup vectors"
  return 0
