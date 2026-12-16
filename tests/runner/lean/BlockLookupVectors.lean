import LanternReference.BlockLookup

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected root lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1584 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [layout, count, split, first, bit, status, expected] =>
      let k := i%396
      if layout != i/396 || count > 6 || split > count || first > count || bit ≥ 256 ||
          status != Status.OK ||
          (if k < 140 then
             count*(count+1)*(2*count+1)/6 + split*(count+1) + first != k ||
             bit != (count*17+first+split*31)%256
           else count != 2 || split != 1 || first != 1 || bit != k-140) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if layout < 2 then 576 else 328
      let stride₂ := if layout%2 = 0 then 48 else stride
      let m : Memory := fun p =>
        let x := p.toNat
        let r := if x < 4096 then split - 1 - x / stride else split + (x-4096) / stride₂
        let j := if x ≥ 8192 then x - 8192 else if x < 4096 then x % stride else (x-4096) % stride₂
        let delta := (bit + r*19)%256
        let key := j*71 + count*37 + bit
        let byte := if x ≥ 8248 then stride₂ >>> (8*(j-56))
          else if x ≥ 8240 then split >>> (8*(j-48))
          else if x ≥ 8232 then (2^64 - stride) >>> (8*(j-40))
          else if x ≥ 8224 then count >>> (8*(j-32))
          else if j ≥ 32 then 0x5a
          else if x < 8192 && r < first && j = delta/8 then key ^^^ (1 <<< (delta%8)) else key
        BitVec.ofNat 8 byte
      let a : BlockLookup.Args := ⟨if layout < 2 then .mainnet else .minimal,
        if split = 0 then 4096 else (split-1)*stride, 8192, 4096, 8256, count, stride, split, stride₂⟩
      if BlockLookup.ref m a != expected then throw (IO.userError s!"ETHLIB root mismatch at {i}")
      let row := BlockLookup.decode a expected
      let want := if first = count then BlockLookup.Row.absent
        else if first < split then .node (split-1-first) else .seen (first-split)
      let prior := BlockLookup.choose a (FindNode.ref m (BlockLookup.storeView a))
        (BlockLookup.fromSeen (RootLookup.ref m (BlockLookup.seenView a)))
      if row != want || prior != want then throw (IO.userError s!"Store/Seen order mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB Store and Seen block lookup vectors"
  return 0
