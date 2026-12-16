import LanternReference.NodeGossipHeld

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected root lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1136 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [preset, count, held, first, bit, status, expected] =>
      let k := i%284
      if preset != i/568 || held != i/284%2 || count > 6 || first > count || bit ≥ 256 ||
          status != Status.OK ||
          (if k < 28 then count*(count+1)/2 + first != k || bit != (count*17+first)%256
           else count != 2 || first != 1 || bit != k-28) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if preset = 0 then 576 else 328
      let m : Memory := fun p =>
        let x := p.toNat
        let r := x / stride
        let j := if x ≥ 4096 then x - 4096 else x % stride
        let delta := (bit + r*19)%256
        let key := j*71 + count*37 + bit
        let byte := if x ≥ 4136 then stride >>> (8*(j-40))
          else if x ≥ 4128 then (if held = 1 then 0 else count) >>> (8*(j-32))
          else if j ≥ 32 then 0x5a
          else if x < 4096 && r < first && j = delta/8 then key ^^^ (1 <<< (delta%8)) else key
        BitVec.ofNat 8 byte
      let a : NodeGossipHeld.Args := ⟨if preset = 0 then .mainnet else .minimal, 0, 4096, 4144, count, stride⟩
      let row := NodeGossipHeld.ref m (NodeGossipHeld.candidates a (held == 1))
      if row != expected || (row != RootLookup.missing) != (held == 0 && first < count) then
        throw (IO.userError s!"ETHLIB Store membership mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB gossip state availability vectors"
  return 0
