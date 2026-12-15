import LanternReference.CommitteeFind

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected committee cache key lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1972 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, bit, status, expected] =>
      let k := i%986
      if kind != i/986 || count > 16 || first > count || bit ≥ 833 || status != Status.OK ||
          (if k < 153 then count*(count+1)/2 + first != k || bit != (count*17+first)%833
           else count != 2 || first != 1 || bit != k-153) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if kind = 0 then 152 else 240
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let delta := (bit + row*19)%833
        let key := if j < 8 then (if j == 0 then 1 else 0) else j*71 + count*37 + bit
        let byte := if p.toNat ≥ 4216 then stride >>> (8*(j-120))
          else if 16 ≤ j && j < 24 then (if p.toNat ≥ 4096 then count >>> (8*(j-16)) else 0)
          else if j ≥ 120 then 0x5a
          else if p.toNat < 4096 && row < first then
            if delta == 832 then (if j == 0 then 0 else key)
            else if j = (if delta < 64 then 8 else 16) + delta/8 then key ^^^ (1 <<< (delta%8))
            else key
          else key
        BitVec.ofNat 8 byte
      let a : CommitteeFind.Args := ⟨.mainnet, 0, 4096, 4224, count, stride⟩
      let actual := CommitteeFind.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB committee cache key mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB committee cache key lookup vectors"
  return 0
