import LanternReference.SeenFindRoot

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected SeenRoot key lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1714 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, bit, status, expected] =>
      let k := i%857
      if kind != i/857 || count > 16 || first > count || bit ≥ 704 || status != Status.OK ||
          (if k < 153 then count*(count+1)/2 + first != k || bit != (count*17+first)%704
           else count != 2 || first != 1 || bit != k-153) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if kind = 0 then 128 else 96
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let delta := (bit + row*19)%704
        let key := j*71 + count*37 + bit
        let byte := if p.toNat ≥ 4192 then stride >>> (8*(j-96))
          else if p.toNat ≥ 4184 then count >>> (8*(j-88))
          else if j ≥ 88 then 0x5a
          else if row < first && j = delta/8 then key ^^^ (1 <<< (delta%8)) else key
        BitVec.ofNat 8 byte
      let a : SeenFindRoot.Args := ⟨.mainnet, 0, 4096, 4200, count, stride⟩
      let actual := SeenFindRoot.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB SeenRoot key mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB SeenRoot key lookup vectors"
  return 0
