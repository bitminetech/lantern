import LanternReference.FindPubkey
import LanternReference.BuilderFind

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected public key lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1074 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, bit, status, expected] =>
      let k := i%537
      if kind != i/537 || count > 16 || first > count || bit ≥ 384 || status != Status.OK ||
          (if k < 153 then count*(count+1)/2 + first != k || bit != (count*17+first)%384
           else count != 2 || first != 1 || bit != k-153) then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if kind = 0 then 128 else 96
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let delta := (bit + row*19)%384
        let key := j*71 + count*37 + bit
        let byte := if p.toNat ≥ 4152 then stride >>> (8*(j-56))
          else if p.toNat ≥ 4144 then count >>> (8*(j-48))
          else if j ≥ 48 then 0x5a
          else if row < first && j = delta/8 then key ^^^ (1 <<< (delta%8)) else key
        BitVec.ofNat 8 byte
      let a : PubkeyLookup.Args := ⟨.mainnet, 0, 4096, 4160, count, stride⟩
      let actual := if kind = 0 then FindPubkey.ref m a else BuilderFind.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB public key mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB public key lookup vectors"
  return 0
