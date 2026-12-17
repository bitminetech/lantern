import LanternReference.NodeCustodyDue

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected proposer expiry CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1836 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, limit, status, expected] =>
      let limits := #[1, 2, 2^63-1, 2^63, 2^64-2, 2^64-1]
      if count > 16 || first > count || status != Status.OK || limit != limits[i%6]! ||
          i/6 != kind*153 + count*(count+1)/2 + first then throw (IO.userError s!"invalid vector {i}")
      let stride := if kind = 0 then 136 else 8
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let expiry := if row < first then (if kind = 0 then limit-1 else 0)
          else if row = first then limit else 2^64-1
        let value := if p.toNat ≥ 4096 then
            if j < 8 then limit else if j < 16 then count else stride
          else if j < 8 then expiry else 0x5a5a5a5a5a5a5a5a
        BitVec.ofNat 8 (value >>> (8*(j%8)))
      let a : NodeCustodyDue.Args := ⟨.mainnet, 0, 4096, 4120, count, stride⟩
      let actual := NodeCustodyDue.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB expiry mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB proposer expiry vectors"
  return 0
