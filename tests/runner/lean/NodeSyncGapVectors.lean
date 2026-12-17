import LanternReference.NodeSyncGap

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected sync gap CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3672 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, limit, status, expected] =>
      let limits := #[0, 1, 2^63-1, 2^63, 2^64-2, 2^64-1]
      if count > 16 || first > count || status != Status.OK || limit != limits[i%6]! ||
          i/6 != kind*153 + count*(count+1)/2 + first then throw (IO.userError s!"invalid vector {i}")
      let stride := 248
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let skip := row < first || (kind % 2 = 0 && limit = 0)
        let state := if skip then (if kind < 2 then 1 else 5 ^^^ (1 <<< ((row+limit)%64)))
          else if row > first || kind % 2 = 1 then 5 else 1
        let slot := if skip || kind = 1 then limit else limit-1
        let value := if p.toNat ≥ 4096 then
            if j < 8 then limit else if j < 16 then count else stride
          else if j < 8 then slot else if j ≥ 24 then state else 0x5a5a5a5a5a5a5a5a
        BitVec.ofNat 8 (value >>> (8*(j%8)))
      let a : NodeSyncGap.Args := ⟨.mainnet, 0, 4096, 4120, count, stride⟩
      let actual := NodeSyncGap.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB slot mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB sync gap vectors"
  return 0
