import LanternReference.NodeServe

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected ready stream CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1836 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, limit, status, expected] =>
      let limits := #[0, 1, 2^63-1, 2^63, 2^64-2, 2^64-1]
      if count > 16 || first > count || status != Status.OK || limit != limits[i%6]! ||
          i/6 != kind*153 + count*(count+1)/2 + first then throw (IO.userError s!"invalid vector {i}")
      let stride := 96
      let m : Memory := fun p =>
        let row := p.toNat / stride
        let j := if p.toNat ≥ 4096 then p.toNat - 4096 else p.toNat % stride
        let late := row < first && kind = 0 && limit < 2^64-1
        let state := if row < first && !late then 3 ^^^ (1 <<< ((row+limit)%64)) else 3
        let cursor := if late then limit+1 else if row > first then 0 else limit
        let value := if p.toNat ≥ 4096 then
            if j < 8 then limit else if j < 16 then count else stride
          else if j < 8 then state else if j < 16 then cursor else 0x5a5a5a5a5a5a5a5a
        BitVec.ofNat 8 (value >>> (8*(j%8)))
      let a : NodeServe.Args := ⟨.mainnet, 0, 4096, 4120, count, stride⟩
      let actual := NodeServe.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB cursor mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB ready stream vectors"
  return 0
