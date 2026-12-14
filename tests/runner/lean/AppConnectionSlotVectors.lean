import LanternReference.AppApiSlot
import LanternReference.AppMetSlot

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected slot CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 648 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [tag, n, conn, gen, state, status, expected] =>
      let ix := [0,1,2,3,4,2^32-1][i/18%6]!
      let high := [0,1,2^32-1][i/6%3]!
      if tag != i/324 || n != [0,1,4][i/108%3]! || conn != high*2^32+ix ||
          gen != high+i%2 || state != [0,1,2^63][i/2%3]! || status != Status.OK then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if tag = 0 then 56 else 4200
      let m : Memory := fun p =>
        let q := p.toNat / 8
        let v := if q = 4096 then conn else if q = 4097 then n else if q = 4098 then stride
          else if q = ix*stride/8 then gen else if q = ix*stride/8 + 1 then state
          else 0x5a5a5a5a5a5a5a5a
        BitVec.ofNat 8 (v >>> (8*(p.toNat%8)))
      let a : AppConnectionSlot.Args := ⟨.mainnet, 0, 32768, 32792, n, stride⟩
      let actual := if tag = 0 then AppApiSlot.ref m a else AppMetSlot.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB slot mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB connection slot vectors"
  return 0
