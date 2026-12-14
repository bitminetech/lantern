import LanternReference.ProduceRoom

open Lantern.Reference

def edges : Array Nat := #[0, 1, 23, 24, 25, 2^32, 2^63, 2^64-2, 2^64-1]

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected room CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 729 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [cap, off, n, status] =>
      if cap != edges[i/81]! || off != edges[(i/9)%9]! || n != edges[i%9]! then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let w := if p.toNat < 8 then cap else if p.toNat < 16 then off else n
        BitVec.ofNat 8 (w >>> (8 * (p.toNat % 8)))
      if ProduceRoom.ref m ⟨.mainnet, 0, 8⟩ != status then
        throw (IO.userError s!"ETHLIB checked addition mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB room vectors"
  return 0
