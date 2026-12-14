import LanternReference.DbWord

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected database word CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [seed, count, size, status, expected] =>
      let counts : Array Nat := #[0,1,2,3,4,5,6,7,8,9,128,2^63-1,2^63,2^63+1,2^64-8,2^64-1]
      if seed != i/16 || count != counts[i%16]! || size != DbWord.width count || status != Status.OK then
        throw (IO.userError s!"invalid vector {i}")
      let bytes := (Array.range size).map fun j => (seed*131 + j*239).toUInt8
      let raw := (u64Bytes count).data ++ bytes
      let m : Memory := fun p => (raw[p.toNat]?.getD 0).toBitVec
      let a : DbWord.Args := ⟨.mainnet, 8, 0, 16, count⟩
      if DbWord.ref m a != expected then throw (IO.userError s!"ETHLIB word mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB database word vectors"
  return 0
