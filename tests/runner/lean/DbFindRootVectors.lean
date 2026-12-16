import LanternReference.DbFindRoot

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected Db root CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1536 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 13 || v[10]! > 32 || v[4]! != 64 + 112 * v[10]! ||
        v.size != 5 + v[4]! / 8 ||
        v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    let m : Memory := fun p => BitVec.ofNat 8 (v[p.toNat / 8]! >>> (8 * (p.toNat%8)))
    let a : DbFindRoot.Args := ⟨.mainnet,32,0,8192,v[10]!,v[4]!,64,v[10]!,v[9]!⟩
    if DbFindRoot.ref m a != v.back! then throw (IO.userError s!"Db root slot mismatch {k}")
  IO.println s!"checked {rows.length} preset-independent ETHLIB little-endian Db root-to-slot vectors"
  return 0
