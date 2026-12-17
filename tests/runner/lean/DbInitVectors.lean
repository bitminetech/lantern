import LanternReference.DbInit

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected DbInit CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1604 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slots,roots,first,extent,status,need] =>
      let a : DbInit.Args := ⟨.mainnet,0,16,24,extent,slots,roots,first⟩
      let size := match DbInit.checked a with
                  | .error _ => 0
                  | .ok value => value.toNat
      if slots >= 2^64 || roots >= 2^64 || first >= 2^64 || extent < 8 || extent > 4096 ||
          DbInit.outcome a != status || size != need then
        throw (IO.userError s!"ETHLIB size or status mismatch at {i}")
      if status == 0 && (DbInit.layout a).words != [64,slots,64+slots*104,roots] then
        throw (IO.userError s!"Db part layout mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB DbInit vectors"
  return 0
