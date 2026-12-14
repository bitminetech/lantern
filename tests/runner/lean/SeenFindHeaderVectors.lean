import LanternReference.SeenFindHeader

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected header offset CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 818 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, count, first, bit, status, expected] =>
      let k := i%409
      if kind != i/409 || count > 16 || first > count || bit ≥ 256 || status != Status.OK ||
          (if k < 153 then count*(count+1)/2 + first != k || bit != (count*17+first)%256
           else count != 2 || first != 1 || bit != k-153) then
        throw (IO.userError s!"invalid vector {i}")
      let key := (Array.range 32).map fun j => (j*71 + count*37 + bit).toUInt8
      let mut bytes : Array UInt8 := #[]
      let mut ends : Array Nat := #[]
      for j in [:count] do
        let delta := (bit+j*19)%256
        let row := if j < first then key.modify (delta/8) (· ^^^ (1 <<< (delta%8)).toUInt8) else key
        let size := if kind = 0 then 8 else 8 + 8 * ((7*j+3)%16)
        bytes := bytes ++ row ++ Array.replicate 32 0x5a ++ (u64Bytes size).data ++
          Array.replicate (size-8) 0x5a
        ends := ends.push bytes.size
      let raw := bytes ++ key ++ (u64Bytes bytes.size).data
      let m : Memory := fun p => (raw[p.toNat]?.getD 0).toBitVec
      let a : SeenFindHeader.Args := ⟨.mainnet, 0, bytes.size, bytes.size+40, count, bytes.size, ends.toList⟩
      for j in [:count] do
        if SeenFindHeader.pos a j + SeenFindHeader.width m a j != SeenFindHeader.pos a (j+1) then
          throw (IO.userError s!"size mismatch at {i}")
      let actual := SeenFindHeader.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB block root mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB header offset vectors"
  return 0
