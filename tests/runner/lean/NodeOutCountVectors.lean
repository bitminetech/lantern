import LanternReference.NodeOutCount

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected queue prefix CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 528 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [seed, count, size, status, expected] =>
      if seed != i/33 || count != i%33 || status != Status.OK then
        throw (IO.userError s!"invalid vector {i}")
      let mut bytes : Array UInt8 := #[]
      for j in [:count] do
        let width := 8 * (1 + (j+1)*seed%8)
        bytes := bytes ++ (u64Bytes width).data ++ Array.replicate (width-8) (160 + seed).toUInt8
      if bytes.size != size then throw (IO.userError s!"bad prefix extent at {i}")
      let raw := bytes ++ (u64Bytes size).data
      let m : Memory := fun p => (raw[p.toNat]?.getD 0).toBitVec
      let a : NodeOutCount.Args := ⟨.mainnet, 0, size, size+8, size⟩
      if NodeOutCount.ref m a != expected then throw (IO.userError s!"ETHLIB prefix mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB queue prefix vectors"
  return 0
