import LanternReference.RecordRoom

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected record capacity CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2640 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [seed, count, size, cap, expected] =>
      if seed != i/165 || count != (i/5)%33 || cap != [0, size-1, size, size+1, 2^64-1][i%5]! then
        throw (IO.userError s!"invalid vector {i}")
      let mut bytes : Array UInt8 := #[]
      for j in [:count] do
        let width := 8 * (1 + (j+1)*seed%8)
        bytes := bytes ++ (u64Bytes width).data ++ Array.replicate (width-8) (160 + seed).toUInt8
      if bytes.size != size then throw (IO.userError s!"bad prefix extent at {i}")
      let raw := bytes ++ (u64Bytes count).data ++ (u64Bytes cap).data
      let m : Memory := fun p => (raw[p.toNat]?.getD 0).toBitVec
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let a : RecordRoom.Args := ⟨preset, 0, size, count, cap, size⟩
        if RecordRoom.ref m a != expected then throw (IO.userError s!"ETHLIB capacity mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB record capacity vectors"
  return 0
