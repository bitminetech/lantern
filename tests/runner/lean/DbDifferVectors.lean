import LanternReference.DbDiffer

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected database comparison CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3440 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [common, size, word, mutation, status, expected] =>
      if common > size || size > 72 || word*8 >= size || mutation != i%10 || status != Status.OK then
        throw (IO.userError s!"invalid vector {i}")
      let base := (Array.range common).map fun j => (131 + j*239).toUInt8
      let state := (Array.range size).map fun j =>
        let b := base[j]?.getD 0
        if mutation == 9 then 0 else if mutation < 8 && j == word*8 + mutation then b ^^^ 255 else b
      let data := (u64Bytes common).data ++ (u64Bytes size).data ++ (u64Bytes word).data
      let m : Memory := fun p =>
        let n := p.toNat
        (if n < 24 then data[n]?.getD 0 else if n < 96 then base[n-24]?.getD 0
          else state[n-96]?.getD 0).toBitVec
      let a : DbDiffer.Args := ⟨.mainnet, 24, 96, 0, 168, common, size, word⟩
      if DbDiffer.ref m a != expected then throw (IO.userError s!"ETHLIB mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB database comparison vectors"
  return 0
