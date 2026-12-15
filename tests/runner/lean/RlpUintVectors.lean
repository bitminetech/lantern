import LanternReference.RlpUint

open Lantern.Reference Lantern.Reference.RlpUint

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 4384 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [n,t,k,w] =>
      let m : Memory := fun q =>
        let j := q.toNat
        BitVec.ofNat 8 (n >>> (8*(j%8)))
      let expected := (UInt8.ofNat t :: (List.range k).map (fun j => UInt8.ofNat (w >>> (8*j)))).toArray
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096⟩
        let .ok bytes := ref m a | throw (IO.userError s!"unexpected error at row {i}")
        unless bytes.data == expected && bytes.size == k+1 &&
            cursor k == bytes.size do
          throw (IO.userError s!"wrong RLP scalar at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "4384 scalars match ETHLIB and the reported byte count for both presets"
  return 0
