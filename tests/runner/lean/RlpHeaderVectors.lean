import LanternReference.RlpHeader

open Lantern.Reference Lantern.Reference.RlpHeader

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 5072 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [n,b,t,k,w] =>
      let m : Memory := fun q =>
        let j := q.toNat
        BitVec.ofNat 8 ((if j < 8 then n else b) >>> (8*(j%8)))
      let expected := (UInt8.ofNat t :: (List.range k).map (fun j => UInt8.ofNat (w >>> (8*j)))).toArray
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096⟩
        let .ok bytes := ref m a | throw (IO.userError s!"unexpected error at row {i}")
        unless bytes.data == expected && bytes.size == k+1 &&
            cursor true k == bytes.size && cursor false k == 24-bytes.size do
          throw (IO.userError s!"wrong RLP prefix at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "5072 headers match ETHLIB and both cursor conventions for both presets"
  return 0
