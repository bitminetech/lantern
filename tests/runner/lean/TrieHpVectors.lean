import LanternReference.TrieHp

open Lantern.Reference Lantern.Reference.TrieHp

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 8976 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [k,lo,hi,mode,word,len] =>
      let m : Memory := fun q =>
        let j := q.toNat
        let v := if j < 8 then k else if j < 16 then lo else if j < 24 then hi else mode
        BitVec.ofNat 8 (v >>> (8*(j%8)))
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096⟩
        let .ok bytes := ref m a | throw (IO.userError s!"unexpected error at row {i}")
        unless EthLib.Base.ByteOrder.ofBE bytes.data.toList == word && bytes.size == len do
          throw (IO.userError s!"wrong hex-prefix RLP at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "8976 trie paths match ETHLIB hex-prefix and RLP for both presets"
  return 0
