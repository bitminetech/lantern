import LanternReference.TrieKey

open Lantern.Reference Lantern.Reference.TrieKey

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 9532 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [pos,spanSize,word,length,idx] =>
      let m : Memory := fun q =>
        let j := q.toNat
        BitVec.ofNat 8 ((if j < 8 then pos else spanSize) >>> (8*(j%8)))
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096⟩
        let .ok bytes := ref m a | throw (IO.userError s!"unexpected error at row {i}")
        unless pack bytes == word && bytes.size*2 == length && index m a == idx do
          throw (IO.userError s!"wrong ordered trie key at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "9532 ordered trie keys match ETHLIB RLP for both presets"
  return 0
