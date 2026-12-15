import LanternReference.SrClean

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected capacity CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 4106 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [n, fill, words, status] =>
      let j := k - 4097
      let expected := if k ≤ 4096 then k else 2^(13+j/3)+j%3-1
      if n != expected || status != 0 || fill != n%255+1 then
        throw (IO.userError s!"unexpected case {k}")
      let m : Memory := fun p => BitVec.ofNat 8 (n >>> (8*p.toNat))
      for preset in [Preset.mainnet,Preset.minimal] do
        let a : SrClean.Args := ⟨preset,0,8,16,24,n⟩
        if SrClean.ref m a != words || n > PubkeyCacheSize.validatorRegistryLimit preset then
          throw (IO.userError s!"ETHLIB cache extent mismatch at {k}")
    | _ => throw (IO.userError s!"malformed vector {k}")
  IO.println s!"checked {rows.length} state-cache cleanup vectors for both presets"
  return 0
