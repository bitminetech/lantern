import LanternReference.NodeEnrPair

open Lantern.Reference Lantern.Models Lantern.Reference.NodeEnrPair

private def octet (v j : Nat) := BitVec.ofNat 8 (v >>> (8*j))

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected ENR pair CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1080 then throw (IO.userError "wrong vector count")
  for line in rows do
    let some [n,pos,width,variant,k,len,want] := (line.splitOn ",").mapM String.toNat? |
      throw (IO.userError "bad vector")
    if n > 128 || pos > n || width > 8 || variant ≥ 5 || len > 8 || k < 1 || k > 2 then
      throw (IO.userError "invalid vector")
    let mismatch := if variant == 2 then 0 else if variant == 3 then width/2 else width-1
    let m : Memory := fun p =>
      let q := p.toNat
      if q < 128 then 165 else if q < 136 then octet n (q-128) else if q < 3208 then
        let i := (q-136)/24
        let field := (q-136)%24
        let v := if field < 4 then 11 else if field < 8 then (if i == pos then width else 9)
          else if field < 12 then 300-len else if field < 16 then len else if field < 20 then k else 0
        octet v (field%4)
      else if 4107 ≤ q ∧ q < 4115 then
        let j := q-4107
        let x := BitVec.ofNat 8 (j*193)
        if width > 0 ∧ variant ≥ 2 ∧ j = mismatch then x ^^^ 1 else x
      else if 5000 ≤ q ∧ q < 5008 then octet width (q-5000)
      else if 5008 ≤ q ∧ q < 5016 then BitVec.ofNat 8 ((q-5008)*193)
      else 165
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,0,4096,5000,5024,300,n,width⟩
      if ref m a != want || search m a 0 n != want then
        throw (IO.userError s!"wrong ENR result {line}")
  IO.println s!"checked {rows.length} ENR pair vectors for both presets"
  return 0
