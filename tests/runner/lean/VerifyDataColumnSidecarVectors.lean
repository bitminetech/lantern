import LanternReference.VerifyDataColumnSidecar

open Lantern.Reference Lantern.Models Lantern.Reference.VerifyDataColumnSidecar

private def put64 (m : Memory) (a v : Nat) : Memory :=
  fun p => if a ≤ p.toNat ∧ p.toNat < a+8 then
    BitVec.ofNat 8 (v >>> (8*(p.toNat-a))) else m p

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1680 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [idx,cellsN,com,pr,sl,num,mainnet,minimal,gloas] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad vector")
    if num > 32 || cellsN > 4096 || com > 4096 || pr > 4096 then throw (IO.userError "bad length")
    let base : Memory := fun _ => 0
    let sc := put64 (put64 base 8 idx) 24 cellsN
    let g := put64 (put64 sc 40 pr) (512+208) com
    let f := put64 (put64 (put64 sc 40 com) 56 pr) 64 sl
    let source := put64 (put64 f (512+208) 2) (512+400) num
    let m := (List.range num).foldl (fun m i =>
      put64 (put64 m (512+408+16*i) (2+i)) (512+416+16*i) (3+i)) source
    for p in [Preset.mainnet,.minimal] do
      let expect := if p = .minimal then minimal else mainnet
      for (era,mem,res) in [(Era.fulu,m,expect),(.gloas,g,gloas)] do
        let a : Args := ⟨p,era,0,512,4096⟩
        if (ref mem a).toNat != res || (shape mem a).toNat != res then
          throw (IO.userError s!"ETHLIB disagreement on {row}")
  IO.println s!"checked {rows.length} sidecar vectors for both presets and forks"
  return 0
