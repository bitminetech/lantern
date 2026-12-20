import LanternReference.BlockRoom

open Lantern.Models Lantern.Reference Lantern.Reference.BlockRoom

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected block room CSV")
  let lines ← IO.FS.lines path
  unless lines.size == 512 do throw (IO.userError "wrong case count")
  let forks : Array Fork := #[.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas]
  for i in [:lines.size] do
    let some vs := (lines[i]!.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {i}")
    let p::f::k::extent::n::d::att::dep::wd::cons::builder::bid::xs := vs |
      throw (IO.userError "short record")
    let preset : Preset := if p = 0 then .mainnet else .minimal
    let some fork := forks[f]? | throw (IO.userError "invalid fork")
    let layout := StateCopySize.rows preset fork
    unless i/256 == p && f == i/32%8 && k == i%32 && vs.all (· < 2^64) &&
        n == layout.length && xs.length == 3*n+1 do throw (IO.userError s!"header {i}")
    for (row,j) in layout.zipIdx do
      unless row.field == xs[3*j]! do throw (IO.userError s!"part {i} {j}")
    let base : Args := ⟨preset,fork,0,extent,0,if f == 7 then 1152+bid else if f ≥ 5 then 584 else 288,
      0,fun _ => 0,fun _ => 0,[],[],⟨d,att,dep,wd,cons,builder⟩,512,1024,128,bid⟩
    let lookup := fun (key j : Nat) =>
      let field := base.field key
      if field == 0 then extent else xs[3*(layout.findIdx fun row => row.field == field)+j]!
    let sizes := fun key => if f == 0 then [176,208,240].take (lookup key 2) else []
    let a := { base with first := fun key => lookup key 1, count := fun key => lookup key 2,
                         prior := sizes 24, current := sizes 32 }
    unless xs[3*n]! == status a do throw (IO.userError s!"capacity mismatch {i}")
  IO.println s!"checked {lines.size} block capacity cases against ETHLIB preset bounds and state layout"
