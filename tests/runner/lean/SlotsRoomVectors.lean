import LanternReference.SlotsRoom

open Lantern.Models Lantern.Reference Lantern.Reference.SlotsRoom

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected slots room CSV")
  let lines ← IO.FS.lines path
  unless lines.size == 512 do throw (IO.userError "wrong case count")
  let forks : Array Fork := #[.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas]
  for i in [:lines.size] do
    let some values := (lines[i]!.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {i}")
    let p::f::k::now::target::avail::extra::extent::count::cur::len::xs := values |
      throw (IO.userError "short record")
    let preset : Preset := if p = 0 then .mainnet else .minimal
    let some fork := forks[f]? | throw (IO.userError "invalid fork")
    let layout := StateCopySize.rows preset fork
    unless i/256 == p && f == i/32%8 && k == i%32 && values.all (· < 2^64) &&
        count == layout.length && xs.length == 3*count+2 && len ≤ 3 do
      throw (IO.userError s!"header {i}")
    let data := xs.take (3*count)
    let lookup := fun (field : Nat) (j : Nat) =>
      if field == 0 then extent else
      let idx := layout.findIdx fun row => row.field == field
      data[idx*3+j]!
    for (z,j) in layout.zipIdx do
      unless z.field == data[3*j]! do throw (IO.userError s!"part {i}")
    let parts := (rows preset fork).map fun row =>
      Part.mk row (lookup row.field 1) (lookup row.following 1) (lookup row.field 2)
    let sizes := [176,208,240].take len
    if f == 0 && (cur != data[16]! || len != data[17]!) then throw (IO.userError s!"nested {i}")
    let a : Args := ⟨preset,fork,0,extent,0,0,0,0,0,now,target,avail,extra,
      lookup (registry preset) 2,parts,if f == 0 then data[13]! else 0,cur,sizes⟩
    unless xs.drop (3*count) == (if enough a then [0,a.epochs] else [1,0]) do
      throw (IO.userError s!"capacity or epoch mismatch {i}")
  IO.println s!"checked {lines.size} slot capacity cases with ETHLIB epochs and preset bounds"
