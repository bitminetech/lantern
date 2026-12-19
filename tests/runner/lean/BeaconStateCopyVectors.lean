import LanternReference.BeaconStateCopy

open Lantern.Models Lantern.Reference Lantern.Reference.StateCopySize

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected copy CSV")
  let lines ← IO.FS.lines path
  unless lines.size == 768 do throw (IO.userError "wrong number of cases")
  let forks : Array Fork := #[.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas]
  for i in [:lines.size] do
    let some data := (lines[i]!.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {i}")
    let p::f::k::base::count::rest := data | throw (IO.userError "short row")
    let preset : Preset := if p = 0 then .mainnet else .minimal
    let some fork := forks[f]? | throw (IO.userError "bad fork")
    let layout := rows preset fork
    unless p == i/384 && f == i/48%8 && k == i%48 && base == fixed preset fork &&
        count == layout.length && rest.length == 14+11*count && data.all (· < 2^64) do
      throw (IO.userError s!"bad header {i}")
    let room := rest.take 10
    let mut parts : Array Part := #[]
    let mut pos := base
    for (row,j) in layout.zipIdx do
      let recs := rest.drop (10+10*j)
      let _::_::_::_::_::_::n::s0::s1::s2::_ := recs | throw (IO.userError "short part")
      unless recs.take 6 == [row.field,row.stride,row.room,row.width,row.minimum,row.limit] do
        throw (IO.userError s!"descriptor mismatch {i} {j}")
      let sizes := [s0,s1,s2].filter (· != 0)
      unless (if row.stride = 0 then sizes.length == n && (row.width != 0 || n <= 1) else sizes.isEmpty) &&
          sizes.all (fun x => x >= 8 && x%8 == 0) do throw (IO.userError s!"bad part {i} {j}")
      let part : Part := ⟨row,pos,n,sizes,room[row.room/8]!⟩
      pos := pos + roundUp8 part.used
      parts := parts.push part
    let need := required base parts.toList
    unless (rest.drop (10+10*count)).take 2 == (if need < 2^64 then [0,need] else [4,0]) do
      throw (IO.userError s!"size mismatch {i}")
    let capacity::result::offsets := rest.drop (12+10*count) | throw (IO.userError "missing copy result")
    unless capacity >= 8 && capacity <= 8388608 &&
        result == BeaconStateCopy.status need capacity do
      throw (IO.userError s!"status mismatch {i}")
    let mut cursor := base
    for (part,offset) in parts.toList.zip offsets do
      unless offset == (if need < 2^64 then cursor else 0) do
        throw (IO.userError s!"offset mismatch {i}")
      cursor := cursor + part.space
  IO.println s!"checked {lines.size} state copy layouts, capacities and offsets"
