import LanternReference.UpgradeSize

open Lantern.Models Lantern.Reference Lantern.Reference.UpgradeSize

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected upgrade sizing CSV")
  let lines ← IO.FS.lines path
  unless lines.size == 896 do throw (IO.userError "wrong number of cases")
  let forks : Array Fork := #[.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas]
  for i in [:lines.size] do
    let some data := (lines[i]!.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {i}")
    let p::f::k::base::count::rest := data | throw (IO.userError "short row")
    let preset : Preset := if p = 0 then .mainnet else .minimal
    let some fork := forks[f]? | throw (IO.userError "bad fork")
    let layout := rows preset fork
    let old := StateCopySize.rows preset (previous fork)
    unless p == i/448 && f == i/64%7+1 && k == i%64 && base == StateCopySize.fixed preset fork &&
        count == layout.length && rest.length == 14+3*old.length && data.all (· < 2^64) do
      throw (IO.userError s!"bad header {i}")
    let room := rest.take 10
    unless rest[10]! == StateCopySize.fixed preset (previous fork) && rest[11]! == old.length do
      throw (IO.userError s!"bad source {i}")
    let mut fields : List (Nat × Nat) := []
    for (row,j) in old.zipIdx do
      let field::stride::n::_ := rest.drop (12+3*j) | throw (IO.userError "short part")
      unless field == row.field && stride == max row.stride (if row.stride = 0 then row.minimum else 0) &&
          n <= 17 do throw (IO.userError s!"input mismatch {i} {j}")
      fields := (field,n)::fields
    let parts := layout.map fun row =>
      Part.mk row ((fields.lookup row.field).getD 0) room[row.room/8]!
    let n := (fields.lookup (validators preset)).getD 0
    let record := fun j =>
      let c := (k+j)%6
      let activation := if c = 0 || c = 4 then 2^64-1 else 0
      let credential := if f = 7 then (if c = 0 || c = 3 then 176 else 2)
                        else if c = 1 || c = 2 || c = 4 then 2 else 1
      Record.mk activation (BitVec.ofNat 8 credential) (if c = 2 then 32000000000 else 32000000001)
    let a : Args := ⟨preset,fork,0,0,0,0,0,parts,0,0,if f = 5 || f = 7 then n else 0,record⟩
    let m : Memory := fun x =>
      let b := x.toNat
      if b ≥ 8192 then BitVec.ofNat 8 ((record ((b-8192)/8)).balance >>> (8*(b%8)))
      else
        let recd := record (b/a.stride)
        let off := b%a.stride
        if off = 48 then recd.credential
        else if 104 ≤ off && off < 112 then BitVec.ofNat 8 (recd.activation >>> (8*(off-104)))
        else 0
    let need := ref m { a with balances := 8192 }
    unless a.need == need && rest.drop (12+3*old.length) == (if need < 2^64 then [0,need] else [4,0]) do
      throw (IO.userError s!"size mismatch {i}")
  IO.println s!"checked {lines.size} fork upgrade sizing cases with ETHLIB queue counts"
