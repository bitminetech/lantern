import LanternReference.ProduceInSlashing

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected attester slashing CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 4 || v[1]! > 24 || v[2]! > 24 || v.size != 4+v[1]!+v[2]! || v.any (· ≥ 2^64) then
      throw (IO.userError s!"invalid input {k}")
    let a : ProduceInSlashing.Args := ⟨0,8,2048,v[1]!,v[2]!⟩
    let mid := ProduceInSlashing.mid a
    let len := ProduceInSlashing.total a
    let load (q : Nat) :=
      if q = 0 then v[0]! else if q = 4 then v[0]! >>> 32 else if q = 16 then len else if q = 24 then 8
      else if q = 28 then mid else if q = 32 || q = 24+mid then 228
      else if q ≥ 260 && q < 24+mid then v[3+(q-260)/8]! >>> (8*((q-260)%8))
      else if q ≥ 252+mid && q < 24+len then v[3+v[1]!+(q-252-mid)/8]! >>> (8*((q-252-mid)%8))
      else 0
    let m : Memory := fun p => BitVec.ofNat 8 (load (p.toNat / 4 * 4) >>> (8*(p.toNat%4)))
    if ProduceInSlashing.ref m a != v[v.size-1]! then throw (IO.userError s!"membership mismatch {k}")
  IO.println s!"checked {rows.length} draft attester slashing vectors"
  return 0
