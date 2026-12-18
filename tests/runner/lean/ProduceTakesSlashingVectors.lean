import LanternReference.ProduceTakesSlashing

open Lantern.Reference.ProduceTakesSlashing

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected draft SSZ vector path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (row,k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 5 || v[0]! > 8 || v[1]! > 24 || v[2]! > 24 || v[3]! > 10 ||
        v.size != 5+v[1]!+v[2]!+3*v[3]! || v.any (· ≥ 2^64) then
      throw (IO.userError s!"bad input {k}")
    let mode := v[0]!
    let xs := (v.extract 4 (4+v[1]!)).toList
    let j := 4+v[1]!+v[2]!
    let ys := (v.extract (4+v[1]!) j).toList
    let draft := (List.range v[3]!).map fun i =>
      (⟨v[j+3*i]!,v[j+3*i+1]!,v[j+3*i+2]!⟩ : Record)
    let size := match mode with
      | 1 => 0
      | 2 => 456
      | 3 => 465
      | _ => 464 + 8*(xs.length+ys.length)
    let mid := if mode = 5 then 228 else if mode = 6 then
        (if xs.length % 2 = 1 then 237 else 0xfffffffc) else 236+8*xs.length
    let a : Args := ⟨0,1024,1040,8192,size,if mode = 4 then 4 else 8,mid,
      if mode = 7 then 232 else 228,if mode = 8 then 232 else 228,xs,ys,draft⟩
    if ref a != v[v.size-1]! then throw (IO.userError s!"eligibility mismatch {k}")
  IO.println s!"checked {rows.length} draft slashing decisions"
  return 0
