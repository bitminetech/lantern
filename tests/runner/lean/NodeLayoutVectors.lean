import LanternReference.NodeLayout

open Lantern.Reference NodeLayout

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected NodeLayout CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 896 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    let some input := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError s!"malformed vector {i}")
    let v := input.toArray
    if v.size != 112 || input.any (· ≥ 2^64) then throw (IO.userError s!"bad width at {i}")
    let a : Args := ⟨0,152,160,v[20]!,fun f => UInt64.ofNat v[f.offset/8]!⟩
    match NodeSize.checkedSize a.r with
    | .ok n =>
      if n.toNat != v[19]! || n.toNat != need a || outcome a != v[21]! then
        throw (IO.userError s!"ETHLIB size or status mismatch at {i}")
    | .error _ => throw (IO.userError s!"invalid room at {i}")
    for j in [:45] do
      if offset a j != v[22+2*j]! || field a j != v[23+2*j]! then
        throw (IO.userError s!"descriptor mismatch at {i}, {j}")
    for j in [45:words a] do
      if field a j != 0 || offset a j != v[109]! + (j-45)/4*v[107]! + (j-45)%4*8 then
        throw (IO.userError s!"response mismatch at {i}, {j}")
  IO.println s!"checked {rows.length} node layouts against ETHLIB sizing and NodeLayout"
  return 0
