import LanternReference.NodeDbAppend

open Lantern.Reference Lantern.Reference.NodeDbAppend

private def readWords (ws : Array Nat) : Memory := fun p =>
  BitVec.ofNat 8 ((ws[p.toNat / 8]?.getD 0) / 256 ^ (p.toNat % 8))

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected NodeDbAppend CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2048 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    let some xs := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError s!"malformed action at line {i+1}")
    if xs.length != 35 || xs.any (· ≥ 2^64) then
      throw (IO.userError s!"invalid action at line {i+1}")
    let v := xs.toArray
    let a : Args := ⟨112,0,8,16,24,32,v[0]!,v[1]!,v[2]!⟩
    if a.start < 24 || a.start % 8 != 0 || a.used % 8 != 0 || a.start+a.used+128 > a.extent then
      throw (IO.userError s!"bad reservation at line {i+1}")
    let mem := readWords ((v.extract 3 17) ++ (v.extract 0 3))
    let (count, out) := ref mem a
    if v[17]! != Status.OK || v[18]! != count || (List.range 16).map out != xs.drop 19 then
      throw (IO.userError s!"ETHLIB action mismatch at line {i+1}")
  IO.println s!"checked {rows.length} DB_APPEND vectors against the ETHLIB-decoded reference"
  return 0
