import LanternReference.NodeTypeOfKind

open Lantern.Reference Lantern.Reference.NodeTypeOfKind

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected descriptor selection CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 8704 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [bits,size,fill,next] =>
      let m : Memory := fun p =>
        let n := p.toNat
        let w := if n < 8 then bits else size ^^^ ((n-4096)/8 * 257)
        BitVec.ofNat 8 (w >>> (8*(n%8)))
      let a : Args := ⟨0,4096,8192,bits⟩
      if fill > 255 || bits ≥ 34 || size ≥ 2^64 || next != ref m a 0 then
        throw (IO.userError s!"wrong descriptor selection at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB descriptor selection cases"
  return 0
