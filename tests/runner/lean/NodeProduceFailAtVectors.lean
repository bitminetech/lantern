import LanternReference.NodeProduceFailAt

open Lantern.Reference Lantern.Reference.NodeProduceFailAt

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected produce failure CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 4096 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [connection, op, member, code] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let w := match q / 8 with
          | 0 => connection
          | 1 => op
          | 83 => member
          | _ => 0
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if ref m a 0 != code then
        throw (IO.userError s!"wrong failure code at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB produce failure cases"
  return 0
