import LanternReference.NodeArchiveQueue

open Lantern.Reference Lantern.Reference.NodeArchiveQueue

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected archive action CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 4608 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some (slot :: id :: seg :: off :: r0 :: r1 :: r2 :: r3 :: fill :: rest) =>
      let m : Memory := fun p =>
        let q := p.toNat
        let w := #[slot,id,seg,off,r0,r1,r2,r3][q/8]?.getD fill
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || rest != (List.range 13).map (ref m a) then
        throw (IO.userError s!"wrong action payload at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB archive action cases"
  return 0
