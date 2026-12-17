import LanternReference.NodeDropPeer

open Lantern.Reference Lantern.Reference.NodeDropPeer

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected peer removal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 612 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some (pos :: count :: seed :: after :: words) =>
      let m : Memory := fun p =>
        let q := p.toNat
        let w := if q < 8 then pos*240 else if q < 16 then count else
          seed ^^^ ((q-16)/240*32+(q-16)%240/8)
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      let a : Args := ⟨0,8,16,pos,count⟩
      if pos >= count || count > 17 || (List.range 31).map (ref m a) != after :: words then
        throw (IO.userError s!"wrong peer removal at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB peer removal cases"
  return 0
