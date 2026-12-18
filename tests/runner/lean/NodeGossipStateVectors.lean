import LanternReference.NodeGossipState

open Lantern.Reference Lantern.Reference.NodeGossipState

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected gossip cache CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 16384 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [d, a0, e, a1, u, v, fill, x, y] =>
      let fields := [d, a0, e, a1, u, v]
      let m : Memory := fun p =>
        let q := p.toNat
        let word := fields[q/8]?.getD fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || fields.any (· ≥ 2^64) || [x,y] != (List.range 2).map (ref m a) then
        throw (IO.userError s!"wrong cache selection at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB gossip cache cases"
  return 0
