import LanternReference.NodeGossipStateDone

open Lantern.Reference Lantern.Reference.NodeGossipStateDone

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected gossip release CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3125 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [id, first, n, second, k, n', k', out] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := match q / 8 with
          | 0 => id
          | 1 => first
          | 7 => n
          | 8 => second
          | 14 => k
          | _ => 0
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,8,120⟩
      if (ref m a 0,ref m a 1,ref m a 2) != (n',k',out) then
        throw (IO.userError s!"wrong gossip release at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB gossip release cases"
  return 0
