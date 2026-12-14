import LanternReference.NodePeerServes

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected slot query CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2160 then throw (IO.userError "wrong vector count")
  let top := 2^64-1
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [bits, h, first, q, mainnet, minimal] =>
      let flags := #[0,1,4,5,top-1,top]
      let heads := #[0,1,top-32,top-31,top-8,top-7,top-1,top]
      let starts := #[0,1,9,top-1,top]
      let slots := #[0,first,(first+top)%(2^64),h,(h+8)%(2^64),(h+9)%(2^64),
        (h+32)%(2^64),(h+33)%(2^64),top]
      if bits != flags[i/360]! || h != heads[(i/45)%8]! || first != starts[(i/9)%5]! ||
          q != slots[i%9]! then throw (IO.userError s!"unexpected query at {i}")
      let m : Memory := fun p =>
        let n := match p.toNat / 8 with
          | 2 => bits
          | 13 => h
          | 14 => first
          | 30 => q
          | _ => 0
        BitVec.ofNat 8 (n >>> (8 * (p.toNat % 8)))
      if NodePeerServes.ref m ⟨.mainnet, 0, 240, 248⟩ != mainnet ||
          NodePeerServes.ref m ⟨.minimal, 0, 240, 248⟩ != minimal then
        throw (IO.userError s!"peer slot mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB peer slot queries on both presets"
  return 0
