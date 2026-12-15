import LanternReference.NodeProposerLookahead

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected node-proposer-lookahead CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 64 || v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    for stage in [NodeProposerLookahead.Variant.earlier,.mainnetF,.mainnetG,.minimalF,.minimalG] do
      let a : NodeProposerLookahead.Args := ⟨stage,0,0x400000,0x300000⟩
      let base := NodeProposerLookahead.offset stage
      let m : Memory := fun p =>
        let i := p.toNat - base
        if p.toNat < base || i ≥ 512 then 0 else BitVec.ofNat 8 (v[i/8]! >>> (8*(i%8)))
      let z := NodeProposerLookahead.ref m a
      if stage == .earlier then
        if z.isSome then throw (IO.userError "unexpected answer")
      else
        let some ns := z | throw (IO.userError "missing answer")
        if ns.toList.map UInt64.toNat != v.toList.take (NodeProposerLookahead.count stage) then
          throw (IO.userError s!"schedule mismatch {k}")
  IO.println s!"checked {rows.length} node-proposer-lookahead vectors for both presets"
  return 0
