import LanternReference.NodePayloadParent

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected node-payload-parent CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 5 || v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    for stage in [NodePayloadParent.Variant.absent,.mainnet,.minimal] do
      let rel := NodePayloadParent.offset stage + 0x200 + 8 * (v[0]! % 225)
      let a : NodePayloadParent.Args := ⟨stage,0,0x400000,0x300000,rel⟩
      let m : Memory := fun p =>
        let q := p.toNat
        let i := q - (rel+0x1f0)
        if q ≥ rel+0x1f0 then BitVec.ofNat 8 (v[1+i/8]! >>> (8*(i%8)))
        else if q ≥ rel+0x1a0 then BitVec.ofNat 8 (v[0]! >>> (8*(q-(rel+0x1a0))))
        else BitVec.ofNat 8 (rel >>> (8*(q-NodePayloadParent.offset stage)))
      if u64At m (NodePayloadParent.offset stage) != rel then throw (IO.userError "offset")
      let z := NodePayloadParent.ref m a
      if stage == .absent then
        if z.isSome then throw (IO.userError "unexpected answer")
      else
        let some (n,hash) := z | throw (IO.userError "missing answer")
        if n.toNat != v[0]! then throw (IO.userError s!"number mismatch {k}")
        for i in [:32] do
          if hash[i]!.toNat != (v[1+i/8]! >>> (8*(i%8))) % 256 then
            throw (IO.userError s!"hash mismatch {k}")
  IO.println s!"checked {rows.length} node-payload-parent vectors for both presets"
  return 0
