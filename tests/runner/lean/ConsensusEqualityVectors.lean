import LanternReference.E1vSame
import LanternReference.ProduceSameData

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected consensus equality CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 404 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [tag, offset, mask, status, expected] =>
      let size := if tag = 0 then 72 else 128
      let j := if tag = 0 then i else i - 146
      if tag != (if i < 146 then 0 else 1) || status != Status.OK ||
          offset != (if j < 2*size then j/2 else j-size) ||
          mask != (if j ≥ 2*size then 0 else if j%2 = 0 then 1 else 128) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let k := p.toNat % 256
        BitVec.ofNat 8 (37*k + 149) ^^^ BitVec.ofNat 8 (if p.toNat = 256+offset then mask else 0)
      let a : ConsensusEquality.Args :=
        ⟨.mainnet, .gloas, 0, if offset = size+1 then 0 else 256, 512⟩
      let actual := if tag = 0 then E1vSame.ref m a else ProduceSameData.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB equality mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB Eth1Data and AttestationData comparisons"
  return 0
