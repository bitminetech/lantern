import LanternReference.E1vMatch

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected Eth1 vote CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 146 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [tag, offset, mask, status, expected] =>
      let size := 72
      let j := i
      if tag != 0 || status != Status.OK ||
          offset != (if j < 2*size then j/2 else j-size) ||
          mask != (if j ≥ 2*size then 0 else if j%2 = 0 then 1 else 128) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let k := p.toNat % 256
        BitVec.ofNat 8 (37*k + 149) ^^^ BitVec.ofNat 8 (if p.toNat = 256+offset then mask else 0)
      let a : ConsensusEquality.Args :=
        ⟨.mainnet, .gloas, 0, if offset = size+1 then 0 else 256, 512⟩
      -- Reconstruct the original vote layout and execution block independently.
      let raw : Memory := fun p =>
        if p.toNat < 72 then m (BitVec.ofNat 64 ((p.toNat+40)%72))
        else m (p-16)
      let actual := E1vMatch.reference (E1vSame.value raw 0)
        (E1vMatch.getEth1Data (E1vMatch.block raw 256) (ConsensusEquality.root raw 280))
      if actual != expected || E1vMatch.ref m a != actual then
        throw (IO.userError s!"ETHLIB vote mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB Eth1 vote comparisons"
  return 0
