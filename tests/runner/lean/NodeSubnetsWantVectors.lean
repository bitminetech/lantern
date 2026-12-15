import LanternReference.NodeSubnetsWant

open Lantern.Reference Lantern.Models Lantern.Reference.NodeSubscriptions

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected subscriptions CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 384 then throw (IO.userError "wrong vector count")
  let a : Args := ⟨.attestation,24,0,8⟩
  for row in rows do
    let some values := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if values.length != width a.version + 3 || values.any (· ≥ 2^64) then
      throw (IO.userError "bad input")
    let words := values.toArray
    let m : Memory := fun p =>
      let i := p.toNat
      BitVec.ofNat 8 (words[i/8]! >>> (8*(i%8)))
    if NodeSubnetsWant.ref m a != words[2]! then throw (IO.userError "wrong mask")
  IO.println s!"checked {rows.length} node-subnets-want vectors"
  return 0
