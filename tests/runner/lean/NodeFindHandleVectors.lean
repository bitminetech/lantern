import LanternReference.NodeFreeResponses
import LanternReference.NodeFindPeer
import LanternReference.NodeFindMessage
import LanternReference.NodeFindStream
import LanternReference.AppBufFind
import LanternReference.NodeFindOpening

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected handle CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 918 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [tag, count, first, status, expected] =>
      if tag != i/153 || count > 16 || first > count || status != Status.OK ||
          count*(count+1)/2 + first != i%153 then
        throw (IO.userError s!"invalid vector {i}")
      let stride := if tag = 5 then 16 + 8*count else if tag = 0 then 240 else if tag = 1 then 96 else if tag = 2 || tag = 4 then 88 + 8*count else 24
      let key : Nat := if count%3 = 0 then 2^64-1 else if count%3 = 1 then 0 else 2^63
      let m : Memory := fun p =>
        let j := p.toNat / stride
        let v := if p.toNat ≥ 4112 then stride else if p.toNat ≥ 4104 then count
          else if p.toNat ≥ 4096 then (if tag = 5 then 128 else key)
          else if tag = 5 then
            if (j + count/2)%count < first then 0 else 1 <<< ((j*17+63)%64)
          else if tag = 4 && p.toNat % stride / 8 = 4 then
            if j < first && j%2 = 0 then 5 ^^^ (1 <<< ((j*17+63)%64)) else 5
          else if j ≥ first || (tag = 4 && j%2 = 0) then key else key ^^^ (1 <<< ((j*17)%64))
        BitVec.ofNat 8 (v >>> (8*(p.toNat%8)))
      let a : NodeFindHandle.Args := ⟨.mainnet, 0, 4096, 4120, count, stride⟩
      let actual := if tag = 5 then
        NodeFreeResponses.ref m ⟨.mainnet, 0, 4096, 4120, count, stride⟩ else if tag = 0 then NodeFindPeer.ref m a else if tag = 1 then
        NodeFindMessage.ref m a else if tag = 2 then NodeFindStream.ref m a else
        if tag = 3 then AppBufFind.ref m a else
          NodeFindOpening.ref m ⟨.mainnet, 0, 4096, 4120, count, stride⟩
      if actual != expected then throw (IO.userError s!"ETHLIB handle mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB handle lookup vectors"
  return 0
