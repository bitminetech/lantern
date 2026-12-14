import LanternReference.AppNameIs

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected byte comparison CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1345 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, left, right, bit, status, expected] =>
      if status != Status.OK ||
          (if i < 1089 then kind != 0 || left != i/33 || right != i%33 || bit != (left*37+right)%256
           else kind != 1 || left != 32 || right != 32 || bit != i-1089) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let j := p.toNat % 64
        let key := j*71 + bit
        let byte := if p.toNat ≥ 136 then right >>> (8*(j-8))
          else if p.toNat ≥ 128 then left >>> (8*j)
          else if p.toNat ≥ 64 && kind = 1 && j = bit/8 then key ^^^ (1 <<< (bit%8)) else key
        BitVec.ofNat 8 byte
      let a : AppNameIs.Args := ⟨.mainnet, 0, 128, 64, 144, left, right⟩
      if AppNameIs.ref m a != expected then throw (IO.userError s!"ETHLIB packed string mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB packed byte string comparisons"
  return 0
