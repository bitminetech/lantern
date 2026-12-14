import LanternReference.UpgradeBuilderCount

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected deposit CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 409 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [count, k, tag, fill, status, expected] =>
      if status != Status.OK || count > 16 || k > count || tag > 255 || fill > 255 ||
         (i < 256 && (count != 1 || k != 0 || tag != i || fill != 255-i)) ||
         (i ≥ 256 && (count*(count+1)/2+k != i-256 || tag != 177 || fill != 176)) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let j := p.toNat / 192
        if p.toNat ≥ 4096 then
          BitVec.ofNat 8 ((if p.toNat ≥ 4104 then count else 128) >>> (8*(p.toNat%8)))
        else if p.toNat%192 = 48 then
          BitVec.ofNat 8 (if (j+count/2)%count < k then 176 else tag)
        else BitVec.ofNat 8 fill
      if UpgradeBuilderCount.ref m ⟨.mainnet, 0, 4096, 4112, count⟩ != expected then
        throw (IO.userError s!"ETHLIB builder count mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB builder count vectors"
  return 0
