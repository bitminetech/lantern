import LanternReference.AppWorkEntry

open Lantern.Models Lantern.Reference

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
      let stride := if tag < 3 then 24 else 8 + 8*count
      let key : Nat := if tag%3 = 0 then 0 else if tag%3 = 1 then 2^64-1 else 2^63
      let m : Memory := fun p =>
        let j := p.toNat / stride
        let v := if p.toNat ≥ 4112 then stride else if p.toNat ≥ 4104 then count
          else if p.toNat ≥ 4096 || j ≥ first then key else key ^^^ (1 <<< ((j*17)%64))
        BitVec.ofNat 8 (v >>> (8*(p.toNat%8)))
      let a : AppWorkEntry.Args := ⟨.mainnet, 0, 4096, 4120, count, stride⟩
      let actual := AppWorkEntry.ref m a
      if actual != expected then throw (IO.userError s!"ETHLIB handle mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB handle lookup vectors"
  return 0
