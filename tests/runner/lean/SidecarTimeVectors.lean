import LanternReference.SidecarTime

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected sidecar clock CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 4264 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [s,d,g,now,gap,e,k,status,expected] =>
      let fields := #[s,d,g,now,gap,e,k]
      if k != (if i < 2132 then 32 else 8) || fields.any (· ≥ 2^64) ||
          status != Status.OK || expected > 1 then throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let n := p.toNat
        BitVec.ofNat 8 (fields[n/8]?.getD 0 >>> (8*(n%8)))
      let a : SidecarTime.Args := ⟨0,56,if k = 32 then .mainnet else .minimal⟩
      if SidecarTime.ref m a != expected then throw (IO.userError s!"ETHLIB pruning mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB sidecar pruning vectors"
  return 0
