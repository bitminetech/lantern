import LanternReference.ProduceHealth

open Lantern.Reference Lantern.Reference.ProduceHealth

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected builder health CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 32768 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slot, head, epoch, finalized, skips, fill, x] =>
      let fields := [slot, head, epoch, finalized, skips]
      let m : Memory := fun p =>
        let q := p.toNat
        let word := fields[q/8]?.getD fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || fields.any (· ≥ 2^64) || x != ref m a 0 then
        throw (IO.userError s!"wrong builder flag at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB builder health cases"
  return 0
