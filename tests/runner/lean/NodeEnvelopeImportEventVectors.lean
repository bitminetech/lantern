import LanternReference.NodeEnvelopeImportEvent

open Lantern.Reference Lantern.Reference.NodeEnvelopeImportEvent

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected envelope import event CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 11520 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [topic, status, ident, data, arg] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := match q / 8 with
          | 0 => topic
          | 1 => status
          | 13 => ident
          | _ => 0
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,8,112⟩
      if (ref m a 0,ref m a 1) != (data,arg) then
        throw (IO.userError s!"wrong imported envelope event at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB envelope import event cases"
  return 0
