import LanternReference.NodeEnvelopeImport

open Lantern.Reference Lantern.Reference.NodeEnvelopeImport

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected envelope import CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 5184 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [status, state, envelope, old, marker, payload, importing, id, data] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let w := match q / 8 with
          | 0 => status
          | 1 => state
          | 6 => old
          | 18 => envelope
          | 19 => marker
          | _ => 0
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      let a : Args := ⟨0,8,160⟩
      if (List.range 4).map (ref m a) != [payload,importing,id,data] then
        throw (IO.userError s!"wrong envelope import at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB envelope import cases"
  return 0
