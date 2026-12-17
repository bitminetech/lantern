import LanternReference.NodeArchiveDone

open Lantern.Reference Lantern.Reference.NodeArchiveDone

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected archive completion CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 8064 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slot, first, off, len, fill, a0, a1, a2, a3, a4] =>
      let m : Memory := fun p =>
        let q := p.toNat
        let word := if q < 8 then slot else if q < 16 then first else if q < 24 then off
          else if q < 32 then len else fill
        BitVec.ofNat 8 (word >>> (8*(q%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || slot ≥ 2^64 || first ≥ 2^64 || off ≥ 2^44 || len > 2^32 ||
          [a0,a1,a2,a3,a4] != (List.range 5).map (ref m a) then
        throw (IO.userError s!"wrong archive cursor at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB archive completion cases"
  return 0
