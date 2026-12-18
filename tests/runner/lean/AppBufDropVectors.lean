import LanternReference.AppBufDrop

open Lantern.Reference Lantern.Reference.AppBufDrop

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected BufferId removal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 58140 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some (pos :: count :: seed :: after :: words) =>
      let m : Memory := fun p =>
        let q := p.toNat
        let w := if q < 8 then pos*24 else if q < 16 then count else
          seed ^^^ ((q-16)/24*32+(q-16)%24/8)
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      let a : Args := ⟨0,8,16,pos,count⟩
      if pos >= count || count > 170 || (List.range 4).map (ref m a) != after :: words then
        throw (IO.userError s!"wrong BufferId removal at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB BufferId removal cases"
  return 0
