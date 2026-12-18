import LanternReference.AppCategories

open Lantern.Reference Lantern.Reference.AppCategories

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected category mask CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 16448 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [x0,x1,x2,x3,y0,y1,y2,y3,mask,fill,next] =>
      let m : Memory := fun p =>
        let n := p.toNat
        let w := if n < 32 then #[x0,x1,x2,x3][n/8]?.getD 0
          else if 4096 ≤ n && n < 4136 then #[mask,y0,y1,y2,y3][(n-4096)/8]?.getD 0
          else fill
        BitVec.ofNat 8 (w >>> (8*(n%8)))
      let a : Args := ⟨0,4096,8192⟩
      if fill > 255 || next != ref m a 0 then
        throw (IO.userError s!"wrong category match at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB category mask cases"
  return 0
