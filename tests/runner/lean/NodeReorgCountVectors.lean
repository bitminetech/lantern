import LanternReference.NodeReorgCount

open Lantern.Reference Lantern.Reference.NodeReorgCount

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected reorg counter CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6168 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [x0,x1,x2,x3,y0,y1,y2,y3,count,fill,next] =>
      let m : Memory := fun p =>
        let n := p.toNat
        let w := if n < 32 then #[x0,x1,x2,x3][n/8]?.getD 0
          else if 4096 ≤ n && n < 4128 then #[y0,y1,y2,y3][(n-4096)/8]?.getD 0
          else if 8192 ≤ n && n < 8200 then count else fill
        BitVec.ofNat 8 (w >>> (8*(n%8)))
      let a : Args := ⟨0,4096,8192⟩
      if fill > 255 || next != ref m a 0 then
        throw (IO.userError s!"wrong reorg count at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB reorg counter cases"
  return 0
