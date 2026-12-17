import LanternReference.NodeDbEnvelopePut

open Lantern.Reference Lantern.Reference.NodeDbEnvelopePut

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected envelope decision CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6168 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [x0,x1,x2,x3,st,id,len,slot,y0,y1,y2,y3,fill,kind] =>
      let m : Memory := fun p =>
        let n := p.toNat
        let w := if 176 ≤ n && n < 208 then #[x0,x1,x2,x3][(n-176)/8]?.getD 0
          else if 4240 ≤ n && n < 4272 then #[y0,y1,y2,y3][(n-4240)/8]?.getD 0
          else match n/8 with
            | 28 => st
            | 27 => id
            | 29 => len
            | 8 => slot
            | _ => 0
        BitVec.ofNat 8 (w >>> (8*(n%8)))
      let a : Args := ⟨0,4096,8192⟩
      if fill > 255 || [kind,id,len,slot] != [ref m a 0,ref m a 1,ref m a 2,ref m a 3] then
        throw (IO.userError s!"wrong envelope decision at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB envelope decision cases"
  return 0
