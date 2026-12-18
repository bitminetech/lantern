import LanternReference.AppBase64url

open Lantern.Reference Lantern.Reference.AppBase64url

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected base64url decode group CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 17408 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [bits,size,fill,next] =>
      let m : Memory := fun p =>
        let n := p.toNat
        let w := if n < 8 then bits else fill
        BitVec.ofNat 8 (w >>> (8*(n%8)))
      let a : Args := ⟨0,4096,8192,bits⟩
      if fill > 255 || bits ≥ 2^32 || size == 0 || size > 4 || next != ref m a 0 then
        throw (IO.userError s!"wrong base64url decoding at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB base64url decode group cases"
  return 0
