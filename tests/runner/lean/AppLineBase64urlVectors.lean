import LanternReference.AppLineBase64url

open Lantern.Reference Lantern.Reference.AppLineBase64url

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected base64url group CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 24832 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [bits,size,fill,next] =>
      let m : Memory := fun p =>
        let n := p.toNat
        let w := if n < 8 then bits else fill
        BitVec.ofNat 8 (w >>> (8*(n%8)))
      let a : Args := ⟨0,4096,8192,bits⟩
      let bs := ([16,8,0].map fun k => UInt8.ofNat (bits >>> k)).take size
      let chars := EthLib.Base.Base64.encodeList bs
      let text := (List.range (size+1)).map fun k => Char.ofNat ((next >>> (8*k))%256)
      if fill > 255 || bits ≥ 2^24 || size == 0 || size > 3 || next != ref m a 0 || text != chars then
        throw (IO.userError s!"wrong base64url encoding at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB base64url group cases"
  return 0
