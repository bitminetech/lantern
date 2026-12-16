import LanternReference.AppLineIp4

open Lantern.Reference Lantern.Models Lantern.Reference.AppLineIp4

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected line CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 5120 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [used,num,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if used > 512 || num ≥ 2^64 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then num else if i < 16 then used else seed
      BitVec.ofNat 8 (word >>> (8*(i%8)))
    for preset in [Preset.minimal,.mainnet] do
      let ip := (List.range 4).map fun i => BitVec.ofNat 8 (num >>> (8*i))
      let a : Args := ⟨preset,0,8,ip,used⟩
      let bytes := (octets m 0).map fun b => EthLib.Base.Json.writeNumber ⟨Int.ofNat b.toNat,0⟩ ""
      let chars := (String.intercalate "." bytes).toList
      let read := SeenSize.ethRead m 8 8
      let n := min len (512-read)
      if chars.length != len || n != count a || read+n != total a then throw (IO.userError "wrong length")
      if chars.map (fun c => BitVec.ofNat 8 c.toNat) != text a || dst a != 16+used then
        throw (IO.userError "wrong IPv4 rendering")
  IO.println s!"checked {rows.length} app-line-ip4 vectors for both presets"
  return 0
