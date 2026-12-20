import LanternReference.AttestationScore

open Lantern.Reference Lantern.Models Lantern.Reference.AttestationScore

private def dataWord (v : Array Nat) (a : Args) (x : Nat) : Nat :=
  if x = a.query then offset a a.target
  else if x = a.query + 8 then v[1]!
  else if x = 0 then a.extent
  else if x = 264 then 2224
  else if x = 272 then a.nodes
  else if x = 280 then a.valOffset
  else if x = 288 then a.validators
  else if x ≥ a.valOffset then
    v[21 + (x-a.valOffset)/8]!
  else
    let i := (x-2224) / stride a.preset
    match (x-2224) % stride a.preset with
    | 64 => v[6+5*i]!
    | 80 => v[7+5*i]!
    | 208 => v[8+5*i]!
    | 256 => v[9+5*i]!
    | 264 => v[10+5*i]!
    | _ => 0

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected attestation score CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2048 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "invalid number")
    let v := fields.toArray
    if v.size != 37 || v.any (· ≥ 2^64) || v[2]! > 3 || v[0]! ≥ v[2]! || v[1]! > 3 || v[3]! > 4 then
      throw (IO.userError s!"malformed vector {i}")
    for preset in [Preset.mainnet, .minimal] do
      let base := 2224 + stride preset * v[2]!
      let a : Args := ⟨preset, if v[1]! == 3 then .fulu else .gloas, 0, 4096, 4112,
        base + 32 * v[3]!, v[2]!, v[3]!, base, v[0]!⟩
      let m : Memory := fun p =>
        BitVec.ofNat 8 (dataWord v a (p.toNat/8*8) >>> (8*(p.toNat%8)))
      let answer := ref m a
      if answer.status != v[4]! || answer.value != (if v[4]! == 0 then some v[5]! else none) then
        throw (IO.userError s!"attestation score mismatch at {i} for {repr preset}")
  IO.println s!"checked {rows.length} cached attestation scores under both presets"
  return 0
