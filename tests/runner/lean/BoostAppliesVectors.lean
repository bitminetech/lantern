import LanternReference.BoostApplies

open Lantern.Reference Lantern.Models Lantern.Reference.BoostApplies

private def dataWord (v : Array Nat) (a : Args) (x : Nat) : Nat :=
  if x = a.scores then v[0]!
  else if x = a.scores + 8 then v[1]!
  else if x = 0 then a.extent
  else if x = 264 then 2224
  else if x = 272 then a.nodes
  else if x = 280 then a.valOffset
  else if x = 288 then a.validators
  else if x ≥ a.valOffset then
    let i := (x-a.valOffset) / 32
    if (x-a.valOffset) % 32 = 16 then v[16+2*i]! else v[17+2*i]!
  else
    let i := (x-2224) / stride a.preset
    match (x-2224) % stride a.preset with
    | 64 => v[7+3*i]!
    | 72 => v[8+3*i]!
    | 168 => v[9+3*i]!
    | _ => 0

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected boost CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "invalid number")
    let v := fields.toArray
    if v.size != 24 || v.any (· ≥ 2^64) || v[2]! > 3 || v[3]! ≥ v[2]! || v[4]! > 4 then
      throw (IO.userError s!"malformed vector {i}")
    for preset in [Preset.mainnet, .minimal] do
      let base := 2224 + stride preset * v[2]!
      let a : Args := ⟨preset, 0, 2224 + stride preset * v[3]!, 4096, 4112,
        base + 32 * v[4]!, v[2]!, v[4]!, base⟩
      let m : Memory := fun p =>
        BitVec.ofNat 8 (dataWord v a (p.toNat/8*8) >>> (8*(p.toNat%8)))
      let answer := ref m a
      if answer.status != v[5]! || answer.value != (if v[5]! == 0 then some v[6]! else none) then
        throw (IO.userError s!"boost decision mismatch at {i} for {repr preset}")
  IO.println s!"checked {rows.length} cached boost decisions under both presets"
  return 0
