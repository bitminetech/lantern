import LanternReference.ProduceCopyBits

open Lantern.Reference Lantern.Models Lantern.Reference.ProduceCopyBits

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected bitlist CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 516 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [pos,size,x,dx,y,dy,status,out] := (row.splitOn ",").mapM String.toNat? |
      throw (IO.userError "invalid bitlist vector")
    let m : Memory := fun p =>
      let i := p.toNat
      if i < 152 then BitVec.ofNat 8 (size >>> (8*(i%8)))
      else if i < 504 then BitVec.ofNat 8 (x+(i-152)*dx)
      else if i < 512 then BitVec.ofNat 8 (pos >>> (8*(i%8)))
      else BitVec.ofNat 8 (y+(i-512)*dy)
    let mut checked := false
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,0,512,504,size,pos⟩
      if out > capacityBits preset then continue
      checked := true
      let n := SeenSize.ethRead m 136 8
      let start := SeenSize.ethRead m 504 8
      if size > limit preset || status != 0 || start+n != out || span a != (out+7)/8 then
        throw (IO.userError "bad cursor or size")
      let source := EthLib.Serialization.Ssz.unpackBits (sourceBytes m a) n
      for j in [:span a * 8] do
        let i := j-pos
        let bit := (BitVec.ofNat 8 (x+i/8*dx)).getLsbD (i%8)
        let prior := (BitVec.ofNat 8 (y+j/8*dy)).getLsbD (j%8)
        let want := prior || (decide (pos ≤ j ∧ j < out) && bit)
        if mergeBit (atBit m a j) source start n j != want then
          throw (IO.userError "wrong aggregation bit")
    unless checked do throw (IO.userError "out of bounds for both presets")
  IO.println s!"checked {rows.length} produce-copy-bits vectors"
  return 0
