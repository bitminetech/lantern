import LanternReference.NodeEngineConsume

open Lantern.Reference Lantern.Models Lantern.Reference.NodeEngineConsume

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1584 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [seed,request,size,status,remaining] := (row.splitOn ",").mapM String.toNat? |
      throw (IO.userError "invalid queue vector")
    let bytes := (Array.range size).map fun i => BitVec.ofNat 8 (seed+37*i)
    let m : Memory := fun p =>
      let i := p.toNat
      if i < 8 then BitVec.ofNat 8 (request >>> (8*i))
      else if i < 32 then BitVec.ofNat 8 (size >>> (8*(i%8)))
      else bytes[i-32]!
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,8,0,size,request⟩
      let n := SeenSize.ethRead m (lenPtr a) 8
      let start := consumed m a
      if status != 0 || n != size || start > size || n-start != remaining || start != cut a then
        throw (IO.userError "incorrect prefix size")
      let b := payload m a n
      if h : start + remaining ≤ b.size then
        let kept := EthLib.Base.readBytes b start remaining h
        for i in [:remaining] do
          if kept[i]!.toBitVec != bytes[size-remaining+i]! then
            throw (IO.userError "incorrect suffix")
      else throw (IO.userError "suffix out of bounds")
  IO.println s!"checked {rows.length} node-engine-consume vectors"
  return 0
