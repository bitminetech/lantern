import LanternReference.NodeEth1BlockDrop

open Lantern.Reference Lantern.Models Lantern.Reference.NodeEth1BlockDrop

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 752 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [seed,n,bytes,status,remaining] := (row.splitOn ",").mapM String.toNat? |
      throw (IO.userError "invalid window vector")
    let value := fun i : Nat => BitVec.ofNat 8 (seed*3 + 37*i + (i/88)*seed)
    let m : Memory := fun p =>
      if p.toNat < 8 then BitVec.ofNat 8 (n >>> (8*p.toNat))
      else value (p.toNat-8)
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,8,0,n⟩
      let size := SeenSize.ethRead m a.amount 8
      let start := min (size*88) 88
      if status != 0 || size != n || bytes != extent a || remaining != total a ||
          count a * 8 != remaining * 88 then throw (IO.userError "incorrect length")
      let b := payload m a (size*88)
      if h : start + remaining*88 ≤ b.size then
        let kept := EthLib.Base.readBytes b start (remaining*88) h
        for i in [:remaining*88] do
          if kept[i]!.toBitVec != value (88+i) then throw (IO.userError "incorrect window")
      else throw (IO.userError "suffix out of bounds")
  IO.println s!"checked {rows.length} eth1-block-drop vectors"
  return 0
