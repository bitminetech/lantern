import LanternReference.NodeEth1SnapshotSize

open Lantern.Reference Lantern.Reference.NodeEth1SnapshotSize

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected snapshot CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3024 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [state,index,n,d,l,size,b',d',l',index'] =>
      let m : Memory := fun p =>
        let off := p.toNat
        let x := match off / 8 with
          | 0 => state
          | 5 => index
          | 136 => n
          | 138 => d
          | 140 => l
          | _ => 0
        BitVec.ofNat 8 (x >>> (8 * (off % 8)))
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,1128⟩
        unless (length m a,blocks m a,deposits m a,leaves m a,first m a) == (size,b',d',l',index') do
          throw (IO.userError s!"wrong snapshot at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "3024 snapshot vectors match the ETHLIB-bounded reference"
  return 0
