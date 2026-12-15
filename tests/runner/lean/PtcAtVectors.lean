import LanternReference.PtcAt

open Lantern.Reference Lantern.Reference.PtcAt

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2520 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [cur,slot,forkEpoch,lg,pos,code] =>
      let m : Memory := fun q =>
        let j := q.toNat
        let v := if j < 8 then cur else if j < 16 then slot else if j < 24 then forkEpoch else lg
        BitVec.ofNat 8 (v >>> (8*(j%8)))
      let a : Args := ⟨if lg = 3 then .minimal else .mainnet,0,4096⟩
      unless (lg == 3 || lg == 5) && ref m a == (pos,code) do
        throw (IO.userError s!"wrong PTC window position at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "2520 PTC slots match ETHLIB window positions and rejections for both presets"
  return 0
