import LanternReference.DbDropSidecars

open Lantern.Reference Lantern.Models Lantern.Reference.DbDropSidecars

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected Db CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 320 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [lo,hi,cutoff,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if hi < lo || hi-lo > 64 || hi ≥ 2^64 || cutoff ≥ 2^64 || cutoff%8192 != 0 || seed ≥ 2^64 then
      throw (IO.userError "invalid input")
    let slots := 64+8*(seed%11)
    let cap := hi-lo+seed%5
    let roots := slots+104*cap
    let words := #[roots+1024,lo,hi,slots,cap,roots,128,0]
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i ≥ 16384 then cutoff else words[i/8]?.getD 0
      BitVec.ofNat 8 (word >>> (8*(i%8)))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,0,16384,roots+1024,slots,lo,hi,cutoff⟩
      let read := fun p => SeenSize.ethRead m p 8
      let expired := min (read a.request) (read (a.db+16)) - read (a.db+8)
      if expired != count a || read (a.db+24) != slots then throw (IO.userError "bad layout")
      for i in [:cap] do
        if (i < expired : Bool) != (lo+i < hi && lo+i < cutoff) then
          throw (IO.userError "wrong expiration")
        if field a i != slots+104*i+40 then throw (IO.userError "wrong sidecar offset")
  IO.println s!"checked {rows.length} db-drop-sidecars vectors for both presets"
  return 0
