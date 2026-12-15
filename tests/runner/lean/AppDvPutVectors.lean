import LanternReference.AppDvPut

open Lantern.Reference Lantern.Models Lantern.Reference.AppDvPut

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected queue CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1440 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [cap,used,skip,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if cap > 4096 || used > cap || skip > 7 || len > 4097 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then skip else if i < 16 then len else if i < 24 then cap else used
      if i < 32 then BitVec.ofNat 8 (word >>> (8*(i%8)))
      else BitVec.ofNat 8 ((seed >>> (8*(i%8))) ^^^ ((i-8192)*71+(i-8192)/23))
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,8192,0,24,skip,len,cap,used⟩
      let read := fun p => SeenSize.ethRead m p 8
      let n := read 8
      let prior := read 24
      if prior != used || n != len || read 16 != cap then throw (IO.userError "wrong descriptor")
      if n ≤ read 16-prior then
        if count a != n || total a != prior+n then throw (IO.userError "wrong count")
        let start := read 0
        for i in [:n] do
          if dst a+i != 32+prior+i || m (addr (8192+start+i)) != m (addr (src a+i)) then
            throw (IO.userError "wrong byte")
      else if !(a.cap-a.used < a.size) then throw (IO.userError "expected capacity failure")
  IO.println s!"checked {rows.length} app-dv-put vectors for both presets"
  return 0
