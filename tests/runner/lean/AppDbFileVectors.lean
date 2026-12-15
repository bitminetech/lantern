import LanternReference.AppDbFile

open Lantern.Reference Lantern.Models Lantern.Reference.AppPath

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected path CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 720 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [skip,size,bias,len,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if skip > 289 || size > 4097 || bias > 7 || len > 4096 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    let m : Memory := fun p =>
      let i := p.toNat
      let word := if i < 8 then skip else if i < 16 then size else if i < 24 then bias else len
      if i < 32 then BitVec.ofNat 8 (word >>> (8*(i%8)))
      else if i < 16384 then
        let j := i-8192-skip
        BitVec.ofNat 8 ((seed >>> (8*(j%8))) ^^^ (j*71+j/23))
      else BitVec.ofNat 8 (seed+(i-16384-bias)*61)
    let read := fun p => SeenSize.ethRead m p 8
    let d := read 8
    let l := read 24
    let x := 8192+read 0
    let y := 16384+read 16
    for preset in [Preset.minimal,.mainnet] do
      let a : Args := ⟨preset,8192,0,16384,16,32,skip,size,bias,len⟩
      let n := d+1+l
      if n > 4096 then
        if count a != 0 || total a != 4097 then throw (IO.userError "wrong sentinel")
      else
        if count a != n || total a != n then throw (IO.userError "wrong length")
        for i in [:n] do
          let value := if i < d then m (addr (x+i)) else if i == d then 47#8 else m (addr (y+(i-d-1)))
          if item m a i != value then throw (IO.userError "wrong joined byte")
  IO.println s!"checked {rows.length} app-db-file vectors for both presets"
  return 0
