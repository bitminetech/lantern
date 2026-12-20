import LanternReference.StorePrune

open Lantern.Reference Lantern.Models Lantern.Reference.StorePrune

private def word (a : Args) (v : Array Nat) (x : Nat) :=
  if x = 0 then a.extent
  else if x = 72+8*(v[2]!%4) then v[4]!
  else if x = 264 then fixed
  else if x = 272 then a.blocks
  else if x = 280 then a.valOffset
  else if x = 288 then a.validators
  else if x = a.scratch then a.room
  else if x < fixed then 0
  else if x ≥ a.valOffset then
    if (x-a.valOffset)%32 = 8 then v[38+(x-a.valOffset)/32]! else 0
  else
    let i := (x-fixed) / stride a.preset
    let off := (x-fixed) % stride a.preset
    if off = 8*(v[2]!%4) then v[8+i]! else
    match off with
    | 80 => v[18+i]!
    | 264 => v[28+i]!
    | _ => 0

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected pruning vector CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (line,k) in rows.zipIdx do
    let some fields := (line.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 60 || v[0]! != k/512 || v[1]! > 10 || v[2]! > 12 then throw (IO.userError s!"shape {k}")
    let pr : Preset := if v[0]! == 0 then .mainnet else .minimal
    let off := fixed + v[1]!*stride pr
    let a : Args := ⟨pr,0,16384,off+32*v[2]!,v[3]!,v[1]!,off,v[2]!⟩
    let m : Memory := fun q =>
      let x := q.toNat
      BitVec.ofNat 8 (word a v (x/8*8) / 2^(8*(x%8)))
    let f := (find m a a.blocks).getD missing
    let code := if a.room < required a then Status.BUFFER_TOO_SMALL
      else if f = missing then Status.INVALID_UNKNOWN_BLOCK else Status.OK
    if f != v[6]! || v[5]! != code || rank m a f a.blocks != v[7]! then
      throw (IO.userError s!"result {k}")
    for i in [:a.blocks] do
      if remap m a f i != v[50+i]! then throw (IO.userError s!"index {k} {i}")
  IO.println "checked 1024 finalized-root graphs over both presets"
  return 0
