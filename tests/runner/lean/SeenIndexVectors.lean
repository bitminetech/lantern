import LanternReference.SeenIndex

open Lantern.Reference Lantern.Models Lantern.Reference.SeenIndex

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 348 || v.any (· ≥ 2^64) then throw (IO.userError s!"bad row {k}")
    let a : Args := ⟨.minimal,0,1392⟩
    let memory (offset : Nat) : Memory := fun p =>
      let q := p.toNat
      let z := if q < 1392 then v[offset+q/8]! else 0
      BitVec.ofNat 8 (z >>> (8*(q%8)))
    let m := memory 0
    let f := memory 174
    let l := layout m a
    if l.count > 32 || l.slots != 64 || l.table != 112 || l.keys != 368 ||
        SeenProbe.members m a.base != SeenProbe.members f a.base then
      throw (IO.userError s!"layout or membership {k}")
    let mut t := empty
    for i in [:l.count] do
      let mut h := l.digest i
      for _ in [:l.slots] do
        if t (l.slot h).toNat == 0 then break
        h := l.next h
      if t (l.slot h).toNat != 0 then throw (IO.userError s!"no free slot {k}")
      t := place t (l.slot h).toNat (i+1)
    for j in [:l.slots] do
      if u32At f (l.cell j) != t j then throw (IO.userError s!"wrong cell {k} {j}")
    for i in [:1392] do
      if !(decide (Within l.table (l.slots*4) (addr i))) && m (addr i) != f (addr i) then
        throw (IO.userError s!"frame {k}")
  IO.println s!"checked {rows.length} Seen index vectors"
  return 0
