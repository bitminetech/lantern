import LanternReference.SeenProbe

open Lantern.Reference Lantern.Models Lantern.Reference.SeenProbe

def check (find : Bool) (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 353 || v.any (· ≥ 2^64) then throw (IO.userError s!"bad row {k}")
    let a : Args := ⟨.minimal,0,1392,2048,2080⟩
    let memory (offset : Nat) : Memory := fun p =>
      let q := p.toNat
      let z := if q < 1392 then v[offset+q/8]!
               else if 2048 ≤ q && q < 2080 then v[(q-2048)/8]! else 0
      BitVec.ofNat 8 (z >>> (8*(q%8)))
    let m := memory 5
    let f := memory 179
    if count m a ≥ 32 || slots m a != 64 || lookup m a != v[4]! then
      throw (IO.userError s!"membership {k}")
    if find then
      if v.extract 5 179 != v.extract 179 353 then throw (IO.userError s!"read-only {k}")
    else
      let mut h := start m a
      for _ in [:64] do
        if pos m a h == 0 then break
        h := SeenProbe.next m a h
      if pos m a h != 0 || u32At f (cell m a h) != count m a + 1 ||
          count f a != count m a + 1 || members f a != members m a ++ [query m a] then
        throw (IO.userError s!"insertion {k}")
      for i in [:1392] do
        if !(decide (Within 16 8 (addr i)) || decide (Within (SeenProbe.row m a (count m a)) 32 (addr i)) ||
            decide (Within (cell m a h) 4 (addr i))) && m (addr i) != f (addr i) then
          throw (IO.userError s!"frame {k}")
  IO.println s!"checked {rows.length} Seen key vectors"
  return 0

def main (args : List String) : IO UInt32 := do
  let op :: rest := args | throw (IO.userError "expected operation")
  if op != "find" && op != "add" then throw (IO.userError "bad operation")
  check (op == "find") rest
