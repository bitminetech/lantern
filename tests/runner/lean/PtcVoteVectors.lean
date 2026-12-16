import LanternReference.PtcVote

open Lantern.Reference Lantern.Models Lantern.Reference.PtcVote

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected PTC vote CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    let n := if k < 256 then 16 else 512
    if v.size != 6 + 2*n || v[0]! != n || v.any (· ≥ 2^64) ||
        (v.extract 2 5).any (· > 1) then throw (IO.userError s!"invalid input {k}")
    let a : Args := ⟨if n == 16 then .minimal else .mainnet, 0, 1024, 8192, 8224⟩
    let memory (offset : Nat) : Memory := fun p =>
      let q := p.toNat
      if 288 ≤ q && q < 288 + n/2 then BitVec.ofNat 8 v[offset+q-288]!
      else if 1024 ≤ q && q < 1024 + 8*n then
        BitVec.ofNat 8 (v[5+(q-1024)/8]! >>> (8*(q%8)))
      else if 8192 ≤ q && q < 8224 then
        BitVec.ofNat 8 (v[1+(q-8192)/8]! >>> (8*(q%8)))
      else 0
    let m := memory (5+n)
    let f := memory (6+n+n/2)
    let ps := positions m a
    if ps.length != v[5+n+n/2]! || votes f a 0 != update m a 0 ||
       votes f a 2 != update m a 2 then throw (IO.userError s!"ETHLIB vote mismatch {k}")
    for i in [:n] do
      let change := v[4]! != 0 && v[5+i]! == v[1]!
      for j in [:4] do
        if bit f a j i != (if change then flag m a j else bit m a j i) then
          throw (IO.userError s!"physical bit mismatch {k} field {j} index {i}")
  IO.println s!"checked {rows.length} PTC vote vectors for both Gloas presets"
  return 0
