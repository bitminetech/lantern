import LanternReference.NodeColumnCount

open Lantern.Reference

private def sample (i : Nat) : Nat :=
  let full := 2^128-1
  let bit := 2^(i/3)
  if i < 384 then
    match i%3 with
    | 0 => bit
    | 1 => full - bit
    | _ => bit - 1
  else match i with
    | 384 => full
    | 385 => full / 3
    | 386 => full / 3 * 2
    | _ => 0xF00DBA5E1234567898765432DEADBEEF

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected column count CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 388 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [lo, hi, 0, n] =>
      if lo != sample i % (2^64) || hi != sample i / (2^64) then
        throw (IO.userError s!"invalid mask {i}")
      let m : Memory := fun p =>
        let w := if p.toNat < 8 then lo else hi
        BitVec.ofNat 8 (w >>> (8 * (p.toNat % 8)))
      if NodeColumnCount.ref m ⟨.mainnet, 0, 16⟩ != n then
        throw (IO.userError s!"ETHLIB population count mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB column count vectors"
  return 0
