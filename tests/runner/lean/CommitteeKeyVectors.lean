import LanternReference.CommitteeKey

open Lantern.Reference Lantern.Reference.CommitteeKey

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected committee key CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 840 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [minimal, epoch, slot, selected, status, pos] =>
      let a : Args := ⟨if minimal = 0 then .mainnet else .minimal, 0, 300000, 300008, epoch, slot⟩
      if minimal != i/420 || epoch ≥ 2^64 || slot ≥ 2^64 || selected > 1 || status != Status.OK ||
          selected != (if Hit a then 1 else 0) || pos != (if Hit a then offset a else 0) then
        throw (IO.userError s!"invalid committee decision {i}")
      let m : Memory := fun p =>
        let j := p.toNat
        BitVec.ofNat 8 (if 48 ≤ j && j < 56 then slot >>> (8*(j-48))
          else if 300000 ≤ j && j < 300008 then epoch >>> (8*(j-300000))
          else 11 + 73*j + 19*(j/256) + 137*(j/65536))
      for j in [:8] do
        let expected := if j ≥ 4 then u64At m (16 + 8*(j-4))
          else if selected = 1 then u64At m (pos+8*j) else 0
        if word m a j != expected then throw (IO.userError s!"wrong key at {i}, word {j}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB committee key vectors"
  return 0
