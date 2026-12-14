import LanternReference.DbLayout

open Lantern.Reference Lantern.Reference.DbLayout

private def wordByte (n i : Nat) : BitVec 8 := BitVec.ofNat 8 (n / 256 ^ i)

private def wordsAt (start : Nat) (words : List Nat) : Memory := fun q =>
  let index := q.toNat - start
  if q.toNat < start then 0 else
    wordByte (words[index / 8]?.getD 0) (index % 8)

private def rowMatches (slots roots extent status slotsOff rootsOff required : Nat) : Bool :=
  let (actualStatus, actualNeed, output) := prepare (UInt64.ofNat slots) (UInt64.ofNat roots) extent
  actualStatus == status && actualNeed == required &&
    match output with
    | none => status != 0 && slotsOff == 0 && rootsOff == 0
    | some p =>
      let a : Args := ⟨.minimal, 0x1000, 0x2000, extent⟩
      let m := wordsAt a.room [slots, roots]
      let out := wordsAt a.layout [slotsOff, slots, rootsOff, roots]
      p.words == [slotsOff, slots, rootsOff, roots] &&
        @decide (result m a actualStatus out) (by
          unfold result Parts.wellFormed HoldsU64
          dsimp
          infer_instance)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected the external DbLayout CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.isEmpty then throw (IO.userError "empty DbLayout CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slots, roots, extent, status, slotsOff, rootsOff, required] =>
      if !rowMatches slots roots extent status slotsOff rootsOff required then
        throw (IO.userError s!"DbLayout reference differs at CSV line {i + 1}")
    | _ => throw (IO.userError s!"malformed DbLayout CSV line {i + 1}")
  IO.println s!"checked {rows.length} DbLayout rows against the pinned Lean reference"
  return 0
