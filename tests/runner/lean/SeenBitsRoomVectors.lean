import LanternReference.SeenBitsRoom

open Lantern.Reference Lantern.Reference.SeenBitsRoom

private def wordsAt (start : Nat) (words : List Nat) : Memory := fun q =>
  let offset := q.toNat - start
  if q.toNat < start then 0 else
    BitVec.ofNat 8 (words[offset / 8]?.getD 0 / 256 ^ (offset % 8))

private def rowMatches (extent index bits count blocks status expected : Nat) : Bool :=
  let seen := 0
  let a : Args := ⟨.minimal, seen, extent, seen + viewOffset, extent⟩
  let m := wordsAt seen [extent, bits, 0, bits, count, blocks, 0, blocks, 0, 0, index, 1, blocks, 0]
  let out := wordsAt a.out [expected]
  let actual := ref m a.view
  let geometryMatches := 112 ≤ index && index % 8 == 0 && bits % 8 == 0 && blocks % 8 == 0 &&
    index + SeenSize.indexBytes 0 ≤ bits &&
    bits + count * stride ≤ blocks && blocks ≤ extent
  status == Status.OK && geometryMatches &&
    match actual with
    | .ok found => found == readWord out a.out && found.toNat == expected
    | .error _ => false

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected the external SeenBitsRoom CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.isEmpty then throw (IO.userError "empty SeenBitsRoom CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [extent, index, bits, count, blocks, status, expected] =>
      if !rowMatches extent index bits count blocks status expected then
        throw (IO.userError s!"SeenBitsRoom reference differs at CSV line {i + 1}")
    | _ => throw (IO.userError s!"malformed SeenBitsRoom CSV line {i + 1}")
  IO.println s!"checked {rows.length} SeenBitsRoom rows against the pinned Lean adapter"
  return 0
