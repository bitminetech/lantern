import LanternReference.SeenKeyRoom

open Lantern.Reference Lantern.Reference.SeenKeyRoom

private def wordsAt (start : Nat) (words : List Nat) : Memory := fun q =>
  let offset := q.toNat - start
  if q.toNat < start then 0 else
    BitVec.ofNat 8 (words[offset / 8]?.getD 0 / 256 ^ (offset % 8))

private def rowMatches (extent index keys count bits status expected : Nat) : Bool :=
  let seen := 0
  let a : Args := ⟨.minimal, seen, extent, seen + viewOffset, extent⟩
  let slots := Lantern.Reference.SeenSize.indexSlots (keyCapacity keys bits)
  let m := wordsAt seen [extent, keys, count, bits, 0, bits, 0, bits, 0, 0, index, slots, bits, 0]
  let out := wordsAt a.out [expected]
  let actual := ref m a.view
  let geometryMatches := 112 ≤ index && index % 8 == 0 && keys % 8 == 0 && bits % 8 == 0 &&
    index + Lantern.Reference.SeenSize.indexBytes (keyCapacity keys bits) ≤ keys &&
    keys + count * stride ≤ bits && bits ≤ extent && keyCapacity keys bits < keyLimit
  status == Status.OK && geometryMatches &&
    match actual with
    | .ok found => found == readWord out a.out && found.toNat == expected
    | .error _ => false

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected the external SeenKeyRoom CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.isEmpty then throw (IO.userError "empty SeenKeyRoom CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [extent, index, keys, count, bits, status, expected] =>
      if !rowMatches extent index keys count bits status expected then
        throw (IO.userError s!"SeenKeyRoom reference differs at CSV line {i + 1}")
    | _ => throw (IO.userError s!"malformed SeenKeyRoom CSV line {i + 1}")
  IO.println s!"checked {rows.length} SeenKeyRoom rows against the pinned Lean adapter"
  return 0
