import LanternReference.SeenRootRoom

open Lantern.Reference Lantern.Reference.SeenRootRoom

private def wordsAt (start : Nat) (words : List Nat) : Memory := fun q =>
  let offset := q.toNat - start
  if q.toNat < start then 0 else
    BitVec.ofNat 8 (words[offset / 8]?.getD 0 / 256 ^ (offset % 8))

private def rowMatches (extent index roots count headers status expected : Nat) : Bool :=
  let seen := 0
  let a : Args := ⟨.minimal, seen, extent, seen + viewOffset, extent⟩
  let m := wordsAt seen [extent, roots, 0, roots, 0, roots, 0, headers, 0, 0, index, 1, roots, count]
  let out := wordsAt a.out [expected]
  let actual := ref m a.view
  let geometryMatches := 112 ≤ index && index % 8 == 0 && roots % 8 == 0 && headers % 8 == 0 &&
    index + SeenSize.indexBytes 0 ≤ roots &&
    roots + count * stride ≤ headers && headers ≤ extent
  status == Status.OK && geometryMatches &&
    match actual with
    | .ok found => found == readWord out a.out && found.toNat == expected
    | .error _ => false

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected the external SeenRootRoom CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.isEmpty then throw (IO.userError "empty SeenRootRoom CSV")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [extent, index, roots, count, headers, status, expected] =>
      if !rowMatches extent index roots count headers status expected then
        throw (IO.userError s!"SeenRootRoom reference differs at CSV line {i + 1}")
    | _ => throw (IO.userError s!"malformed SeenRootRoom CSV line {i + 1}")
  IO.println s!"checked {rows.length} SeenRootRoom rows against the pinned Lean adapter"
  return 0
