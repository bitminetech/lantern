import LanternReference.DbSize

open Lantern.Reference.DbSize

private def parseLine (line : String) : IO (Nat × Nat × Nat × Nat) := do
  match (line.splitOn ",").map String.toNat? with
  | [some slots, some roots, some status, some size] => pure (slots, roots, status, size)
  | _ => throw <| IO.userError s!"Malformed database sizing vector {line}"

def main : List String → IO UInt32
  | [file] => do
    let data ← IO.FS.readFile file
    let lines := (data.splitOn "\n").filter (· != "")
    if lines.isEmpty then
      throw <| IO.userError "Missing database sizing vectors"
    for line in lines do
      let (slots, roots, status, size) ← parseLine line
      let got := match checkedSize (UInt64.ofNat slots) (UInt64.ofNat roots) with
        | .ok n => (0, n.toNat)
        | .error .overflow => (4, 0)
        | .error _ => (2, 0)
      unless got == (status, size) do
        throw <| IO.userError s!"Database sizing reference disagrees with vector {line}: {got}"
    IO.println s!"PASS {lines.length} database sizing vectors against the pinned EthLib adapter"
    pure 0
  | _ => do
    IO.eprintln "usage: lake env lean --run tests/runner/lean/DbSizeVectors.lean VECTOR_FILE"
    pure 2
