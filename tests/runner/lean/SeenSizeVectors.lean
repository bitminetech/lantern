import LanternReference.SeenSize

open Lantern.Reference Lantern.Reference.SeenSize
open EthLib.Base

private def parseLine (line : String) : IO (Room × Nat × Nat) := do
  match (line.splitOn ",").map String.toNat? with
  | [some keys, some bits, some blocks, some headers, some roots, some status, some size] =>
    if [keys, bits, blocks, headers, roots].all (fun n => n < 2 ^ 64) then
      return (⟨UInt64.ofNat keys, UInt64.ofNat bits, UInt64.ofNat blocks,
        UInt64.ofNat headers, UInt64.ofNat roots⟩, status, size)
    else throw <| IO.userError s!"Seen sizing vector word out of range {line}"
  | _ => throw <| IO.userError s!"Malformed Seen sizing vector {line}"

private def roomBytes (r : Room) : List UInt8 :=
  [r.keys, r.bits, r.blocks, r.headerBytes, r.roots].flatMap fun w =>
    (ByteOrder.toLE 8 w.toNat).toList

def main : List String → IO UInt32
  | [file] => do
    let data ← IO.FS.readFile file
    let lines := (data.splitOn "\n").filter (· != "")
    if lines.isEmpty then
      throw <| IO.userError "Missing Seen sizing vectors"
    for line in lines do
      let (r, status, size) ← parseLine line
      let bytes := (roomBytes r).toArray
      let m : Memory := fun p => (bytes[p.toNat]?.getD 0).toBitVec
      let got := match checkedSize (decodeRoom m 0) with
        | .ok n => (0, n.toNat)
        | .error .overflow => (4, 0)
        | .error _ => (2, 0)
      unless got == (status, size) do
        throw <| IO.userError s!"Seen sizing reference disagrees with vector {line}: {got}"
    IO.println s!"PASS {lines.length} Seen sizing vectors against the pinned EthLib adapter"
    pure 0
  | _ => do
    IO.eprintln "usage: lake env lean --run tests/runner/lean/SeenSizeVectors.lean VECTOR_FILE"
    pure 2
