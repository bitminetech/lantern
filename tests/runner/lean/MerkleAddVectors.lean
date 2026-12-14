import LanternReference.MerkleAddEthLib

open Lantern.Reference
open Lantern.Reference.MerkleAdd

private def inputBytes := TREE_BYTES + 32
private def caseBytes := inputBytes + TREE_BYTES

private def checkCase (data : ByteArray) (i : Nat) : IO Unit := do
  let offset := i * caseBytes
  let before := data.extract offset (offset + inputBytes)
  let after := data.extract (offset + inputBytes) (offset + caseBytes)
  let memory : Memory := fun p => before[p.toNat]!.toBitVec
  let decoded : Memory := fun p => after[p.toNat]!.toBitVec
  let size := expectedSize memory 0
  let branches := readBranch decoded 0
  unless size == u64At decoded 0 do
    throw <| IO.userError s!"case {i}: leaf count mismatch"
  unless expectedBranch memory 0 TREE_BYTES == branches do
    throw <| IO.userError s!"case {i}: reference frontier mismatch"
  unless climbWithEthLib (readBranch memory 0) 0 MERKLE_DEPTH size (rootAt memory TREE_BYTES) ==
      branches do
    throw <| IO.userError s!"case {i}: EthLib adapter frontier mismatch"

def main : List String → IO UInt32
  | [file] => do
    let data ← IO.FS.readBinFile file
    if data.isEmpty || data.size % caseBytes != 0 then
      throw <| IO.userError "invalid Merkle vector size"
    let cases := data.size / caseBytes
    for i in [0:cases] do
      checkCase data i
    IO.println s!"PASS {cases} vectors for the Lean reference and EthLib adapter"
    pure 0
  | _ => do
    IO.eprintln "usage: lake env lean --run tests/runner/lean/MerkleAddVectors.lean VECTOR_FILE"
    pure 2
