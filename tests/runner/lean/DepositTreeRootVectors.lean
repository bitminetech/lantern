import LanternReference.DepositTreeRoot

open Lantern.Reference

/-! Execute the pinned EthLib-backed reference on ABI states prepared from eth1-tree case files. -/

def main (files : List String) : IO Unit := do
  if files.isEmpty then
    throw (IO.userError "Provide one or more files produced by deposit_tree_root_vectors.py.")
  let treeBytes := DepositTreeRoot.depositTreeBytes
  let recordBytes := treeBytes + 32
  for file in files do
    let bytes ← IO.FS.readBinFile file
    unless bytes.size > 0 && bytes.size % recordBytes == 0 do
      throw (IO.userError s!"{file}: expected nonempty {recordBytes}-byte records")
    let count := bytes.size / recordBytes
    for i in [:count] do
      let offset := i * recordBytes
      let tree := bytes.extract offset (offset + treeBytes)
      let expected := bytes.extract (offset + treeBytes) (offset + recordBytes)
      let memory : Memory := fun p => (tree.data[p.toNat]?.getD 0).toBitVec
      let actual := DepositTreeRoot.depositTreeRootBytes memory ⟨0, treeBytes⟩
      unless actual.data == expected.data do
        throw (IO.userError s!"{file} record {i}: got {actual.data}, expected {expected.data}")
    IO.println s!"{file}: {count} roots matched pinned spec vectors"
