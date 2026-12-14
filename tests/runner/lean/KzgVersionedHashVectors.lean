import LanternReference.KzgCommitmentToVersionedHash

open Lantern.Reference
open Lantern.Reference.KzgCommitmentToVersionedHash

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (IO.userError "expected one binary vector filename")
  let data ← IO.FS.readBinFile file
  if data.size == 0 || data.size % 80 != 0 then
    throw (IO.userError "expected 80-byte KZG vectors")
  for i in [0:data.size / 80] do
    let begin := 80 * i
    let m : Memory := fun p => data[begin + p.toNat]!.toBitVec
    let actual := versionedHashBytes m ⟨0, 64⟩
    let expected := data.extract (begin + 48) (begin + 80)
    if actual != expected then
      throw (IO.userError s!"KZG versioned hash mismatch in vector {i}")
  IO.println s!"KZG reference passed {data.size / 80} vectors"
  pure 0
