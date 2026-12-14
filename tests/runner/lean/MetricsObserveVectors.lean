import LanternReference.MetricsObserve

open Lantern.Reference Lantern.Reference.MetricsObserve EthLib.Base

private def sets : Nat → Option BoundSet
  | 0 => some .default
  | 1 => some .kzg
  | 2 => some .delay
  | 4 => some .work
  | _ => none

private def packedMemory (bytes : ByteArray) : Memory :=
  fun address => bytes[address.toNat]!.toBitVec

private def checkRow (mem : Memory) (i : Nat) : Bool :=
  match sets (u64At mem i) with
  | none => false
  | some b =>
    let a : Args := ⟨.mainnet, i + 16, i, i + 8, 0, 0, b⟩
    let wanted := readHistogram mem { a with histogram := i + 128 }
    let predicted := observe b (decode mem a.value) (readHistogram mem a)
    predicted.count == wanted.count && predicted.sum == wanted.sum &&
      (List.finRange bucketCount).all fun k => predicted.buckets k == wanted.buckets k

def main : List String → IO UInt32
  | [file] => do
    let vectors ← IO.FS.readBinFile file
    let stride := 240
    if vectors.size == 0 || vectors.size % stride != 0 then
      throw (IO.userError "Empty or truncated histogram vector file")
    let mem := packedMemory vectors
    let rows := vectors.size / stride
    for j in [:rows] do
      unless checkRow mem (stride * j) do
        throw (IO.userError s!"Histogram reference disagrees with vector {j}")
    IO.println s!"PASS {rows} histogram vectors against Lantern.Reference.MetricsObserve"
    pure 0
  | _ => do
    IO.eprintln "usage: lake env lean --run tests/runner/lean/MetricsObserveVectors.lean VECTOR_FILE"
    pure 2
