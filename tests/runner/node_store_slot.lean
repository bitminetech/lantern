import LanternReference.NodeStoreSlot

open Lantern.Reference Lantern.Reference.AppStoreSlot EthLib.Consensus

def readWord (bytes : ByteArray) (start size : Nat) : Nat :=
  ((List.range size).map fun i => bytes[start + i]!.toNat * 256 ^ i).sum

def checkVector (bytes : ByteArray) (index : Nat) : IO Unit := do
  let atRow := 16 + 448 * index
  let fork := bytes[atRow]!.toNat
  let expectedCase := bytes[atRow + 1]!.toNat
  let initial := readWord bytes (atRow + 8) 8
  let status := readWord bytes (atRow + 16) 8
  let output := readWord bytes (atRow + 24) 8
  let a : Args := ⟨4096, 8192⟩
  let memory : Memory := fun p =>
    if a.timeView ≤ p.toNat ∧ p.toNat < a.timeView + viewBytes then
      bytes[atRow + 32 + (p.toNat - a.timeView)]!.toBitVec
    else if a.out ≤ p.toNat ∧ p.toNat < a.out + 8 then
      BitVec.ofNat 8 (initial / 256 ^ (p.toNat - a.out))
    else 0
  if fork ≥ 8 then throw (IO.userError s!"vector {index}: invalid fork")
  let after : Memory := fun p =>
    if a.out ≤ p.toNat ∧ p.toNat < a.out + 8 then
      BitVec.ofNat 8 (output / 256 ^ (p.toNat - a.out))
    else memory p
  match (storeAt memory a).getCurrentSlot (configAt memory a) with
  | .ok word =>
    unless expectedCase == 0 && word.toNat == output do
      throw (IO.userError s!"vector {index}: ETHLIB successful slot differs")
  | .error (.arith (.underflow time genesis)) =>
    unless expectedCase == 1 && output == 0 &&
        time.toNat == timeMs memory a && genesis.toNat == genesisMs memory a do
      throw (IO.userError s!"vector {index}: ETHLIB subtraction underflow differs")
  | .error (.arith .divisionByZero) =>
    unless expectedCase == 2 && output == 0 do
      throw (IO.userError s!"vector {index}: ETHLIB division error differs")
  | .error _ => throw (IO.userError s!"vector {index}: unexpected ETHLIB error")
  if h : status = Status.OK ∧ slot memory a < 2 ^ 64 ∧ u64At after a.out = slot memory a then
    let _ : NodeStoreSlot.spec.result memory a status after := h
    unless slot memory a == output do
      throw (IO.userError s!"vector {index}: output word differs")
  else
    throw (IO.userError s!"vector {index}: node ABI result differs")

def checkFile (file : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile ⟨file⟩
  unless 16 ≤ bytes.size && bytes.extract 0 8 == "APPSLOT1".toUTF8 do
    throw (IO.userError s!"{file}: invalid header")
  let count := readWord bytes 8 4
  unless count > 0 && readWord bytes 12 4 == 448 && bytes.size == 16 + 448 * count do
    throw (IO.userError s!"{file}: invalid corpus size")
  for index in [0:count] do
    checkVector bytes index
  IO.println s!"{file}: {count} vectors agree with the node reference and pinned ETHLIB"

def main (args : List String) : IO Unit := do
  if args.length != 2 then throw (IO.userError "expected mainnet and minimal vector files")
  for file in args do checkFile file
