import LanternReference.ApiBuilderStatus
import LanternReference.GetPendingBalanceToWithdrawForBuilder

namespace ApiBuilderStatusVectors

open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open EthLib.Consensus EthLib.Consensus.BeaconApi

private def args : Args := ⟨0x1000, 0x2000, 0x3000⟩

private def inputMemory (row : ByteArray) (after : Bool) : Memory := fun address =>
  let p := address.toNat
  if args.builder ≤ p && p < args.builder + 96 then
    row[p - args.builder]!.toBitVec
  else if args.epoch ≤ p && p < args.epoch + 8 then
    row[96 + (p - args.epoch)]!.toBitVec
  else if args.out ≤ p && p < args.out + 8 then
    row[(if after then 120 else 104) + (p - args.out)]!.toBitVec
  else 0

private def bytesWord (bytes : ByteArray) (p : Nat) : Nat :=
  (List.range 8).foldl (fun n i => n + bytes[p + i]!.toNat * 256 ^ i) 0

private def replay (input : ByteArray) (preset : Lantern.Models.Preset) : IO Nat := do
  let count := bytesWord input 8
  unless input.extract 0 8 == "BLDSTAT1".toUTF8 && count > 0 &&
      input.size == 16 + 128 * count do
    throw (IO.userError "invalid builder-status corpus")
  let base := GetPendingBalanceToWithdrawForBuilder.stateAt preset (fun _ => 0) 0
  for index in [:count] do
    let start := 16 + 128 * index
    let row := input.extract start (start + 128)
    let m := inputMemory row false
    let after := inputMemory row true
    let builder := builderAt m args.builder
    let epoch := wordAt m args.epoch
    let status := classify builder epoch
    let state := { base with builders := fun _ => ⟨#[builder]⟩,
                             finalizedCheckpoint := { base.finalizedCheckpoint with epoch } }
    let actual := builderStatus state (by decide) 0
    match actual with
    | .ok value =>
      unless decide (value = status) do
        throw (IO.userError s!"vector {index}: pinned ETHLIB builderStatus differs")
    | .error error => throw (IO.userError s!"vector {index}: pinned ETHLIB error {repr error}")
    let callStatus := bytesWord row 112
    unless callStatus == 0 && u64At after args.out == output m args do
      throw (IO.userError s!"vector {index}: registered Lean result differs")
  return count

def run (file : String) : IO Unit := do
  let input ← IO.FS.readBinFile file
  for preset in [Lantern.Models.Preset.mainnet, .minimal] do
    let count ← replay input preset
    IO.println s!"{repr preset}: {count} builder-status vectors agree with the Lean reference and pinned ETHLIB builderStatus"

end ApiBuilderStatusVectors

def main (files : List String) : IO Unit := do
  match files with
  | [file] => ApiBuilderStatusVectors.run file
  | _ => throw (IO.userError "expected one generated builder-status vector file")
