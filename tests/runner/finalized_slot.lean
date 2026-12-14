import LanternReference.FinalizedSlot

open Lantern.Reference Lantern.Reference.FinalizedSlot
open EthLib.Consensus

def parseRow (line : String) : IO (List Nat) :=
  (line.splitOn ",").mapM fun s =>
    match s.toNat? with
    | some n => if n < 2^64 then pure n else throw (IO.userError "number outside u64")
    | none => throw (IO.userError "expected an unsigned decimal field")

def checkRow (preset : Lantern.Models.Preset) (row : List Nat) (index : Nat) : IO Unit := do
  let [fork, epoch, initial, wire, overflow, output, strict, payload, prune] := row
    | throw (IO.userError s!"row {index}: expected nine fields")
  unless fork < 8 do throw (IO.userError s!"row {index}: invalid fork")
  let a : Args := ⟨preset, 4096, 8192⟩
  let m : Memory := fun p =>
    if a.epoch ≤ p.toNat && p.toNat < a.epoch + 8 then
      BitVec.ofNat 8 (epoch / 256 ^ (p.toNat - a.epoch))
    else if a.out ≤ p.toNat && p.toNat < a.out + 8 then
      BitVec.ofNat 8 (initial / 256 ^ (p.toNat - a.out))
    else 91
  let checked := computeStartSlotAtEpoch (ethPreset preset) (UInt64.ofNat epoch)
  match checked with
  | .ok value =>
      unless overflow == 0 && value.toNat == output do
        throw (IO.userError s!"row {index}: ETHLIB success differs")
  | .error .overflow =>
      unless overflow == 1 && output == sentinel do
        throw (IO.userError s!"row {index}: ETHLIB overflow differs")
  | .error e => throw (IO.userError s!"row {index}: unexpected ETHLIB error {repr e}")
  unless epochAt m a == UInt64.ofNat epoch && slot m a == output do
    throw (IO.userError s!"row {index}: ABI reference differs")
  unless orderedCheck false none (slot m a) wire == strict &&
      orderedCheck true none (slot m a) wire == payload &&
      ethCheck false none checked wire == strict && ethCheck true none checked wire == payload &&
      (if sidecarPrune (slot m a) wire then 1 else 0) == prune do
    throw (IO.userError s!"row {index}: caller guard differs")
  for prior in [Status.GOSSIP_IGNORE, Status.GOSSIP_REJECT] do
    unless orderedCheck false (some prior) (slot m a) wire == prior &&
        orderedCheck true (some prior) (slot m a) wire == prior do
      throw (IO.userError s!"row {index}: earlier outcome lost")

def checkFile (preset : Lantern.Models.Preset) (file : String) : IO Unit := do
  let rows ← IO.FS.lines ⟨file⟩
  unless rows.size > 0 do throw (IO.userError s!"{file}: empty corpus")
  for i in [0:rows.size] do
    checkRow preset (← parseRow rows[i]!) i
  IO.println s!"{file}: {rows.size} vectors agree with pinned ETHLIB, the pointer ABI, and ordered guards"

def main (args : List String) : IO Unit := do
  let [mainnet, minimal] := args | throw (IO.userError "expected mainnet and minimal CSV files")
  checkFile .mainnet mainnet
  checkFile .minimal minimal
