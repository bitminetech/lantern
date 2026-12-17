import EthLib.Consensus.Builders
import LanternReference.AppendPendingDeposit
import EthLib.Consensus.Transition.Operations

open Lantern.Models Lantern.Reference Lantern.Reference.AppendPendingDeposit
open EthLib.Serialization.Ssz
open EthLib.Consensus (PendingDeposit PendingDeposits appendWithinLimit)

private def stateAt (p : Preset) (fk : Fork) (era : .pectra ≤ forkToEthLib fk)
    (slot start : UInt64) (queue : PendingDeposits (NodePending.toEthLibPreset p) (forkToEthLib fk)) :
    EthLib.Consensus.BeaconState (NodePending.toEthLibPreset p) (forkToEthLib fk) where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := slot
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (by cases fk <;> cases p <;> decide)
  balances := ⟨#[], by cases fk <;> cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd (Nat.lt_of_le_of_lt era h) (by decide)
  currentEpochAttestations := fun h => absurd (Nat.lt_of_le_of_lt era h) (by decide)
  previousEpochParticipation := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  currentEpochParticipation := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  currentSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun _ => .empty _ _
  latestBlockHash := fun _ => Vector.replicate 32 0
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], by simp⟩
  depositRequestsStartIndex := fun _ => start
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => queue
  pendingPartialWithdrawals := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  pendingConsolidations := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ =>
    .ofVector (Vector.replicate _ EthLib.Consensus.BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ =>
    { parentBlockHash := Vector.replicate 32 0
      parentBlockRoot := Vector.replicate 32 0
      blockHash := Vector.replicate 32 0
      prevRandao := Vector.replicate 32 0
      feeRecipient := Vector.replicate 20 0
      gasLimit := 0
      builderIndex := 0
      slot := 0
      value := 0
      executionPayment := 0
      blobKzgCommitments := ⟨#[], by cases fk <;> cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by cases fk <;> decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let rows ← IO.FS.lines path
  unless rows.size = 288 do throw (IO.userError "vector count")
  for row in rows do
    let some [slots,i,amount,n,room,status] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "invalid vector")
    let p := if slots = 64 then Preset.mainnet else .minimal
    if i ≥ 2^64 || amount ≥ 2^64 || n > 3 || room > 40 then throw (IO.userError "invalid arguments")
    let state := stateAt p .gloas (by decide) 0 0 ⟨#[],by cases p <;> decide⟩
    let item : EthLib.Consensus.BuilderPendingWithdrawal :=
      ⟨Vector.replicate 20 7, UInt64.ofNat amount, 123⟩
    let pending : EthLib.Consensus.BuilderPendingPayment := ⟨17,item,37⟩
    let old := Array.replicate n ({item with builderIndex := 9})
    let s := {state with
      builderPendingPayments := fun _ => .ofVector (Vector.replicate _ pending)
      builderPendingWithdrawals := fun _ => ⟨old⟩}
    match EthLib.Consensus.settleBuilderPayment s (by decide) (UInt64.ofNat i) with
    | .error (.paymentIndexOutOfRange ix) =>
      unless i ≥ slots && ix.toNat == i && status == 70 do throw (IO.userError row)
    | .error _ => throw (IO.userError row)
    | .ok updated =>
      let ws := (updated.builderPendingWithdrawals (by decide)).data
      let expected := if amount = 0 then old else old.push item
      let short := 40 * ws.size > n*40 + room
      unless i < slots && ws == expected && status == (if short then 1 else 0) do
        throw (IO.userError row)
      let payments := updated.builderPendingPayments (by decide)
      for j in [:slots] do
        if h : j < 2 * (NodePending.toEthLibPreset p).SLOTS_PER_EPOCH.toNat then
          unless payments[j] == (if i = j then .empty else pending) do throw (IO.userError row)
        else throw (IO.userError row)
  IO.println "checked 288 ETHLIB settlements"
