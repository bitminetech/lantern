import LanternReference.AppendPendingDeposit
import EthLib.Consensus.Transition.EpochRewards

open Lantern.Models Lantern.Reference Lantern.Reference.AppendPendingDeposit
open EthLib.Serialization.Ssz
open EthLib.Consensus (PendingDeposit PendingDeposits appendWithinLimit)


private def validator (words : Array Nat) (i : Nat) : EthLib.Consensus.Validator where
  pubkey := ⟨Vector.replicate 48 0⟩
  withdrawalCredentials := Vector.replicate 32 0
  effectiveBalance := 0
  slashed := words[4*i+2]! != 0
  activationEligibilityEpoch := 0
  activationEpoch := words[4*i]!.toUInt64
  exitEpoch := words[4*i+1]!.toUInt64
  withdrawableEpoch := words[4*i+3]!.toUInt64

private def stateAt (p : Preset) (fk : Fork) (slot : UInt64) (items : Array EthLib.Consensus.Validator)
    (bound : items.size ≤ 16) :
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
  validators := .ofData items (by cases fk <;> cases p <;> first | rfl | exact decide_eq_true (Nat.le_trans bound (by decide : 16 ≤ 2^40)))
  balances := ⟨#[], by cases fk <;> cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun _ => ⟨#[], by simp⟩
  currentEpochAttestations := fun _ => ⟨#[], by simp⟩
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
  depositRequestsStartIndex := fun _ => 0
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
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
      slot := slot
      value := 0
      executionPayment := 0
      blobKzgCommitments := ⟨#[], by cases fk <;> cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by cases fk <;> decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))


def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let rows := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  if rows.length != 2048 then throw (IO.userError "case count")
  for row in rows do
    let some (slots::k::slot::n::room::status::count::words) :=
      (row.splitOn ",").mapM String.toNat? | return 2
    let p := if slots == 8 then Preset.minimal else Preset.mainnet
    let some fk := [Fork.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas][k]? | return 2
    if (NodePending.toEthLibPreset p).SLOTS_PER_EPOCH.toNat != slots ||
       words.length != 4*n+count || status != (if room < 24+8*n then 1 else 0) then return 2
    let items := Array.ofFn fun j : Fin n => validator words.toArray j.val
    if bound : items.size ≤ 16 then
      match EthLib.Consensus.getEligibleValidatorIndices (stateAt p fk slot.toUInt64 items bound) with
      | .ok result =>
        if result.map UInt64.toNat != words.drop (4*n) then throw (IO.userError "wrong indices")
      | .error _ => throw (IO.userError "unexpected ETHLIB error")
    else return 2
  IO.println "checked 2048 ETHLIB eligibility lists"
  return 0
