import LanternReference.IsValidSwitchToCompoundingRequest

open Lantern.Models Lantern.Reference
open EthLib.Consensus (Validator ConsolidationRequest findValidatorByPubkey isValidSwitchToCompoundingRequest)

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
  let [path] := args | throw (IO.userError "expected switch request CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 256 then throw (IO.userError "unexpected vector count")
  for row in rows do
    let some [count,pos,dup,seed,flip,pre,slot,act,leave,mainnet,minimal] :=
        (row.splitOn ",").mapM String.toNat? | throw (IO.userError "invalid vector")
    if count > 16 || pos > 15 || dup > 1 || seed > 255 || flip > 116 || pre > 255 ||
       slot ≥ 2^64 || act ≥ 2^64 || leave ≥ 2^64 then throw (IO.userError "invalid input")
    let key (j : Nat) := UInt8.ofNat (seed+43*j)
    let sender (j : Nat) := UInt8.ofNat (seed+71*j+17)
    let req : ConsolidationRequest :=
      ⟨Vector.ofFn fun j => sender j.val, ⟨Vector.ofFn fun j => key j.val⟩,
       ⟨Vector.ofFn fun j => key j.val ^^^ (if flip == j.val then 1 else 0)⟩⟩
    let items := (Array.range count).map fun i =>
      let other := i != pos && !(dup == 1 && i == pos+1)
      let v : Validator := {
        pubkey := ⟨Vector.ofFn fun j => key j.val ^^^
          (if (other && j.val == i%48) || flip == 48+j.val then 1 else 0)⟩
        withdrawalCredentials := Vector.ofFn fun j =>
          if j.val == 0 then (if i == pos then pre.toUInt8 else 1)
          else if j.val < 12 then 0
          else sender (j.val-12) ^^^ (if flip == 96+(j.val-12) then 1 else 0)
        effectiveBalance := 0
        slashed := false
        activationEligibilityEpoch := 0
        activationEpoch := if i == pos then act.toUInt64 else 0
        exitEpoch := if i == pos then leave.toUInt64 else EthLib.Consensus.FAR_FUTURE_EPOCH
        withdrawableEpoch := 0 }
      v
    if h : items.size ≤ 16 then
      for preset in [Preset.mainnet,.minimal] do
        for fork in [Fork.electra,.fulu,.gloas] do
          let state := stateAt preset fork slot.toUInt64 items h
          let result := if req.sourcePubkey == req.targetPubkey then
              match findValidatorByPubkey state req.sourcePubkey with
              | none => false
              | some ix => isValidSwitchToCompoundingRequest state req state.validators.data[ix]
            else false
          if result.toNat != (if preset == .mainnet then mainnet else minimal) then
            throw (IO.userError row)
    else throw (IO.userError "oversized registry")
  IO.println "checked 1536 ETHLIB switch requests"
  return 0
