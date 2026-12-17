import LanternReference.ProcessEffectiveBalanceUpdates

open Lantern.Models Lantern.Reference
open EthLib.Consensus (Validator processEffectiveBalanceUpdates)

private def stateAt (p : Preset) (fk : Fork) (slot : UInt64) (items : Array EthLib.Consensus.Validator)
    (bound : items.size ≤ 16) (bs : Array UInt64) (boundB : bs.size ≤ 16) :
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
  balances := ⟨bs, by cases fk <;> cases p <;> first | rfl | exact decide_eq_true (Nat.le_trans boundB (by decide : 16 ≤ 2^40))⟩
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
  let [path] := args | throw (IO.userError "expected effective balance CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "unexpected vector count")
  for row in rows do
    let some [n,pos,b,e,cred,err,early,late] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "invalid vector")
    if n > 16 || pos ≥ max 1 n || cred > 255 || b ≥ 2^64 || e ≥ 2^64 then
      throw (IO.userError "invalid input")
    let items := (Array.range n).map fun i =>
      let v : Validator := {
        pubkey := ⟨Vector.replicate 48 0⟩
        withdrawalCredentials := Vector.ofFn fun j =>
          if j.val == 0 then (if i == pos then cred.toUInt8 else 1) else 0
        effectiveBalance := if i == pos then e.toUInt64 else 0
        slashed := false
        activationEligibilityEpoch := 0
        activationEpoch := 0
        exitEpoch := 0
        withdrawableEpoch := 0 }
      v
    let bs := (Array.range n).map fun i => if i == pos then b.toUInt64 else (40000000000 : UInt64)
    if h : items.size ≤ 16 ∧ bs.size ≤ 16 then
      for preset in [Preset.mainnet,.minimal] do
        for fork in [Fork.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas] do
          let state := stateAt preset fork 0 items h.1 bs h.2
          match processEffectiveBalanceUpdates state with
          | .error (.accessor (.arith .overflow)) =>
            if err != 4 || early != e || late != e then throw (IO.userError row)
          | .error _ => throw (IO.userError "unexpected error")
          | .ok final =>
            if err != 0 || final.validators.data.size != n then throw (IO.userError row)
            for v in final.validators.data, i in [:n] do
              let value := match fork with
                | .electra | .fulu | .gloas => late
                | _ => early
              if v.effectiveBalance.toNat != (if i == pos then value else 32000000000) then
                throw (IO.userError row)
    else throw (IO.userError "oversized registry")
  IO.println "checked 2048 ETHLIB effective balance updates"
  return 0
