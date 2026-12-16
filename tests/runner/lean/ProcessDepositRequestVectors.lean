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

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected pending deposit CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 960 then throw (IO.userError "unexpected vector count")
  for row in rows do
    let some [count,gap,space,seed,unset,status] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "invalid vector")
    if count > 31 || gap > 248 || space > 384 || gap%8 != 0 || space%8 != 0 || seed > 255 then
      throw (IO.userError "invalid input")
    let bytes := ByteArray.mk ((Array.range 192).map fun j =>
      UInt8.ofNat (if seed == 0 || seed == 255 then seed else seed + j*43))
    let .ok request := SszType.deserialize EthLib.Consensus.DepositRequest bytes | throw (IO.userError "request")
    let slot := UInt64.ofNat (2^63+137*count+seed)
    let index := if unset == 1 then UInt64.ofNat (2^64-1) else UInt64.ofNat (seed+13)
    let item : PendingDeposit := ⟨request.pubkey,request.withdrawalCredentials,request.amount,request.signature,slot⟩
    let .ok encoded := SszType.serialize item | throw (IO.userError "record encoding")
    if encoded != bytes.extract 0 184 ++ (← match SszType.serialize slot with
        | .ok b => pure b
        | .error _ => throw (IO.userError "slot")) then throw (IO.userError "wrong field layout")
    for preset in [Preset.mainnet,.minimal] do
      for fork in [Fork.electra,.fulu,.gloas] do
        let start := NodePending.fixedBytes preset fork + gap
        let stop := start + 192*count + space
        let a : Args := ⟨preset,fork,0,stop,stop,start,count,stop⟩
        let items := Array.replicate count item
        if h : withinBound (limit a) items.size then
          let queue : PendingDeposits (NodePending.toEthLibPreset preset) (forkToEthLib fork) := ⟨items,h⟩
          let .ok after := appendWithinLimit queue item | throw (IO.userError "queue rejected")
          if era : .pectra ≤ forkToEthLib fork then
            let state := stateAt preset fork era slot index queue
            let .ok result := EthLib.Consensus.processDepositRequest state era request
              | throw (IO.userError "deposit rejected")
            if (result.pendingDeposits era).data != after.data then throw (IO.userError "deposit mismatch")
            if h : forkToEthLib fork < .hegota then
              let expected := if fork == .electra && unset == 1 then request.index else index
              if result.depositRequestsStartIndex ⟨era,h⟩ != expected then throw (IO.userError "wrong index")
          else throw (IO.userError "wrong fork")
          if after.data != items.push item || (if sufficient a then Status.OK else Status.BUFFER_TOO_SMALL) != status ||
             ((after.data.size*192 ≤ stop-start) != (status == 0)) then throw (IO.userError row)
        else throw (IO.userError "invalid live count")
  for preset in [Preset.mainnet,.minimal] do
    for fork in [Fork.electra,.fulu,.gloas] do
      let a : Args := ⟨preset,fork,0,0,0,0,2^27,0⟩
      if allowed a != (fork == .gloas) || !(allowed {a with count := 2^27-1}) then
        throw (IO.userError "wrong fork limit")
  IO.println s!"checked {rows.length} deposit request vectors, both presets and three forks"
  return 0
