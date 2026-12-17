import LanternReference.AppendPendingDeposit
import EthLib.Consensus.Mutators

open Lantern.Models Lantern.Reference Lantern.Reference.AppendPendingDeposit
open EthLib.Serialization.Ssz
open EthLib.Consensus (PendingDeposit PendingDeposits appendWithinLimit)

private def stateAt (p : Preset) (fk : Fork) (era : .pectra ≤ forkToEthLib fk)
    (slot start : UInt64) (val : EthLib.Consensus.Validator) (bal : UInt64) (queue : PendingDeposits (NodePending.toEthLibPreset p) (forkToEthLib fk)) :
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
  validators := .ofData (Array.replicate 8 val) (by simp only [Array.size_replicate] <;> cases fk <;> cases p <;> decide)
  balances := ⟨Array.replicate 8 bal, by simp only [Array.size_replicate] <;> cases fk <;> cases p <;> decide⟩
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
  if rows.length != 810 then throw (IO.userError "unexpected vector count")
  for row in rows do
    let some [count,pos,space,seed,bal,status] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "invalid vector")
    if count > 31 || pos ≥ 8 || space > 384 || space%8 != 0 || seed > 255 || bal ≥ 2^64 then
      throw (IO.userError "invalid input")
    let data := ByteArray.mk ((Array.range 80).map fun j =>
      UInt8.ofNat (if seed == 0 || seed == 255 then seed else seed + j*43))
    let val : EthLib.Consensus.Validator :=
      ⟨⟨Vector.ofFn fun i => data[i.val]!⟩,Vector.ofFn fun i => data[48+i.val]!,0,false,0,0,0,0⟩
    let updated := { val with withdrawalCredentials := val.withdrawalCredentials.set 0 2 }
    let item : PendingDeposit := ⟨val.pubkey,updated.withdrawalCredentials,UInt64.ofNat (bal-32000000000),
      EthLib.Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY,0⟩
    let .ok encoded := SszType.serialize item | throw (IO.userError "record encoding")
    let .ok amount := SszType.serialize item.amount | throw (IO.userError "amount encoding")
    if encoded != data.set! 48 2 ++ amount ++ ByteArray.mk (#[192] ++ Array.replicate 103 0) then
      throw (IO.userError "invalid deposit bytes")
    for preset in [Preset.mainnet,.minimal] do
      for fork in [Fork.electra,.fulu,.gloas] do
        let start := NodePending.fixedBytes preset fork + 8*(seed%32) + 1088
        let stop := start + 192*count + space
        let a : Args := ⟨preset,fork,0,stop,stop,start,count,stop⟩
        let items := Array.replicate count item
        if h : withinBound (limit a) items.size then
          let queue : PendingDeposits (NodePending.toEthLibPreset preset) (forkToEthLib fork) := ⟨items,h⟩
          if era : .pectra ≤ forkToEthLib fork then
            let state := stateAt preset fork era 42 0 val (UInt64.ofNat bal) queue
            let .ok result := EthLib.Consensus.switchToCompoundingValidator state era (UInt64.ofNat pos)
              | throw (IO.userError "queue rejected")
            let want := if bal > 32000000000 then items.push item else items
            if result.validators.data != state.validators.data.set! pos updated ||
               (result.pendingDeposits era).data != want ||
               result.balances.data != state.balances.data.set! pos (UInt64.ofNat (min bal 32000000000)) ||
               status != (if (count+1)*192 > stop-start then Status.BUFFER_TOO_SMALL else Status.OK) then
              throw (IO.userError row)
          else throw (IO.userError "wrong fork")
        else throw (IO.userError "invalid live count")
  IO.println "checked 4860 ETHLIB compounding transitions"
  return 0
