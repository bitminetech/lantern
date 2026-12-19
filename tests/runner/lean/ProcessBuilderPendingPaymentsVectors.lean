import EthLib.Consensus.Transition.BuilderPayments
import EthLib.Consensus.Transition.Upgrade
import LanternReference.GetIndexForNewBuilder
import EthLib.Consensus.Transition.Genesis

open EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

open Lantern.Reference.GetIndexForNewBuilder (toEthLibPreset)

private inductive Era where
  | gloas

private def era : Era → Fork
  | .gloas => .glamsterdam

private def base (p : Lantern.Models.Preset) (k : Era) : BeaconState (toEthLibPreset p) (era k) where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 0
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (by cases k <;> cases p <;> decide)
  balances := ⟨#[], by cases k <;> cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by cases k <;> decide)
  currentEpochAttestations := fun h => absurd h (by cases k <;> decide)
  previousEpochParticipation := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  currentEpochParticipation := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  currentSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun _ =>
    ⟨Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0,
     Vector.replicate _ 0,Vector.replicate _ 0,0,0,0,0,⟨#[], Nat.zero_le _⟩,0,
     Vector.replicate _ 0,Vector.replicate _ 0,fun _ => Vector.replicate _ 0,fun _ => 0,fun _ => 0⟩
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
  pendingDeposits := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  pendingConsolidations := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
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
      blobKzgCommitments := ⟨#[], by cases k <;> cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by cases k <;> decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))

private def verify (model : Lantern.Models.Preset) (k : Era) (rows : List String) : IO Unit := do
  let p := Lantern.Reference.GetIndexForNewBuilder.toEthLibPreset model
  let initial := base model k
  for (row,i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if fields.length != 121 || fields.any (· >= 2^64) then throw (IO.userError "invalid u64 vector")
    let t := fields.toArray
    let items : Array Validator := (Array.range t[0]!).map fun j =>
      let a := 5 + 3*j
      ⟨⟨Vector.replicate 48 0⟩,Vector.replicate 32 0,t[a]!.toUInt64,false,0,
       t[a+1]!.toUInt64,t[a+2]!.toUInt64,0⟩
    let some ⟨bound⟩ := (if h : withinBound (forkLimit .glamsterdam (era k) p.VALIDATOR_REGISTRY_LIMIT.toNat none) items.size = true then some (PLift.up h) else none) | throw (IO.userError "too many rows")
    let record := fun (j : Nat) =>
      (⟨Vector.ofFn (fun b => (j*21+b.val+i).toUInt8),(100+j).toUInt64,
        (200+j).toUInt64⟩ : BuilderPendingWithdrawal)
    let payment := fun (j : Nat) =>
      (⟨t[53+j]!.toUInt64,record j,(300+j).toUInt64⟩ : BuilderPendingPayment)
    let old := (Array.range t[2]!).map fun j => record (64+j)
    let state := { initial with
      slot := t[1]!.toUInt64
      validators := .ofData items bound
      builderPendingPayments := fun _ => .ofVector (Vector.ofFn fun j => payment j.val)
      builderPendingWithdrawals := fun _ => ⟨old⟩ }
    let slots := p.SLOTS_PER_EPOCH.toNat
    let pos := if slots == 32 then 117 else 119
    let error := IO.userError s!"ETHLIB mismatch at row {i}"
    have ha : .glamsterdam ≤ era k := by cases k <;> decide
    match processBuilderPendingPayments state ha with
    | .error (.balanceOverflow _) => if t[pos]! != 4 then throw error
    | .error _ => throw error
    | .ok updated =>
      let accepted := (Array.range slots).filter fun j => t[pos+1]!.testBit j
      let wanted := old ++ accepted.map record
      let shifted := (Array.range (2*slots)).map fun j =>
        if j < slots then payment (slots+j) else BuilderPendingPayment.empty
      if t[pos]! != 0 || (updated.builderPendingWithdrawals ha).data != wanted ||
          (updated.builderPendingPayments ha).elements.toArray != shifted then throw error

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for k in [Era.gloas] do
    verify .mainnet k rows
    verify .minimal k rows
  IO.println "checked 256 ETHLIB builder payment cases"
  return 0
