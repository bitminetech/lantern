import EthLib.Consensus.Transition.EpochParticipation
import EthLib.Consensus.Transition.Upgrade
import LanternReference.GetIndexForNewBuilder
import EthLib.Consensus.Transition.Genesis

open EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

open Lantern.Reference.GetIndexForNewBuilder (toEthLibPreset)

private inductive Era where
  | altair | bellatrix | capella | deneb | electra | fulu | gloas

private def era : Era → Fork
  | .altair => .altair
  | .bellatrix => .bellatrix
  | .capella => .shapella
  | .deneb => .dencun
  | .electra => .pectra
  | .fulu => .fusaka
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
    if fields.length != 136 || fields.any (· >= 2^64) then throw (IO.userError "invalid u64 vector")
    let t := fields.toArray
    let items : Array Validator := (Array.range t[0]!).map fun j =>
      let a := 6 + 6*j
      ⟨⟨Vector.replicate 48 0⟩,Vector.replicate 32 0,0,t[a+2]! == 1,0,
       t[a]!.toUInt64,t[a+1]!.toUInt64,t[a+3]!.toUInt64⟩
    let some ⟨bound⟩ := (if h : withinBound (forkLimit .glamsterdam (era k) p.VALIDATOR_REGISTRY_LIMIT.toNat none) items.size = true then some (PLift.up h) else none) | throw (IO.userError "too many rows")
    let cfg := { Config.mainnet with INACTIVITY_SCORE_BIAS := t[3]!.toUInt64
                                     INACTIVITY_SCORE_RECOVERY_RATE := t[4]!.toUInt64 }
    let state := { initial with
      slot := t[1]!.toUInt64
      finalizedCheckpoint := ⟨t[2]!.toUInt64, Vector.replicate 32 0⟩
      validators := .ofData items bound
      previousEpochParticipation := fun _ =>
        ⟨Array.ofFn fun j : Fin items.size => t[10+6*j.val]!.toUInt8, by simpa using bound⟩
      inactivityScores := fun _ =>
        ⟨Array.ofFn fun j : Fin items.size => t[11+6*j.val]!.toUInt64, by simpa using bound⟩ }
    let pos := if p.SLOTS_PER_EPOCH == 32 then 102 else 119
    let error := IO.userError s!"ETHLIB mismatch at row {i}"
    have ha : .altair ≤ era k := by cases k <;> decide
    match processInactivityUpdates cfg state ha with
    | .error (.accessor (.arith _)) => if t[pos]! != 4 then throw error
    | .error _ => throw error
    | .ok updated =>
      let wanted := (Array.range t[0]!).map fun j => t[pos+1+j]!.toUInt64
      if t[pos]! != 0 || (updated.inactivityScores ha).data != wanted then throw error

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for k in [Era.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas] do
    verify .mainnet k rows
    verify .minimal k rows
  IO.println "checked 1792 ETHLIB inactivity update cases"
  return 0
