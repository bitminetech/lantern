import EthLib.Consensus.Transition.EpochJustification
import EthLib.Consensus.Transition.Upgrade
import LanternReference.GetIndexForNewBuilder
import EthLib.Consensus.Transition.Genesis

open EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

open Lantern.Reference.GetIndexForNewBuilder (toEthLibPreset)

private inductive Era where
  | phase0 | altair | bellatrix | capella | deneb | electra | fulu | gloas

private def era : Era → Fork
  | .phase0 => .phase0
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
  previousEpochAttestations := fun _ => ⟨#[], by simp⟩
  currentEpochAttestations := fun _ => ⟨#[], by simp⟩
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
  let root := fun (n : Nat) => Vector.ofFn fun j : Fin 32 =>
    ((n >>> (8*(j.val%8))) + j.val).toUInt8
  let table := Vector.ofFn fun j : Fin p.SLOTS_PER_HISTORICAL_ROOT.toNat => root j.val
  for (row,i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if fields.length != 15 || fields.any (· >= 2^64) then throw (IO.userError "invalid vector")
    let t := fields.toArray
    let oldPrev : Checkpoint := ⟨t[5]!.toUInt64,root 9000⟩
    let oldCurr : Checkpoint := ⟨t[6]!.toUInt64,root 9001⟩
    let oldFinal : Checkpoint := ⟨42,root 9002⟩
    let state := { initial with
      slot := t[0]!.toUInt64
      blockRoots := .ofVector table
      justificationBits := ⟨Vector.ofFn fun j => t[4]!.testBit j.val⟩
      previousJustifiedCheckpoint := oldPrev
      currentJustifiedCheckpoint := oldCurr
      finalizedCheckpoint := oldFinal }
    let pos := if p.SLOTS_PER_EPOCH == 32 then 7 else 11
    let error := IO.userError s!"ETHLIB mismatch at row {i}"
    match weighJustificationAndFinalization state t[1]!.toUInt64 t[2]!.toUInt64 t[3]!.toUInt64 with
    | .error (.accessor (.arith .overflow)) => if t[pos]! != 4 then throw error
    | .error (.accessor (.slotOutOfRange ..)) => if t[pos]! != 2 then throw error
    | .error _ => throw error
    | .ok updated =>
      let e := t[pos+2]! - 1
      let cp := if t[pos+2]! == 0 then oldCurr else
        ⟨e.toUInt64,root ((e*p.SLOTS_PER_EPOCH.toNat)%p.SLOTS_PER_HISTORICAL_ROOT.toNat)⟩
      let final := #[oldFinal,oldPrev,oldCurr][t[pos+3]!]?
      if t[pos]! != 0 || updated.previousJustifiedCheckpoint != oldCurr ||
          updated.currentJustifiedCheckpoint != cp || some updated.finalizedCheckpoint != final ||
          updated.justificationBits.bits != Vector.ofFn (fun j => t[pos+1]!.testBit j.val) then
        throw error

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for k in [Era.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas] do
    verify .mainnet k rows
    verify .minimal k rows
  IO.println "checked 2048 ETHLIB justification cases"
  return 0
